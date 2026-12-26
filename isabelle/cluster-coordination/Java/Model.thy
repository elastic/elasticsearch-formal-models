theory Model
  imports Base
begin

section \<open>Method-boundary model of CoordinationState.java\<close>

text \<open>
  A transcription of \<open>CoordinationState.java\<close> at the boundaries of its method
  calls, each of which is assumed to run to completion without interleaving. A node is not started,
  started or decommissioned (\<open>node_lifecycle\<close>). A started node has two states.

  \<^item> \<open>java_memory\<close> is its in-memory state: its \<open>CoordinationState\<close> and the \<open>PersistedState\<close> that
    this state reads and writes (see \<open>Base\<close>). A vote collection is
    represented by the node IDs that it contains. The \<open>Join\<close> objects that it also stores, and the
    boolean results of \<open>addVote\<close> and \<open>handleJoin\<close>, do not affect the protocol state.
  \<^item> \<open>java_disks\<close> is the nonempty set of states that the node might recover from its disk if
    it restarted now. Each member is one complete \<open>node_disk_state\<close>, and a restart chooses one of
    them, never a mixture of fields of two. A master-eligible node uses a
    \<open>LucenePersistedState\<close>, which writes every change to disk before it returns, so its set is the
    singleton of what it has written. A data node that is not master-eligible writes only when it commits a
    state (\<open>DataOnlyPersistedState\<close>): the first write since it started is synchronous and replaces
    the set by a singleton, and each later write is asynchronous, which is modelled by adding the state that
    is written to the set at the call that schedules it. The set then also contains the states that
    the node would recover if its worker had not yet written the newest ones. No worker steps, ordering
    or completion are modelled, which over-approximates the recoveries, and only successful writes are
    modelled. A coordinating-only node uses an \<open>InMemoryPersistedState\<close>, which writes nothing to disk as a
    state changes. It starts from its disk, and replaces its disk once, when it first commits a state (see
    \<open>replaced_disk\<close>). A restart chooses a member of the set and reads the state back.

  The messages set contains every message that calls have returned. A join vote names its candidate
  by persistent node ID. Delivery of a stored join vote after the candidate restarts represents
  resending a cached vote to its new incarnation. The model permits this without tracking when the
  caller resends the vote.
  Publications, responses and commits are addressed to an ephemeral ID (\<open>address\<close>) and are only
  delivered while the recipient has that ID. A publication is addressed to the current ephemeral ID
  of every node, and a commit to the ephemeral IDs that were sent the publication.
\<close>

text \<open>
  The lifecycle of a node. A node that has never started has no state: it has no disk and no
  in-memory state, and no call except \<open>Java_Restart\<close> or \<open>Java_Decommission\<close> does anything to it.
  The first \<open>Java_Restart\<close> starts it, from an empty disk. A started node has the set of states that it
  might recover from its disk and its in-memory state, and a restart replaces its in-memory state with
  what it reads back from one of those states. A decommissioned node has no state any more, and is never started again: nothing
  restarts it, and nothing else does anything to it. Each start gives the node a new ephemeral ID.
\<close>

datatype node_lifecycle =
    Never_Started
  | Started "node_disk_state set" "node_memory_state"
  | Decommissioned

record java_state =
  java_node :: "node \<Rightarrow> node_lifecycle"
  java_messages :: "message set"

text \<open>
  A node that has not started has the state of a node that has not accepted anything, as far as these
  accessors are concerned. A node that is decommissioned also has this state, which means nothing. Nothing
  reads the state of such a node except proof aids that quantify over every node, which say what they
  need to about \<open>java_started\<close> and \<open>java_decommissioned\<close>.
\<close>

definition unstarted_disk :: "node_disk_state" where
  "unstarted_disk =
    \<lparr>
      disk_term                    = 0,
      disk_position                = position_zero,
      disk_value                   = undefined,
      disk_accepted_configuration  = {},
      disk_committed_configuration = {}
    \<rparr>"

definition unstarted_memory :: "node_memory_state" where
  "unstarted_memory =
    \<lparr>
      current_term                   = 0,
      last_accepted_position         = position_zero,
      last_accepted_value            = undefined,
      last_accepted_configuration    = {},
      last_committed_configuration   = {},
      join_votes                     = {},
      started_join_since_last_reboot = False,
      election_won                   = False,
      last_published_version         = 0,
      last_published_configuration   = {},
      publish_votes                  = {},
      node_role                      = Coordinating_Only,
      startup_persisted              = None,
      first_write_pending            = False,
      ephemeral_id                   = 0
    \<rparr>"

definition java_memory :: "java_state \<Rightarrow> node \<Rightarrow> node_memory_state" where
  "java_memory state node =
    (case java_node state node of Started _ memory \<Rightarrow> memory | _ \<Rightarrow> unstarted_memory)"

definition java_disks :: "java_state \<Rightarrow> node \<Rightarrow> node_disk_state set" where
  "java_disks state node =
    (case java_node state node of Started disks _ \<Rightarrow> disks | _ \<Rightarrow> {unstarted_disk})"

definition java_started :: "java_state \<Rightarrow> node \<Rightarrow> bool" where
  "java_started state node \<longleftrightarrow> (\<exists>disks memory. java_node state node = Started disks memory)"

definition java_decommissioned :: "java_state \<Rightarrow> node \<Rightarrow> bool" where
  "java_decommissioned state node \<longleftrightarrow> java_node state node = Decommissioned"

text \<open>
  The ephemeral ID of a node is that of its in-memory state. A node that has not started has ephemeral ID 0, and
  its first start gives it ephemeral ID 1.
\<close>

abbreviation java_ephemeral_id :: "java_state \<Rightarrow> node \<Rightarrow> nat" where
  "java_ephemeral_id state node \<equiv> ephemeral_id (java_memory state node)"

text \<open>
  The address of a node is made of its current ephemeral ID.
\<close>

abbreviation address_of :: "java_state \<Rightarrow> node \<Rightarrow> address" where
  "address_of state node \<equiv> \<lparr>
    address_node         = node,
    address_ephemeral_id = java_ephemeral_id state node
  \<rparr>"

text \<open>
  \<open>java_set state node disks memory\<close> is \<open>state\<close> with \<open>node\<close> started with the given set of
  recoverable disk states and in-memory state.
\<close>

definition java_set ::
  "java_state \<Rightarrow> node \<Rightarrow> node_disk_state set \<Rightarrow> node_memory_state \<Rightarrow> java_state" where
  "java_set state node disks memory = state\<lparr>java_node := (java_node state)(node := Started disks memory)\<rparr>"

lemma java_set_simps[simp]:
  "java_memory (java_set state node disks memory) node = memory"
  "java_disks (java_set state node disks memory) node = disks"
  "other \<noteq> node \<Longrightarrow> java_memory (java_set state node disks memory) other = java_memory state other"
  "other \<noteq> node \<Longrightarrow> java_disks (java_set state node disks memory) other = java_disks state other"
  "java_messages (java_set state node disks memory) = java_messages state"
  "java_started (java_set state node disks memory) node"
  "other \<noteq> node \<Longrightarrow> java_started (java_set state node disks memory) other = java_started state other"
  "\<not> java_decommissioned (java_set state node disks memory) node"
  "other \<noteq> node \<Longrightarrow> java_decommissioned (java_set state node disks memory) other = java_decommissioned state other"
  "other \<noteq> node \<Longrightarrow> java_node (java_set state node disks memory) other = java_node state other"
  by (simp_all add: java_set_def java_memory_def java_disks_def java_started_def java_decommissioned_def)

lemma java_set_same:
  "java_started state node \<Longrightarrow> java_set state node (java_disks state node) (java_memory state node) = state"
  by (cases "java_node state node")
     (auto simp: java_set_def java_started_def java_memory_def java_disks_def fun_upd_idem_iff)

lemma java_set_messages[simp]:
  "java_memory (state\<lparr>java_messages := new_messages\<rparr>) node = java_memory state node"
  "java_disks (state\<lparr>java_messages := new_messages\<rparr>) node = java_disks state node"
  "java_started (state\<lparr>java_messages := new_messages\<rparr>) node = java_started state node"
  "java_decommissioned (state\<lparr>java_messages := new_messages\<rparr>) node = java_decommissioned state node"
  "java_node (state\<lparr>java_messages := new_messages\<rparr>) node = java_node state node"
  by (simp_all add: java_memory_def java_disks_def java_started_def java_decommissioned_def)

text \<open>
  A node that has not started, or that is decommissioned, has the role of a coordinating-only
  node, as far as the accessors go. So a node with any other role has started.
\<close>

lemma java_started_of_role:
  "node_role (java_memory state node) \<noteq> Coordinating_Only \<Longrightarrow> java_started state node"
  by (cases "java_node state node") (simp_all add: java_memory_def java_started_def unstarted_memory_def)

lemma java_started_of_won:
  "election_won (java_memory state node) \<Longrightarrow> java_started state node"
  by (cases "java_node state node") (simp_all add: java_memory_def java_started_def unstarted_memory_def)

lemma java_started_memory[simp]:
  "java_started state node \<Longrightarrow> \<not> java_decommissioned state node"
  by (auto simp: java_started_def java_decommissioned_def)

text \<open>
  One action for each call of \<open>CoordinationState\<close> from its caller, one for a restart, and
  one for decommissioning. Each takes the node that makes
  the call, then the arguments of the call, then the further arguments that the caller derives
  from them.

  \<^item> \<open>Java_Set_Initial_State node initial_position new_value initial_accepted_config
    initial_committed_config\<close>: \<open>setInitialState\<close> with an initial state that has position
    \<open>initial_position\<close>, the value \<open>new_value\<close>, and the given last accepted and last committed
    configurations.
  \<^item> \<open>Java_Handle_Start_Join voter candidate new_term\<close>: \<open>handleStartJoin\<close> for a
    \<open>StartJoinRequest\<close> that makes \<open>voter\<close> vote for \<open>candidate\<close> in \<open>new_term\<close>.
  \<^item> \<open>Java_Handle_Join voter voter_role candidate join_term voter_position\<close>: \<open>handleJoin\<close> on
    \<open>candidate\<close> for the \<open>Join\<close> from \<open>voter\<close>, which was sent while it had role \<open>voter_role\<close>, in
    \<open>join_term\<close> with last accepted position \<open>voter_position\<close>.
  \<^item> \<open>Java_Handle_Client_Value leader new_term version new_value new_config previous_config\<close>:
    \<open>handleClientValue\<close> for the cluster state with the given term, version, \<open>new_value\<close>, last
    accepted configuration and last committed configuration.
  \<^item> \<open>Java_Handle_Publish_Request node request new_value\<close>: \<open>handlePublishRequest\<close>.
  \<^item> \<open>Java_Handle_Publish_Response voter voter_role leader position\<close>: \<open>handlePublishResponse\<close> on
    \<open>leader\<close> for the \<open>PublishResponse\<close> with position \<open>position\<close> from \<open>voter\<close>, which was sent
    while it had role \<open>voter_role\<close>.
  \<^item> \<open>Java_Handle_Commit node leader position\<close>: \<open>handleCommit\<close> on \<open>node\<close> for the
    \<open>ApplyCommitRequest\<close> with position \<open>position\<close> from \<open>leader\<close>. The first commit of a
    coordinating-only node also replaces its disk (see \<open>replaced_disk\<close>).
  \<^item> \<open>Java_Restart node new_role chosen_disk\<close>: a restart of \<open>node\<close>, with a new ephemeral ID and the
    role \<open>new_role\<close>, in which \<open>CoordinationState\<close> is rebuilt from the persisted state
    \<open>chosen_disk\<close>, which is the one of the states that the node might recover that the restart
    finds (see \<open>restart_choices\<close>). A choice that is not one of them is not a restart and changes nothing, and
    every legal choice is possible. The first start of a node reads an empty disk, which has the value
    \<open>initial_value\<close> and the zero position.
  \<^item> \<open>Java_Decommission node\<close>: the node is removed from the cluster for good. Whatever it has is gone,
    and it is never restarted.
\<close>

datatype java_action =
    Java_Set_Initial_State node position cluster_state config config
  | Java_Handle_Start_Join node node nat
  | Java_Handle_Join node role node nat position
  | Java_Handle_Client_Value node nat nat cluster_state config config
  | Java_Handle_Publish_Request node publication cluster_state
  | Java_Handle_Publish_Response node role node position
  | Java_Handle_Commit node node position
  | Java_Restart node role node_disk_state
  | Java_Decommission node

text \<open>
  \<open>VotingConfiguration.hasQuorum\<close> counts the configuration's nodes that have
  voted and checks that the count exceeds half the size of the configuration, rounded
  down (\<open>votedNodesCount > nodeIds.size() >> 1\<close>). This cannot overflow. Java sets are finite; the
  finiteness test only matters for an infinite configuration, which no finite set of votes
  satisfies, as for \<open>quorum\<close>. The election and publish quorums are those of the
  default \<open>ElectionStrategy\<close>, which adds no further constraints
  (\<open>satisfiesAdditionalQuorumConstraints\<close> holds).
\<close>

definition has_quorum :: "config \<Rightarrow> node set \<Rightarrow> bool" where
  "has_quorum configuration votes \<longleftrightarrow>
    finite (voting_nodes_of configuration)
    \<and> card (voting_nodes_of configuration) div 2 < card (voting_nodes_of configuration \<inter> votes)"

definition java_is_election_quorum :: "node_memory_state \<Rightarrow> node set \<Rightarrow> bool" where
  "java_is_election_quorum node_memory_state votes \<longleftrightarrow>
    has_quorum (last_committed_configuration node_memory_state) votes
    \<and> has_quorum (last_accepted_configuration node_memory_state) votes"

definition java_is_publish_quorum :: "node_memory_state \<Rightarrow> node set \<Rightarrow> bool" where
  "java_is_publish_quorum node_memory_state votes \<longleftrightarrow>
    has_quorum (last_committed_configuration node_memory_state) votes
    \<and> has_quorum (last_published_configuration node_memory_state) votes"

text \<open>
  A restart with the given new role. The node's in-memory state is read back from the state that it
  chooses among those that it might recover. The state is the initial value, and the zero position, if the
  disk is empty. The node has a new ephemeral ID, one more than its last. A restart into a master-eligible
  role rewrites the state that it read, so afterwards that state is the only one that the node might
  recover. A restart into any other role writes nothing, so the node might still recover every state that
  it might have recovered before.

  \<^bold>\<open>Data-only nodes.\<close> A data node that is not master-eligible reads only the term and the last
  accepted position from its disk (\<open>data_only_memory_of_disk\<close>). It starts with the initial value as a
  placeholder and the stale marker as both configurations. It cannot lead, so it never needs the rest.

  \<^bold>\<open>Coordinating-only nodes.\<close> Starting a coordinating-only node from an empty state and writing that empty
  state over its disk would lose the term and the position of the last accepted state that a node
  that had been master-eligible had voted from, so that it could vote again in terms in which it had
  already voted. The model avoids this, following Elasticsearch's behaviour
  (\<^url>\<open>https://github.com/elastic/elasticsearch/pull/167773\<close>, "Preserve coordination state on
  coordinating nodes"):

  \<^item> A coordinating-only node reads the term and the last accepted state of its disk, like a
    master-eligible node, and writes nothing when it starts, so nothing is destroyed.
  \<^item> The first time that it commits a state, it replaces its disk once (\<open>replaced_disk\<close>). A commit
    is always ahead of the position that the node started with, because it only reaches an ephemeral ID
    that was sent the publication, and that publication was made after the node started. So a quorum of
    masters elsewhere holds a state that is newer than the disk. The new disk has the term and the
    position of the last accepted state that the node read at startup, an empty value and the stale
    marker in both configurations. The term and the position are what constrain the messages that the
    node could send if it were master-eligible. The stale marker means that the disk can never be used
    to win an election. The messages that the node sends as a node that is not master-eligible do not
    matter.
  \<^item> It writes nothing after that, so its disk stays as that stale, empty state.

  A coordinating-only node remembers, in \<open>startup_persisted\<close>, the term and the position that it read, until
  it has replaced its disk, so it does so only once. A node that is restarted from the replaced disk, in any
  role, reads the stale configurations and the empty value, and so can never win an election from it.
\<close>

definition empty_disk :: "node_disk_state" where
  "empty_disk =
    \<lparr>
      disk_term                    = 0,
      disk_position                = position_zero,
      disk_value                   = initial_value,
      disk_accepted_configuration  = {},
      disk_committed_configuration = {}
    \<rparr>"

text \<open>
  The disk that a coordinating-only node leaves behind when it replaces its disk (see above): the term and
  the position of the disk that it started with, the initial value, and the stale marker as both
  configurations.
\<close>

definition replaced_disk :: "nat \<Rightarrow> position \<Rightarrow> node_disk_state" where
  "replaced_disk term position =
    \<lparr>
      disk_term                    = term,
      disk_position                = position,
      disk_value                   = initial_value,
      disk_accepted_configuration  = stale_config,
      disk_committed_configuration = stale_config
    \<rparr>"

text \<open>
  The disk state that a data node that is not master-eligible writes when it commits the state that it
  has accepted. Both the first, synchronous write and the asynchronous writes that follow persist the
  committed state together with the term of that state, never the node's own current term, which may be
  later. The term is that of the committed position, and the committed position and value are the ones
  that the node has accepted. Both configurations are the stale marker. A commit only changes the node if
  the term of the committed position is the node's current term.
\<close>

definition data_commit_disk :: "node_memory_state \<Rightarrow> node_disk_state" where
  "data_commit_disk node_memory_state =
    \<lparr>
      disk_term                    = position_term (last_accepted_position node_memory_state),
      disk_position                = last_accepted_position node_memory_state,
      disk_value                   = last_accepted_value node_memory_state,
      disk_accepted_configuration  = stale_config,
      disk_committed_configuration = stale_config
    \<rparr>"

text \<open>
  The in-memory state that a node has just after it reads a disk state in full, which is what
  a master-eligible or coordinating-only node does. Its ephemeral ID is a placeholder:
  \<open>Java_Restart\<close> gives the node its new one.
\<close>

definition memory_of_disk :: "role \<Rightarrow> node_disk_state \<Rightarrow> node_memory_state" where
  "memory_of_disk new_role node_disk_state =
    \<lparr>
      current_term                   = disk_term node_disk_state,
      last_accepted_position         = disk_position node_disk_state,
      last_accepted_value            = disk_value node_disk_state,
      last_accepted_configuration    = disk_accepted_configuration node_disk_state,
      last_committed_configuration   = disk_committed_configuration node_disk_state,
      join_votes                     = {},
      started_join_since_last_reboot = False,
      election_won                   = False,
      last_published_version         = 0,
      last_published_configuration   = disk_accepted_configuration node_disk_state,
      publish_votes                  = {},
      node_role                      = new_role,
      startup_persisted              = (if new_role = Coordinating_Only
                                        then Some (disk_term node_disk_state, disk_position node_disk_state)
                                        else None),
      first_write_pending            = (new_role = Data_Only),
      ephemeral_id                   = 0
    \<rparr>"

text \<open>
  The skeleton that a data node that is not master-eligible reads from a disk state: its term and
  last accepted position, the initial value, and the stale marker as every configuration. Its first
  commit is still to be written.
\<close>

definition data_only_memory_of_disk :: "node_disk_state \<Rightarrow> node_memory_state" where
  "data_only_memory_of_disk node_disk_state =
    (memory_of_disk Data_Only node_disk_state)\<lparr>
      last_accepted_value          := initial_value,
      last_accepted_configuration  := stale_config,
      last_committed_configuration := stale_config,
      last_published_configuration := stale_config
    \<rparr>"

definition startup_memory :: "role \<Rightarrow> node_disk_state \<Rightarrow> node_memory_state" where
  "startup_memory new_role node_disk_state =
    (if new_role = Data_Only then data_only_memory_of_disk node_disk_state
     else memory_of_disk new_role node_disk_state)"

text \<open>
  The states that a restart might find: those that the node might recover, or the empty disk for a node
  that has never started. A node that is decommissioned never restarts.
\<close>

definition restart_choices :: "java_state \<Rightarrow> node \<Rightarrow> node_disk_state set" where
  "restart_choices state node = (if java_started state node then java_disks state node else {empty_disk})"

text \<open>
  The states that a node might recover once it has restarted into \<open>new_role\<close> having chosen
  \<open>chosen_disk\<close>.
\<close>

definition restart_disks :: "java_state \<Rightarrow> node \<Rightarrow> role \<Rightarrow> node_disk_state \<Rightarrow> node_disk_state set" where
  "restart_disks state node new_role chosen_disk =
    (if new_role = Master_Eligible then {chosen_disk} else restart_choices state node)"

text \<open>
  The only ways that a call changes the state. \<open>java_put\<close>: if the node has started and the condition holds the node's
  in-memory state is replaced and the messages are added to the messages set. Otherwise nothing
  changes: this is a call that \<open>CoordinationState\<close> rejects with a
  \<open>CoordinationStateRejectedException\<close>. A master-eligible node's persisted state writes through
  to the disk before the call returns. Each call below passes the conditions that it checks, which
  exclude the Java assertions. The caller contract states those assertions that constrain the
  caller. \<open>java_persist\<close> is a write to the disk of a node that is not master-eligible: the first,
  synchronous commit of a data node, which replaces the recoverable states, a later commit of a data node, which
  adds one, or the replacement of the disk of a coordinating-only node (see
  \<open>replaced_disk\<close>). It changes the set of recoverable states and the in-memory state, and adds no messages.
\<close>

definition java_put ::
  "java_state \<Rightarrow> node \<Rightarrow> bool \<Rightarrow> node_memory_state \<Rightarrow> message set \<Rightarrow> java_state" where
  "java_put state node condition new_node_memory_state new_messages =
    (if java_started state node \<and> condition
     then (java_set
               state
               node
               (if node_role new_node_memory_state = Master_Eligible
                then {disk_of new_node_memory_state}
                else java_disks state node)
               new_node_memory_state)
            \<lparr>java_messages := java_messages state \<union> new_messages\<rparr>
     else state)"

lemma java_put_changed:
  "java_put state node condition new_node_memory_state new_messages \<noteq> state \<Longrightarrow> java_started state node
                                                                              \<and> condition"
  by (cases "java_started state node \<and> condition") (simp_all add: java_put_def)

definition java_persist ::
  "java_state \<Rightarrow> node \<Rightarrow> bool \<Rightarrow> node_memory_state \<Rightarrow> node_disk_state set \<Rightarrow> java_state" where
  "java_persist state node condition new_node_memory_state new_node_disks =
    (if java_started state node \<and> condition
     then java_set state node new_node_disks new_node_memory_state
     else state)"

lemma java_persist_changed:
  "java_persist state node condition new_node_memory_state new_node_disks \<noteq> state \<Longrightarrow>
    java_started state node \<and> condition"
  by (cases "java_started state node \<and> condition") (simp_all add: java_persist_def)

text \<open>
  Initially no node has started.
\<close>

definition java_initial :: "java_state" where
  "java_initial = \<lparr>java_node = (\<lambda>_. Never_Started), java_messages = {}\<rparr>"

text \<open>
  Each call, with the condition that it checks, the new state of the node that it updates and the
  messages that it returns. Persistence failures, external calls and scheduling are governed by
  the caller contract below. A vote is counted only if its sender is master-eligible, as in
  \<open>VoteCollection.addVote\<close>.
\<close>

fun java_call :: "java_state \<Rightarrow> java_action \<Rightarrow> java_state" where
  "java_call
       state
       (Java_Set_Initial_State
            node
            initial_position
            new_value
            initial_accepted_config
            initial_committed_config)
   =
    java_put
        state
        node
        (last_accepted_configuration (java_memory state node) = {})
        ((java_memory state node)\<lparr>
          last_accepted_position       := initial_position,
          last_accepted_value          := new_value,
          last_accepted_configuration  := initial_accepted_config,
          last_committed_configuration := initial_committed_config
        \<rparr>)
        {}"
| "java_call state (Java_Handle_Start_Join voter candidate new_term) =
    (let voter_state = java_memory state voter
     in java_put
            state
            voter
            (current_term voter_state < new_term)
            (voter_state\<lparr>
              current_term                   := new_term,
              join_votes                     := {},
              election_won                   := False,
              last_published_version         := 0,
              last_published_configuration   := last_accepted_configuration voter_state,
              publish_votes                  := {},
              started_join_since_last_reboot := True
            \<rparr>)
            {Join_Msg
                 voter
                 (node_role voter_state)
                 candidate
                 new_term
                 (last_accepted_position voter_state)})"

| "java_call state (Java_Handle_Join voter voter_role candidate join_term voter_position) =
    (let candidate_state = java_memory state candidate;
         new_votes = (if voter_role = Master_Eligible
                      then insert voter (join_votes candidate_state)
                      else join_votes candidate_state);
         won = java_is_election_quorum candidate_state new_votes
     in java_put
            state
            candidate
            (join_term = current_term candidate_state
             \<and> started_join_since_last_reboot candidate_state
             \<and> voter_position \<le> last_accepted_position candidate_state
             \<and> last_accepted_configuration candidate_state \<noteq> {})
            (candidate_state\<lparr>
              join_votes             := new_votes,
              election_won           := won,
              last_published_version := (if won \<and> \<not> election_won candidate_state
                then position_version (last_accepted_position candidate_state)
                else last_published_version candidate_state)
            \<rparr>)
            {})"
(* HandleClientValue handling modelled slightly more coarsely than in the Java: here we broadcast a Publish_Msg for every node in the
   universe, regardless of whether they're running or known to this node or not. The Java implementation only publishes to nodes in the
   cluster state being published. Doesn't affect safety and we don't model liveness here where that overapproximation might be more of
   a concern. *)
| "java_call
       state
       (Java_Handle_Client_Value leader new_term version new_value new_config previous_config)
   =
    (let leader_state = java_memory state leader;
         request = \<lparr>
           publication_position        = \<lparr>position_term = new_term, position_version = version\<rparr>,
           publication_owner           = leader,
           publication_config          = new_config,
           publication_previous_config = previous_config
         \<rparr>
     in java_put
            state
            leader
            (election_won leader_state
             \<and> last_published_version leader_state = position_version (last_accepted_position leader_state)
             \<and> new_term = current_term leader_state
             \<and> last_published_version leader_state < version
             \<and> \<not> (new_config \<noteq> last_accepted_configuration leader_state
                  \<and> last_committed_configuration leader_state \<noteq> last_accepted_configuration leader_state)
             \<and> has_quorum new_config (join_votes leader_state))
            (leader_state\<lparr>
              last_published_version       := version,
              last_published_configuration := new_config,
              publish_votes                := {}
            \<rparr>)
            {Publish_Msg (address_of state leader) (address_of state destination) request new_value
             | destination. True})"
| "java_call state (Java_Handle_Publish_Request node request new_value) =
    (let node_memory_state = java_memory state node
     in java_put
            state
            node
            (position_term (publication_position request) = current_term node_memory_state
             \<and> \<not> (position_term (publication_position request) = position_term (last_accepted_position node_memory_state)
                  \<and> position_version (publication_position request) \<le> position_version (last_accepted_position node_memory_state)))
            (node_memory_state\<lparr>
              last_accepted_position       := publication_position request,
              last_accepted_value          := new_value,
              last_accepted_configuration  := publication_config request,
              last_committed_configuration := publication_previous_config request
            \<rparr>)
            {Response_Msg node (node_role node_memory_state) sender (publication_position request)
             | sender. Publish_Msg sender (address_of state node) request new_value \<in> java_messages state
               \<and> address_node sender = publication_owner request})"
(* PublishResponse handling modelled slightly more coarsely than in the Java: here we broadcast a Commit_Msg for every Publish_Msg
   that got sent, but the Java only emits ApplyCommit messages for responses received. Doesn't affect safety and we don't model
   liveness here where that overapproximation might be more of a concern. *)
| "java_call state (Java_Handle_Publish_Response voter voter_role leader position) =
    (let leader_state = java_memory state leader;
         new_votes = (if voter_role = Master_Eligible
                      then insert voter (publish_votes leader_state)
                      else publish_votes leader_state)
     in java_put
            state
            leader
            (election_won leader_state \<and> position = last_published_position leader_state)
            (leader_state\<lparr>publish_votes := new_votes\<rparr>)
            (if java_is_publish_quorum leader_state new_votes
             then {Commit_Msg leader destination position
                   | destination.
                       \<exists>request payload. Publish_Msg
                                             (address_of state leader)
                                             destination
                                             request
                                             payload
                                            \<in> java_messages state
                                         \<and> publication_position request = position}
             else {}))"
(* A coordinating-only node replaces its disk at its first commit, whatever the position: there is no
   check that the position is ahead of the one that it started with, because it always is. A commit only
   reaches the ephemeral ID that it was addressed to, the leader only addresses it to ephemeral IDs that it
   sent the publication to, and a publication is sent once, so the commit is for a publication that was sent
   after this ephemeral ID started, which is later than the state that the node read from its disk. (The model
   does not prove this: nothing below depends on it. The replaced disk keeps the term and the position that the
   node started with, so it constrains the node's votes in the same way whether or not the commit is ahead.)

   A data node that is not master-eligible persists what it commits (DataOnlyPersistedState): the
   first commit since it started synchronously, and every later one asynchronously. Both write the
   committed state together with its term (data_commit_disk). The first replaces what the node might
   recover. Each later one adds a state that the node might recover, since the worker may not have
   written it, or anything after the first, before a restart. A commit that the class rejects changes nothing.
   Acceptances and term changes of a data node write nothing. Only successful writes are modelled. *)
| "java_call state (Java_Handle_Commit node leader position) =
    (let node_memory_state = java_memory state node;
         committed_memory_state = node_memory_state\<lparr>
           last_committed_configuration := last_accepted_configuration node_memory_state
         \<rparr>;
         accepted = (position_term position = current_term node_memory_state
                     \<and> position = last_accepted_position node_memory_state)
     in case node_role node_memory_state of
          Master_Eligible \<Rightarrow> java_put state node accepted committed_memory_state {}
        | Data_Only \<Rightarrow>
            java_persist
                state
                node
                accepted
                (committed_memory_state\<lparr>first_write_pending := False\<rparr>)
                (if first_write_pending node_memory_state
                 then {data_commit_disk node_memory_state}
                 else insert (data_commit_disk node_memory_state) (java_disks state node))
        | Coordinating_Only \<Rightarrow>
            (case startup_persisted node_memory_state of
               Some (startup_term, startup_position) \<Rightarrow>
                 java_persist
                     state
                     node
                     accepted
                     (committed_memory_state\<lparr>startup_persisted := None\<rparr>)
                     {replaced_disk startup_term startup_position}
             | None \<Rightarrow> java_put state node accepted committed_memory_state {}))"
| "java_call state (Java_Restart node new_role chosen_disk) =
    (if java_decommissioned state node \<or> chosen_disk \<notin> restart_choices state node
     then state
     else java_set
              state
              node
              (restart_disks state node new_role chosen_disk)
              ((startup_memory new_role chosen_disk)\<lparr>ephemeral_id := Suc (ephemeral_id (java_memory state node))\<rparr>))"
| "java_call state (Java_Decommission node) = state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>"

section \<open>Caller contract\<close>

text \<open>
  The class does not enforce everything that it relies on. The caller must
  ensure the following whenever a call changes the state. A call that changes nothing is always
  permitted, whether the class rejects it or not.

  \<^item> Configurations are made of node IDs (the stale marker excepted, and only the
    configurations that the caller supplies must be free of it). A node can change its roles across
    restarts (\<open>Java_Restart\<close>), so any ID may be master-eligible after
    some restart and there is no separate set of eligible IDs.
  \<^item> The \<open>Coordinator\<close> asserts that only a master-eligible node runs \<open>setInitialState\<close>,
    \<open>handleJoin\<close>, \<open>handleClientValue\<close> and \<open>handlePublishResponse\<close>. A node of any role runs
    \<open>handleStartJoin\<close>, \<open>handlePublishRequest\<close> and \<open>handleCommit\<close>.
  \<^item> Bootstrap data is shared: the initial state has term zero, the same value and
    configuration at every node, and is set on a node that has not otherwise
    been used (the assertions of \<open>setInitialState\<close>). The configurations in
    published states contain no stale marker, and a leader's published state
    has the leader's last committed configuration (an assertion of
    \<open>handleClientValue\<close>).
  \<^item> Inputs are authentic: a join, publish request, publish response or commit is
    only supplied if the corresponding message was returned by an earlier call (it is in the
    messages). A join names the receiver's persistent node ID. A publish request, publish response
    or commit must be addressed to the receiver's current ephemeral ID.
  \<^item> A commit that reaches a leader late, for a version other than its last
    published one, is only supplied if it would change nothing, because the leader's
    last committed configuration already equals its last accepted configuration.
    Otherwise the caller must deliver the leader's own commit before it starts
    another publication. Without this, \<open>handleCommit\<close> would make a configuration
    committed that no transition of the abstract model commits.
\<close>

fun caller_contract ::
  "config \<Rightarrow> java_state \<Rightarrow> java_action \<Rightarrow> bool" where
  "caller_contract
       initial_configuration
       state
       (Java_Set_Initial_State
            node
            initial_position
            new_value
            initial_accepted_config
            initial_committed_config)
   =
    (let node_memory_state = java_memory state node
     in node_role node_memory_state = Master_Eligible
        \<and> initial_position = last_accepted_position node_memory_state
        \<and> position_term initial_position = 0
        \<and> initial_accepted_config = initial_configuration
        \<and> initial_committed_config = initial_configuration
        \<and> new_value = initial_value
        \<and> last_committed_configuration node_memory_state = {}
        \<and> last_published_version node_memory_state = 0
        \<and> last_published_configuration node_memory_state = {}
        \<and> \<not> election_won node_memory_state
        \<and> join_votes node_memory_state = {}
        \<and> publish_votes node_memory_state = {})"
| "caller_contract initial_configuration state (Java_Handle_Start_Join voter candidate new_term)
   =
    True"
| "caller_contract
       initial_configuration
       state
       (Java_Handle_Join voter voter_role candidate join_term voter_position)
   =
    (node_role (java_memory state candidate) = Master_Eligible
     \<and> Join_Msg voter voter_role candidate join_term voter_position \<in> java_messages state)"
| "caller_contract
       initial_configuration
       state
       (Java_Handle_Client_Value leader new_term version new_value new_config previous_config)
   =
    (node_role (java_memory state leader) = Master_Eligible
     \<and> new_config \<subseteq> range ConfigNode
     \<and> previous_config = last_committed_configuration (java_memory state leader))"
| "caller_contract initial_configuration state (Java_Handle_Publish_Request node request new_value)
   =
    ((\<exists>sender. Publish_Msg sender (address_of state node) request new_value \<in> java_messages state)
     \<and> publication_config request \<subseteq> range ConfigNode
     \<and> publication_previous_config request \<subseteq> range ConfigNode)"
| "caller_contract
       initial_configuration
       state
       (Java_Handle_Publish_Response voter voter_role leader position)
   =
    (node_role (java_memory state leader) = Master_Eligible
     \<and> Response_Msg voter voter_role (address_of state leader) position \<in> java_messages state)"
| "caller_contract initial_configuration state (Java_Handle_Commit node leader position)
   =
    (let node_memory_state = java_memory state node
     in Commit_Msg leader (address_of state node) position \<in> java_messages state
        \<and> (election_won node_memory_state
           \<and> position_version position \<noteq> last_published_version node_memory_state \<longrightarrow>
            last_committed_configuration node_memory_state = last_accepted_configuration node_memory_state))"
| "caller_contract initial_configuration state (Java_Restart node new_role chosen_disk) = True"
| "caller_contract initial_configuration state (Java_Decommission node) = True"

text \<open>
  The reachable states are those of a caller that respects the contract. A call that
  changes nothing is always permitted.
\<close>

inductive java_reachable ::
  "config \<Rightarrow> java_state \<Rightarrow> bool"
  for initial_configuration where
  init: "initial_configuration \<subseteq> range ConfigNode \<Longrightarrow> initial_configuration \<noteq> {} \<Longrightarrow>
    java_reachable initial_configuration java_initial"
| advance: "java_reachable initial_configuration state \<Longrightarrow>
    (java_call state action \<noteq> state \<longrightarrow> caller_contract initial_configuration state action) \<Longrightarrow>
    java_reachable initial_configuration (java_call state action)"

section \<open>Equations for the persistence of each transition\<close>

text \<open>
  What \<open>java_put\<close> and \<open>java_persist\<close> do to the memory and the recoverable disk states of
  each node, and that they never change the lifecycle of a node apart from its contents.
\<close>

lemma java_put_fields:
  "java_memory (java_put state node condition new_memory new_messages) other =
    (if other = node \<and> java_started state node \<and> condition then new_memory else java_memory state other)"
  "java_disks (java_put state node condition new_memory new_messages) other =
    (if other = node \<and> java_started state node \<and> condition \<and> node_role new_memory = Master_Eligible
     then {disk_of new_memory}
     else java_disks state other)"
  "java_started (java_put state node condition new_memory new_messages) other = java_started state other"
  "java_decommissioned (java_put state node condition new_memory new_messages) other = java_decommissioned state other"
  "java_messages (java_put state node condition new_memory new_messages) =
    (if java_started state node \<and> condition then java_messages state \<union> new_messages else java_messages state)"
  by (cases "java_started state node \<and> condition"; cases "other = node")
     (auto simp: java_put_def java_set_def java_memory_def java_disks_def java_started_def java_decommissioned_def)

lemma java_persist_fields:
  "java_memory (java_persist state node condition new_memory new_disks) other =
    (if other = node \<and> java_started state node \<and> condition then new_memory else java_memory state other)"
  "java_disks (java_persist state node condition new_memory new_disks) other =
    (if other = node \<and> java_started state node \<and> condition then new_disks else java_disks state other)"
  "java_started (java_persist state node condition new_memory new_disks) other = java_started state other"
  "java_decommissioned (java_persist state node condition new_memory new_disks) other = java_decommissioned state other"
  "java_messages (java_persist state node condition new_memory new_disks) = java_messages state"
  by (cases "java_started state node \<and> condition"; cases "other = node")
     (auto simp: java_persist_def java_set_def java_memory_def java_disks_def java_started_def java_decommissioned_def)

text \<open>
  A started node always has some state that it might recover. This holds for every state, not only the
  reachable ones, because every call constructs the set of states from a nonempty one.
\<close>

definition java_disks_nonempty :: "java_state \<Rightarrow> bool" where
  "java_disks_nonempty state \<longleftrightarrow> (\<forall>node. java_disks state node \<noteq> {})"

lemma java_disks_nonempty_initial: "java_disks_nonempty java_initial"
  by (simp add: java_disks_nonempty_def java_disks_def java_initial_def)

lemma restart_choices_nonempty: "restart_choices state node \<noteq> {}" if "java_disks_nonempty state"
  using that unfolding restart_choices_def java_disks_nonempty_def by simp

lemma java_call_disks_nonempty:
  assumes "java_disks_nonempty state"
  shows "java_disks_nonempty (java_call state action)"
proof -
  have put: "java_disks_nonempty (java_put state node condition new_memory new_messages)"
    for node condition new_memory new_messages
    using assms unfolding java_disks_nonempty_def java_put_fields by simp
  have persist: "java_disks_nonempty (java_persist state node condition new_memory new_disks)"
    if "new_disks \<noteq> {}" for node condition new_memory new_disks
    using assms that unfolding java_disks_nonempty_def java_persist_fields by simp
  show ?thesis
  proof (cases action)
    case (Java_Handle_Commit node leader position)
    then show ?thesis
      by (cases "node_role (java_memory state node)"; cases "startup_persisted (java_memory state node)")
         (simp_all add: Let_def put persist split: prod.splits)
  next
    case (Java_Restart node new_role chosen_disk)
    have "restart_choices state node \<noteq> {}" by (rule restart_choices_nonempty[OF assms])
    then show ?thesis
      using assms Java_Restart
      by (auto simp: java_disks_nonempty_def restart_disks_def java_set_def java_disks_def split: node_lifecycle.splits)
  next
    case (Java_Decommission node)
    then show ?thesis
      using assms by (auto simp: java_disks_nonempty_def java_disks_def split: if_splits node_lifecycle.splits)
  qed (simp_all add: Let_def put)
qed

text \<open>
  A restart. A choice that is not one that the node might find, and a decommissioned node, stutter.
  Every legal choice of any state that the node might recover is possible, into any role, whatever the node's
  history: the recoverable states, and the new in-memory state, depend on nothing but the choice and the role.
\<close>

lemma restart_invalid:
  "java_decommissioned state node \<or> chosen_disk \<notin> restart_choices state node \<Longrightarrow>
    java_call state (Java_Restart node new_role chosen_disk) = state"
  by simp

lemma restart_valid:
  assumes "\<not> java_decommissioned state node" "chosen_disk \<in> restart_choices state node"
  shows "java_call state (Java_Restart node new_role chosen_disk) =
    java_set
        state
        node
        (restart_disks state node new_role chosen_disk)
        ((startup_memory new_role chosen_disk)\<lparr>ephemeral_id := Suc (java_ephemeral_id state node)\<rparr>)"
  using assms by simp

lemma restart_possible:
  assumes "\<not> java_decommissioned state node" "chosen_disk \<in> restart_choices state node"
  shows "java_memory (java_call state (Java_Restart node new_role chosen_disk)) node =
          (startup_memory new_role chosen_disk)\<lparr>ephemeral_id := Suc (java_ephemeral_id state node)\<rparr>"
    "java_disks (java_call state (Java_Restart node new_role chosen_disk)) node =
      restart_disks state node new_role chosen_disk"
    "java_started (java_call state (Java_Restart node new_role chosen_disk)) node"
  using assms by simp_all

lemma restart_other:
  "other \<noteq> node \<Longrightarrow> java_memory (java_call state (Java_Restart node new_role chosen_disk)) other = java_memory state other"
  "other \<noteq> node \<Longrightarrow> java_disks (java_call state (Java_Restart node new_role chosen_disk)) other = java_disks state other"
  "other \<noteq> node \<Longrightarrow> java_node (java_call state (Java_Restart node new_role chosen_disk)) other = java_node state other"
  "java_messages (java_call state (Java_Restart node new_role chosen_disk)) = java_messages state"
  by simp_all

lemma restart_disks_master[simp]: "restart_disks state node Master_Eligible chosen_disk = {chosen_disk}"
  by (simp add: restart_disks_def)

lemma restart_disks_not_master[simp]:
  "new_role \<noteq> Master_Eligible \<Longrightarrow> restart_disks state node new_role chosen_disk = restart_choices state node"
  by (simp add: restart_disks_def)

lemma restart_choices_started[simp]: "java_started state node \<Longrightarrow> restart_choices state node = java_disks state node"
  by (simp add: restart_choices_def)

lemma restart_choices_unstarted[simp]:
  "\<not> java_started state node \<Longrightarrow> restart_choices state node = {empty_disk}"
  by (simp add: restart_choices_def)

text \<open>
  The state that a node reads on startup. A master-eligible node, or a coordinating-only node, recovers
  the state in full, so it can be written back unchanged. A data node recovers the skeleton, whose
  term and position are those of the disk state but whose value and configurations are not.
\<close>

lemma disk_of_memory_of_disk[simp]: "disk_of (memory_of_disk role node_disk_state) = node_disk_state"
  by (cases node_disk_state) (simp add: disk_of_def memory_of_disk_def)

lemma startup_memory_full[simp]:
  "new_role \<noteq> Data_Only \<Longrightarrow> startup_memory new_role node_disk_state = memory_of_disk new_role node_disk_state"
  by (simp add: startup_memory_def)

lemma startup_memory_master_disk[simp]:
  "disk_of (startup_memory Master_Eligible node_disk_state) = node_disk_state"
  by simp

lemma data_only_memory_fields[simp]:
  "current_term (data_only_memory_of_disk d) = disk_term d"
  "last_accepted_position (data_only_memory_of_disk d) = disk_position d"
  "last_accepted_value (data_only_memory_of_disk d) = initial_value"
  "last_accepted_configuration (data_only_memory_of_disk d) = stale_config"
  "last_committed_configuration (data_only_memory_of_disk d) = stale_config"
  "last_published_configuration (data_only_memory_of_disk d) = stale_config"
  "last_published_version (data_only_memory_of_disk d) = 0"
  "node_role (data_only_memory_of_disk d) = Data_Only"
  "startup_persisted (data_only_memory_of_disk d) = None"
  "first_write_pending (data_only_memory_of_disk d) = True"
  "join_votes (data_only_memory_of_disk d) = {}"
  "publish_votes (data_only_memory_of_disk d) = {}"
  "election_won (data_only_memory_of_disk d) = False"
  "started_join_since_last_reboot (data_only_memory_of_disk d) = False"
  by (simp_all add: data_only_memory_of_disk_def memory_of_disk_def)

lemma memory_of_disk_fields[simp]:
  "current_term (memory_of_disk role node_disk_state) = disk_term node_disk_state"
  "last_accepted_position (memory_of_disk role node_disk_state) = disk_position node_disk_state"
  "last_accepted_value (memory_of_disk role node_disk_state) = disk_value node_disk_state"
  "last_accepted_configuration (memory_of_disk role node_disk_state) = disk_accepted_configuration node_disk_state"
  "last_committed_configuration (memory_of_disk role node_disk_state) = disk_committed_configuration node_disk_state"
  "last_published_configuration (memory_of_disk role node_disk_state) = disk_accepted_configuration node_disk_state"
  "last_published_version (memory_of_disk role node_disk_state) = 0"
  "node_role (memory_of_disk role node_disk_state) = role"
  "startup_persisted (memory_of_disk role node_disk_state) =
    (if role = Coordinating_Only then Some (disk_term node_disk_state, disk_position node_disk_state) else None)"
  "first_write_pending (memory_of_disk role node_disk_state) = (role = Data_Only)"
  "join_votes (memory_of_disk role node_disk_state) = {}"
  "publish_votes (memory_of_disk role node_disk_state) = {}"
  "election_won (memory_of_disk role node_disk_state) = False"
  "started_join_since_last_reboot (memory_of_disk role node_disk_state) = False"
  by (simp_all add: memory_of_disk_def)

text \<open>
  Term advances and acceptances. A node that is not master-eligible leaves the states that it
  might recover alone, whatever the call changes in memory. A master-eligible node writes through, so only
  the state that it has written is recoverable.
\<close>

lemma start_join_disks:
  "java_disks (java_call state (Java_Handle_Start_Join voter candidate new_term)) other =
    (if other = voter \<and> java_started state voter \<and> current_term (java_memory state voter) < new_term
        \<and> node_role (java_memory state voter) = Master_Eligible
     then {disk_of ((java_memory state voter)\<lparr>
              current_term                   := new_term,
              join_votes                     := {},
              election_won                   := False,
              last_published_version         := 0,
              last_published_configuration   := last_accepted_configuration (java_memory state voter),
              publish_votes                  := {},
              started_join_since_last_reboot := True
            \<rparr>)}
     else java_disks state other)"
  by (simp add: Let_def java_put_fields)

lemma start_join_disks_not_master:
  "node_role (java_memory state voter) \<noteq> Master_Eligible \<Longrightarrow>
    java_disks (java_call state (Java_Handle_Start_Join voter candidate new_term)) other = java_disks state other"
  by (simp add: Let_def java_put_fields)

lemma publish_request_disks_not_master:
  "node_role (java_memory state node) \<noteq> Master_Eligible \<Longrightarrow>
    java_disks (java_call state (Java_Handle_Publish_Request node request new_value)) other = java_disks state other"
  by (simp add: Let_def java_put_fields)

lemma publish_request_disks_master:
  assumes "java_started state node" "node_role (java_memory state node) = Master_Eligible"
    "position_term (publication_position request) = current_term (java_memory state node)"
    "\<not> (position_term (publication_position request) = position_term (last_accepted_position (java_memory state node))
        \<and> position_version (publication_position request)
          \<le> position_version (last_accepted_position (java_memory state node)))"
  shows "java_disks (java_call state (Java_Handle_Publish_Request node request new_value)) node =
    {disk_of ((java_memory state node)\<lparr>
        last_accepted_position       := publication_position request,
        last_accepted_value          := new_value,
        last_accepted_configuration  := publication_config request,
        last_committed_configuration := publication_previous_config request
      \<rparr>)}"
  using assms by (simp add: Let_def java_put_fields)

text \<open>
  Commits. A commit that is not for the node's current term and accepted position is rejected and
  changes nothing. Otherwise it commits the accepted configuration in memory, and writes as follows.
\<close>

lemma commit_rejected:
  "\<not> (position_term position = current_term (java_memory state node)
      \<and> position = last_accepted_position (java_memory state node)) \<Longrightarrow>
    java_call state (Java_Handle_Commit node leader position) = state"
  by (cases "node_role (java_memory state node)"; cases "startup_persisted (java_memory state node)")
     (auto simp: Let_def java_put_def java_persist_def split: prod.splits)

lemma commit_master_eq:
  "node_role (java_memory state node) = Master_Eligible \<Longrightarrow>
    java_call state (Java_Handle_Commit node leader position) =
      java_put state node
        (position_term position = current_term (java_memory state node)
         \<and> position = last_accepted_position (java_memory state node))
        ((java_memory state node)\<lparr>
           last_committed_configuration := last_accepted_configuration (java_memory state node)\<rparr>)
        {}"
  by (simp add: Let_def)

lemma commit_data_eq:
  "node_role (java_memory state node) = Data_Only \<Longrightarrow>
    java_call state (Java_Handle_Commit node leader position) =
      java_persist state node
        (position_term position = current_term (java_memory state node)
         \<and> position = last_accepted_position (java_memory state node))
        ((java_memory state node)\<lparr>
           last_committed_configuration := last_accepted_configuration (java_memory state node),
           first_write_pending := False\<rparr>)
        (if first_write_pending (java_memory state node)
         then {data_commit_disk (java_memory state node)}
         else insert (data_commit_disk (java_memory state node)) (java_disks state node))"
  by (simp add: Let_def)

lemma commit_coordinating_eq:
  "node_role (java_memory state node) = Coordinating_Only \<Longrightarrow>
    java_call state (Java_Handle_Commit node leader position) =
      (case startup_persisted (java_memory state node) of
         Some (startup_term, startup_position) \<Rightarrow>
           java_persist state node
             (position_term position = current_term (java_memory state node)
              \<and> position = last_accepted_position (java_memory state node))
             ((java_memory state node)\<lparr>
                last_committed_configuration := last_accepted_configuration (java_memory state node),
                startup_persisted := None\<rparr>)
             {replaced_disk startup_term startup_position}
       | None \<Rightarrow>
           java_put state node
             (position_term position = current_term (java_memory state node)
              \<and> position = last_accepted_position (java_memory state node))
             ((java_memory state node)\<lparr>
                last_committed_configuration := last_accepted_configuration (java_memory state node)\<rparr>)
             {})"
  by (simp add: Let_def)

locale commit_accepted =
  fixes state :: java_state and node leader :: node and position :: position
  assumes started: "java_started state node"
    and term_ok: "position_term position = current_term (java_memory state node)"
    and position_ok: "position = last_accepted_position (java_memory state node)"
begin

abbreviation memory :: node_memory_state where "memory \<equiv> java_memory state node"

abbreviation committed_memory :: node_memory_state where
  "committed_memory \<equiv> memory\<lparr>last_committed_configuration := last_accepted_configuration memory\<rparr>"

abbreviation after :: java_state where "after \<equiv> java_call state (Java_Handle_Commit node leader position)"

lemma messages: "java_messages after = java_messages state"
  using started term_ok position_ok
  by (cases "node_role memory"; cases "startup_persisted memory")
     (simp_all del: java_call.simps add: commit_master_eq commit_data_eq commit_coordinating_eq java_put_fields java_persist_fields
       split: prod.splits)

lemma others_memory:
  assumes "other \<noteq> node"
  shows "java_memory after other = java_memory state other"
  using assms started term_ok position_ok
  by (cases "node_role memory"; cases "startup_persisted memory")
     (simp_all del: java_call.simps add: commit_master_eq commit_data_eq commit_coordinating_eq java_put_fields java_persist_fields
       split: prod.splits)

lemma others_disks:
  assumes "other \<noteq> node"
  shows "java_disks after other = java_disks state other"
  using assms started term_ok position_ok
  by (cases "node_role memory"; cases "startup_persisted memory")
     (simp_all del: java_call.simps add: commit_master_eq commit_data_eq commit_coordinating_eq java_put_fields java_persist_fields
       split: prod.splits)

lemma master:
  assumes "node_role memory = Master_Eligible"
  shows "java_memory after node = committed_memory"
    "java_disks after node = {disk_of committed_memory}"
  using assms started term_ok position_ok by (simp_all del: java_call.simps add: commit_master_eq java_put_fields)

lemma data_first:
  assumes "node_role memory = Data_Only" "first_write_pending memory"
  shows "java_memory after node = committed_memory\<lparr>first_write_pending := False\<rparr>"
    "java_disks after node = {data_commit_disk memory}"
  using assms started term_ok position_ok by (simp_all del: java_call.simps add: commit_data_eq java_persist_fields)

lemma data_later:
  assumes "node_role memory = Data_Only" "\<not> first_write_pending memory"
  shows "java_memory after node = committed_memory\<lparr>first_write_pending := False\<rparr>"
    "java_disks after node = insert (data_commit_disk memory) (java_disks state node)"
  using assms started term_ok position_ok by (simp_all del: java_call.simps add: commit_data_eq java_persist_fields)

lemma coordinating_first:
  assumes "node_role memory = Coordinating_Only" "startup_persisted memory = Some (startup_term, startup_position)"
  shows "java_memory after node = committed_memory\<lparr>startup_persisted := None\<rparr>"
    "java_disks after node = {replaced_disk startup_term startup_position}"
  using assms started term_ok position_ok by (simp_all del: java_call.simps add: commit_coordinating_eq java_persist_fields)

lemma coordinating_later:
  assumes "node_role memory = Coordinating_Only" "startup_persisted memory = None"
  shows "java_memory after node = committed_memory"
    "java_disks after node = java_disks state node"
  using assms started term_ok position_ok by (simp_all del: java_call.simps add: commit_coordinating_eq java_put_fields)

end

text \<open>
  The disk state that a data node writes has the term of the committed position, the accepted pair, and
  stale configurations, whatever the node's own term is.
\<close>

lemma data_commit_disk_fields[simp]:
  "disk_term (data_commit_disk memory) = position_term (last_accepted_position memory)"
  "disk_position (data_commit_disk memory) = last_accepted_position memory"
  "disk_value (data_commit_disk memory) = last_accepted_value memory"
  "disk_accepted_configuration (data_commit_disk memory) = stale_config"
  "disk_committed_configuration (data_commit_disk memory) = stale_config"
  by (simp_all add: data_commit_disk_def)

lemma replaced_disk_fields[simp]:
  "disk_term (replaced_disk t p) = t"
  "disk_position (replaced_disk t p) = p"
  "disk_value (replaced_disk t p) = initial_value"
  "disk_accepted_configuration (replaced_disk t p) = stale_config"
  "disk_committed_configuration (replaced_disk t p) = stale_config"
  by (simp_all add: replaced_disk_def)

lemma java_reachable_disks_nonempty:
  "java_reachable initial_configuration state \<Longrightarrow> java_disks_nonempty state"
  by (induction rule: java_reachable.induct)
     (simp_all add: java_disks_nonempty_initial java_call_disks_nonempty)

end
