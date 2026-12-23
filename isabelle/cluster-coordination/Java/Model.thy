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
  \<^item> \<open>java_disk\<close> is what the node has written to disk. A master-eligible node uses a
    \<open>LucenePersistedState\<close>, which writes every change to disk before it returns. A data node
    that is not master-eligible uses an \<open>AsyncPersistedState\<close>, whose worker writes the term and
    the last accepted state later. A coordinating-only node uses an \<open>InMemoryPersistedState\<close>, which
    writes nothing to disk as a state changes. It starts from its disk, and replaces its disk once, when
    it first commits a state (see \<open>replaced_disk\<close>). A restart reads the state back from disk.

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
  The first \<open>Java_Restart\<close> starts it, from an empty disk. A started node has what it has written to disk
  and its in-memory state, and a restart replaces its in-memory state with what it reads back from
  its disk. A decommissioned node has no state any more, and is never started again: nothing
  restarts it, and nothing else does anything to it. Each start gives the node a new ephemeral ID.
\<close>

datatype node_lifecycle =
    Never_Started
  | Started "node_disk_state" "node_memory_state"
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
      term_queued                    = False,
      state_queued                   = False,
      claimed_term                   = None,
      claimed_state                  = None,
      startup_persisted              = None,
      ephemeral_id                   = 0
    \<rparr>"

definition java_memory :: "java_state \<Rightarrow> node \<Rightarrow> node_memory_state" where
  "java_memory state node =
    (case java_node state node of Started _ memory \<Rightarrow> memory | _ \<Rightarrow> unstarted_memory)"

definition java_disk :: "java_state \<Rightarrow> node \<Rightarrow> node_disk_state" where
  "java_disk state node =
    (case java_node state node of Started disk _ \<Rightarrow> disk | _ \<Rightarrow> unstarted_disk)"

definition java_started :: "java_state \<Rightarrow> node \<Rightarrow> bool" where
  "java_started state node \<longleftrightarrow> (\<exists>disk memory. java_node state node = Started disk memory)"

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
  \<open>java_set state node disk memory\<close> is \<open>state\<close> with \<open>node\<close> started with the given disk and
  in-memory state.
\<close>

definition java_set ::
  "java_state \<Rightarrow> node \<Rightarrow> node_disk_state \<Rightarrow> node_memory_state \<Rightarrow> java_state" where
  "java_set state node disk memory = state\<lparr>java_node := (java_node state)(node := Started disk memory)\<rparr>"

lemma java_set_simps[simp]:
  "java_memory (java_set state node disk memory) node = memory"
  "java_disk (java_set state node disk memory) node = disk"
  "other \<noteq> node \<Longrightarrow> java_memory (java_set state node disk memory) other = java_memory state other"
  "other \<noteq> node \<Longrightarrow> java_disk (java_set state node disk memory) other = java_disk state other"
  "java_messages (java_set state node disk memory) = java_messages state"
  "java_started (java_set state node disk memory) node"
  "other \<noteq> node \<Longrightarrow> java_started (java_set state node disk memory) other = java_started state other"
  "\<not> java_decommissioned (java_set state node disk memory) node"
  "other \<noteq> node \<Longrightarrow> java_decommissioned (java_set state node disk memory) other = java_decommissioned state other"
  "other \<noteq> node \<Longrightarrow> java_node (java_set state node disk memory) other = java_node state other"
  by (simp_all add: java_set_def java_memory_def java_disk_def java_started_def java_decommissioned_def)

lemma java_set_same:
  "java_started state node \<Longrightarrow> java_set state node (java_disk state node) (java_memory state node) = state"
  by (cases "java_node state node")
     (auto simp: java_set_def java_started_def java_memory_def java_disk_def fun_upd_idem_iff)

lemma java_set_messages[simp]:
  "java_memory (state\<lparr>java_messages := new_messages\<rparr>) node = java_memory state node"
  "java_disk (state\<lparr>java_messages := new_messages\<rparr>) node = java_disk state node"
  "java_started (state\<lparr>java_messages := new_messages\<rparr>) node = java_started state node"
  "java_decommissioned (state\<lparr>java_messages := new_messages\<rparr>) node = java_decommissioned state node"
  "java_node (state\<lparr>java_messages := new_messages\<rparr>) node = java_node state node"
  by (simp_all add: java_memory_def java_disk_def java_started_def java_decommissioned_def)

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
  one for each write of the worker of an \<open>AsyncPersistedState\<close>. Each takes the node that makes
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
  \<^item> \<open>Java_Restart node new_role\<close>: a restart of \<open>node\<close>, with a new ephemeral ID and the role
    \<open>new_role\<close>, in which \<open>CoordinationState\<close> is rebuilt from the persisted state. The first
    start of a node reads an empty disk, which has the value \<open>initial_value\<close> and the zero position.
  \<^item> \<open>Java_Decommission node\<close>: the node is removed from the cluster for good. Whatever it has is gone,
    and it is never restarted.
  \<^item> \<open>Java_Claim_Persist node\<close>, \<open>Java_Persist_Term node\<close> and \<open>Java_Persist_State node\<close>: the
    steps of one run of the worker of \<open>node\<close>'s \<open>AsyncPersistedState\<close> (\<open>doRun\<close>). It claims the
    queued term and state, under the mutex, and then writes the term and the state that it claimed.
\<close>

datatype java_action =
    Java_Set_Initial_State node position cluster_state config config
  | Java_Handle_Start_Join node node nat
  | Java_Handle_Join node role node nat position
  | Java_Handle_Client_Value node nat nat cluster_state config config
  | Java_Handle_Publish_Request node publication cluster_state
  | Java_Handle_Publish_Response node role node position
  | Java_Handle_Commit node node position
  | Java_Restart node role
  | Java_Decommission node
  | Java_Claim_Persist node
  | Java_Persist_Term node
  | Java_Persist_State node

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
  A restart with the given new role. The node's in-memory state is read back from its disk, whatever
  its role, and the disk is not changed. The state is the initial value, and the zero position, if the
  disk is empty. The node has a new ephemeral ID, one more than its last.

  \<^bold>\<open>Coordinating-only nodes.\<close> Java used to start a coordinating-only node from an empty state
  (\<open>createInMemoryPersistedState\<close>) and to write that empty state over its disk. A node that had been
  master-eligible then lost the term and the position of the last accepted state that it had voted from, and
  could vote again in terms in which it had already voted. This was fixed in
  \<^url>\<open>https://github.com/elastic/elasticsearch/pull/167773\<close> ("Preserve coordination state on
  coordinating nodes"), and the model follows the fixed behaviour:

  \<^item> A coordinating-only node reads the term and the last accepted state of its disk, like any other
    node, and writes nothing when it starts, so nothing is destroyed.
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
  The in-memory state that a node has just after it reads its disk. Its ephemeral ID is a placeholder:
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
      term_queued                    = False,
      state_queued                   = False,
      claimed_term                   = None,
      claimed_state                  = None,
      startup_persisted              = (if new_role = Coordinating_Only
                                        then Some (disk_term node_disk_state, disk_position node_disk_state)
                                        else None),
      ephemeral_id                   = 0
    \<rparr>"

text \<open>
  The only ways that a call changes the state. \<open>java_put\<close>: if the node has started and the condition holds the node's
  in-memory state is replaced and the messages are added to the messages set. Otherwise nothing
  changes: this is a call that \<open>CoordinationState\<close> rejects with a
  \<open>CoordinationStateRejectedException\<close>. A master-eligible node's persisted state writes through
  to the disk before the call returns. Each call below passes the conditions that it checks, which
  exclude the Java assertions. The caller contract states those assertions that constrain the
  caller. \<open>java_persist\<close> is a write to the disk of a node that is not master-eligible: a step of the
  worker of an \<open>AsyncPersistedState\<close>, or the replacement of the disk of a coordinating-only node (see
  \<open>replaced_disk\<close>). It changes the disk and the in-memory state, and adds no messages.
\<close>

definition java_put ::
  "java_state \<Rightarrow> node \<Rightarrow> bool \<Rightarrow> node_memory_state \<Rightarrow> message set \<Rightarrow> java_state" where
  "java_put state node condition new_node_memory_state new_messages =
    (if java_started state node \<and> condition
     then (java_set
               state
               node
               (if node_role new_node_memory_state = Master_Eligible
                then disk_of new_node_memory_state
                else java_disk state node)
               new_node_memory_state)
            \<lparr>java_messages := java_messages state \<union> new_messages\<rparr>
     else state)"

lemma java_put_changed:
  "java_put state node condition new_node_memory_state new_messages \<noteq> state \<Longrightarrow> java_started state node
                                                                              \<and> condition"
  by (cases "java_started state node \<and> condition") (simp_all add: java_put_def)

definition java_persist ::
  "java_state \<Rightarrow> node \<Rightarrow> bool \<Rightarrow> node_memory_state \<Rightarrow> node_disk_state \<Rightarrow> java_state" where
  "java_persist state node condition new_node_memory_state new_node_disk_state =
    (if java_started state node \<and> condition
     then java_set state node new_node_disk_state new_node_memory_state
     else state)"

lemma java_persist_changed:
  "java_persist state node condition new_node_memory_state new_node_disk_state \<noteq> state \<Longrightarrow>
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
            (queue_term (voter_state\<lparr>
              current_term                   := new_term,
              join_votes                     := {},
              election_won                   := False,
              last_published_version         := 0,
              last_published_configuration   := last_accepted_configuration voter_state,
              publish_votes                  := {},
              started_join_since_last_reboot := True
            \<rparr>))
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
            (queue_state (node_memory_state\<lparr>
              last_accepted_position       := publication_position request,
              last_accepted_value          := new_value,
              last_accepted_configuration  := publication_config request,
              last_committed_configuration := publication_previous_config request
            \<rparr>))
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
   node started with, so it constrains the node's votes in the same way whether or not the commit is ahead.) *)
| "java_call state (Java_Handle_Commit node leader position) =
    (let node_memory_state = java_memory state node;
         committed_memory_state = queue_state (node_memory_state\<lparr>
           last_committed_configuration := last_accepted_configuration node_memory_state
         \<rparr>);
         accepted = (position_term position = current_term node_memory_state
                     \<and> position = last_accepted_position node_memory_state)
     in case startup_persisted node_memory_state of
          Some (startup_term, startup_position) \<Rightarrow>
            if node_role node_memory_state = Coordinating_Only
            then java_persist
                     state
                     node
                     accepted
                     (committed_memory_state\<lparr>startup_persisted := None\<rparr>)
                     (replaced_disk startup_term startup_position)
            else java_put state node accepted committed_memory_state {}
        | None \<Rightarrow> java_put state node accepted committed_memory_state {})"
| "java_call state (Java_Restart node new_role) =
    (if java_decommissioned state node
     then state
     else
       let old_disk = (if java_started state node
                       then java_disk state node
                       else empty_disk)
       in java_set
              state
              node
              old_disk
              ((memory_of_disk new_role old_disk)\<lparr>ephemeral_id := Suc (ephemeral_id (java_memory state node))\<rparr>))"
| "java_call state (Java_Decommission node) = state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>"
(* The worker of an AsyncPersistedState runs one task (doRun) at a time, on a single thread. The task
   claims the queued term and the queued state together, under the mutex, which clears the flags
   and reads the current term and last accepted state (Java_Claim_Persist). Then it writes the term
   that it claimed, and then the state that it claimed (Java_Persist_Term and Java_Persist_State),
   without the mutex, so the node moves on in the meantime, and the next call that queues a write
   schedules the next task. It writes what it claimed, even if the node has moved on since.

   A task writes the term before the state. This is what keeps the term on disk from falling below
   the term of the position on disk. Nothing else restricts when the state is written. In
   particular the term on disk may already have moved beyond the term of the position that is
   written, for a node that accepted a publication and then joined a later term before its worker
   ran. The abstract model has no transition for that write, which is why the link treats the
   acceptances of a node that is not master-eligible as invisible until its next restart (see
   Link.thy).

   Scheduling. setCurrentTerm and setLastAcceptedState schedule a task only when they set a flag
   while the other flag is clear, that is, when no write was queued before. The executor has one
   thread and room for one waiting task (createAsyncPersistedStateExecutor). Only a task's claim
   clears the flags, so a task is waiting exactly when at least one flag is set, and there is never
   a second waiting task: a call that sets a flag while the other is set joins the waiting task, and
   a call that sets a flag after a claim schedules the next task, which waits for the running one
   to finish its writes. A waiting task therefore never finds both flags clear, and the executor
   never rejects a task (apart from at shutdown, which a restart models by dropping the claims).
   This is why Java_Claim_Persist needs no state of its own for the scheduler: its guard, that a
   flag is set and that the previous task has written everything that it claimed (so its claims
   are clear), says that a task is waiting and that the thread is free.

   Not modelled: a write that fails, in which case the worker logs the exception, and the task ends
   without writing what it still has to write. *)
| "java_call state (Java_Claim_Persist node) =
    (let node_memory_state = java_memory state node
     in java_put
            state
            node
            (node_role node_memory_state = Data_Only
             \<and> claimed_term node_memory_state = None
             \<and> claimed_state node_memory_state = None
             \<and> (term_queued node_memory_state \<or> state_queued node_memory_state))
            (node_memory_state\<lparr>
              term_queued   := False,
              state_queued  := False,
              claimed_term  := (if term_queued node_memory_state then Some (current_term node_memory_state) else None),
              claimed_state := (if state_queued node_memory_state
                                then Some (last_accepted_position node_memory_state, last_accepted_value node_memory_state)
                                else None)
            \<rparr>)
            {})"
| "java_call state (Java_Persist_Term node) =
    (let node_memory_state = java_memory state node
     in java_persist
            state
            node
            (node_role node_memory_state = Data_Only \<and> claimed_term node_memory_state \<noteq> None)
            (node_memory_state\<lparr>claimed_term := None\<rparr>)
            ((java_disk state node)\<lparr>disk_term := the (claimed_term node_memory_state)\<rparr>))"
| "java_call state (Java_Persist_State node) =
    (let node_memory_state = java_memory state node
     in java_persist
            state
            node
            (node_role node_memory_state = Data_Only
             \<and> claimed_term node_memory_state = None
             \<and> claimed_state node_memory_state \<noteq> None)
            (node_memory_state\<lparr>claimed_state := None\<rparr>)
            ((java_disk state node)\<lparr>
              disk_position                := fst (the (claimed_state node_memory_state)),
              disk_value                   := snd (the (claimed_state node_memory_state)),
              disk_accepted_configuration  := stale_config,
              disk_committed_configuration := stale_config
            \<rparr>))"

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
    \<open>handleStartJoin\<close>, \<open>handlePublishRequest\<close> and \<open>handleCommit\<close>. The worker of an
    \<open>AsyncPersistedState\<close> only exists on a data node that is not master-eligible.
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
| "caller_contract initial_configuration state (Java_Restart node new_role) = True"
| "caller_contract initial_configuration state (Java_Decommission node) = True"
| "caller_contract initial_configuration state (Java_Claim_Persist node) = True"
| "caller_contract initial_configuration state (Java_Persist_Term node) = True"
| "caller_contract initial_configuration state (Java_Persist_State node) = True"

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

end
