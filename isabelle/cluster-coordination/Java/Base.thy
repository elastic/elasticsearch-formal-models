theory Base
  imports "../Basics/Publication" "../Basics/Quorum"
begin

section \<open>Definitions for the Java transcription\<close>

text \<open>
  The role with which a node is running. A master-eligible node can vote and lead, whether or not
  it is also a data node, and persists its state synchronously. A data node that is not
  master-eligible persists its state asynchronously. A coordinating-only node does not persist
  its state. Every role runs \<open>handleStartJoin\<close>, \<open>handlePublishRequest\<close> and \<open>handleCommit\<close> on its
  own in-memory state, but only a master-eligible node can lead.
\<close>

datatype role = Master_Eligible | Data_Only | Coordinating_Only

text \<open>
  The cluster states that nodes accept and publish, which the protocol never inspects, and the
  state with which every node starts: the empty cluster state that a node that reads an empty disk
  has. The type is opaque, and nothing is known about its values except that this one exists.
\<close>

typedecl cluster_state

axiomatization initial_value :: cluster_state

text \<open>
  The messages that nodes exchange. Each corresponds to a Java object:
  \<open>Join_Msg\<close> to \<open>Join\<close>, \<open>Publish_Msg\<close> to \<open>PublishRequest\<close>,
  \<open>Response_Msg\<close> to \<open>PublishResponse\<close> and \<open>Commit_Msg\<close> to
  \<open>ApplyCommitRequest\<close>. The model includes the transport destination of publications, responses
  and commits as an address, a node together with its ephemeral ID. Delivery requires that ephemeral
  ID to match the recipient's current one. A join vote names the candidate by persistent node ID,
  as in \<open>Join.masterCandidateMatches\<close>, so the voter can resend the same vote to a later incarnation
  of the candidate. A \<open>Join\<close> and a \<open>PublishResponse\<close> are votes. The receiver counts a vote only if
  the sender is master-eligible (\<open>VoteCollection.addVote\<close>), so a vote carries the role of the
  ephemeral ID that sent it, as the \<open>DiscoveryNode\<close> of the sender does.

  \<^item> \<open>Join_Msg voter voter_role candidate join_term voter_position\<close> is a vote by \<open>voter\<close> for
    the node \<open>candidate\<close> in \<open>join_term\<close>, from last accepted position
    \<open>voter_position\<close>.
  \<^item> \<open>Publish_Msg sender destination request new_value\<close> is for the address \<open>destination\<close>,
    from the address \<open>sender\<close> of the leader, which is where the response goes.
  \<^item> \<open>Response_Msg voter voter_role leader position\<close> is the response of \<open>voter\<close> to the address
    \<open>leader\<close>.
  \<^item> \<open>Commit_Msg leader destination position\<close> is the commit of node \<open>leader\<close> for the address
    \<open>destination\<close>.

  The publication metadata reuses the abstract record. The value being published is a
  separate message field and is never changed by message delivery. A position is a term and a version.
\<close>

record address =
  address_node :: node
  address_ephemeral_id :: nat

datatype message =
    Join_Msg node role node nat position
  | Publish_Msg address address publication cluster_state
  | Response_Msg node role address position
  | Commit_Msg node address position

text \<open>
  What a node has written to disk: its term and its last accepted state, as in the Lucene index
  (\<open>PersistedClusterStateService\<close>). A restart reads this state back. The disk is not
  affected by the transient fields of \<open>CoordinationState\<close>.
\<close>

record node_disk_state =
  disk_term :: nat
  disk_position :: position
  disk_value :: cluster_state
  disk_accepted_configuration :: config
  disk_committed_configuration :: config

text \<open>
  The in-memory state of one node: the fields of \<open>PersistedState\<close> as the node's
  \<open>CoordinationState\<close> sees them, and the transient fields of \<open>CoordinationState\<close>. Each field has
  the name of the Java field or getter that it models. The last accepted term and version form a
  single position. A vote collection is represented by its set of node IDs. The last two fields
  are the \<open>newCurrentTermQueued\<close> and \<open>newStateQueued\<close> flags of \<open>AsyncPersistedState\<close>, which say
  that the term, or the accepted state, is waiting to be written to disk. They are only ever set
  on a data node that is not master-eligible.

  The fields \<open>claimed_term\<close> and \<open>claimed_state\<close> are the term and the last accepted state (position and
  value) that the worker of \<open>AsyncPersistedState\<close> has claimed, in \<open>doRun\<close>, and has not yet written. They are
  the local variables \<open>term\<close> and \<open>clusterState\<close> of that method, which the worker reads under the mutex, and
  they are only ever set on a data node that is not master-eligible. The worker writes what it claimed, even if the
  node has moved on since, and it writes the term before the state.

  The field \<open>startup_persisted\<close> is the current term and the position of the last accepted state that a
  coordinating-only node read from its disk when it started, which is all that it needs to remember
  of it. It is \<open>None\<close> once the node has no more to write: it writes its disk once, and then never
  again (see \<open>Model\<close>). A node of any other role has \<open>None\<close>.

  The field \<open>ephemeral_id\<close> is the ephemeral ID of the node that this state belongs to, as a number that
  each restart increases. A publication, response or commit addressed to an earlier ephemeral ID
  never reaches this one.
\<close>

record node_memory_state =
  current_term :: nat
  last_accepted_position :: position
  last_accepted_value :: cluster_state
  last_accepted_configuration :: config
  last_committed_configuration :: config
  join_votes :: "node set"
  started_join_since_last_reboot :: bool
  election_won :: bool
  last_published_version :: nat
  last_published_configuration :: config
  publish_votes :: "node set"
  node_role :: role
  term_queued :: bool
  state_queued :: bool
  claimed_term :: "nat option"
  claimed_state :: "(position \<times> cluster_state) option"
  startup_persisted :: "(nat \<times> position) option"
  ephemeral_id :: nat

text \<open>
  A node that is not master-eligible but holds data persists its term and its last accepted state
  asynchronously (\<open>GatewayMetaState.AsyncPersistedState\<close>), and replaces both voting
  configurations of the state that it writes with a marker configuration
  (\<open>AsyncPersistedState.resetVotingConfiguration\<close>). The marker contains the single ID
  \<open>STALE_STATE_CONFIG_NODE_ID\<close>, which no real node has. A node that later restarts as
  master-eligible reads this state back. It cannot win an election with such a configuration,
  because no vote is ever cast by the marker's node. The model represents the marker as
  the configuration element \<open>StaleConfigurationMarker\<close>, which is distinct from every
  \<open>ConfigNode\<close>.
\<close>

definition stale_config :: config where
  "stale_config = {StaleConfigurationMarker}"

lemma stale_config_nonempty[simp]: "stale_config \<noteq> {}" "{} \<noteq> stale_config"
  by (simp_all add: stale_config_def)

definition disk_of :: "node_memory_state \<Rightarrow> node_disk_state" where
  "disk_of node_memory_state =
    \<lparr>
      disk_term                    = current_term node_memory_state,
      disk_position                = last_accepted_position node_memory_state,
      disk_value                   = last_accepted_value node_memory_state,
      disk_accepted_configuration  = last_accepted_configuration node_memory_state,
      disk_committed_configuration = last_committed_configuration node_memory_state
    \<rparr>"

text \<open>
  A data node that is not master-eligible queues the writes of its term and of its last accepted
  state for its worker (\<open>AsyncPersistedState.setCurrentTerm\<close> and \<open>setLastAcceptedState\<close>). The
  accepted state is queued again when a commit changes it, which is an over-approximation: the
  state is only queued if the commit changes the metadata, and the model has no cluster UUID.
\<close>

definition queue_term :: "node_memory_state \<Rightarrow> node_memory_state" where
  "queue_term node_memory_state =
    (if node_role node_memory_state = Data_Only then node_memory_state\<lparr>term_queued := True\<rparr> else node_memory_state)"

definition queue_state :: "node_memory_state \<Rightarrow> node_memory_state" where
  "queue_state node_memory_state =
    (if node_role node_memory_state = Data_Only then node_memory_state\<lparr>state_queued := True\<rparr> else node_memory_state)"

text \<open>
  Queueing a write changes only the flags.
\<close>

lemma queue_fields[simp]:
  "node_role (queue_term node_memory_state) = node_role node_memory_state"
  "node_role (queue_state node_memory_state) = node_role node_memory_state"
  "startup_persisted (queue_term node_memory_state) = startup_persisted node_memory_state"
  "ephemeral_id (queue_term node_memory_state) = ephemeral_id node_memory_state"
  "ephemeral_id (queue_state node_memory_state) = ephemeral_id node_memory_state"
  "claimed_term (queue_term node_memory_state) = claimed_term node_memory_state"
  "claimed_term (queue_state node_memory_state) = claimed_term node_memory_state"
  "claimed_state (queue_term node_memory_state) = claimed_state node_memory_state"
  "claimed_state (queue_state node_memory_state) = claimed_state node_memory_state"
  "term_queued (queue_term node_memory_state) = (term_queued node_memory_state
                                                 \<or> node_role node_memory_state = Data_Only)"
  "state_queued (queue_state node_memory_state) = (state_queued node_memory_state
                                                   \<or> node_role node_memory_state = Data_Only)"
  "term_queued (queue_state node_memory_state) = term_queued node_memory_state"
  "state_queued (queue_term node_memory_state) = state_queued node_memory_state"
  "startup_persisted (queue_state node_memory_state) = startup_persisted node_memory_state"
  "current_term (queue_term node_memory_state) = current_term node_memory_state"
  "current_term (queue_state node_memory_state) = current_term node_memory_state"
  "election_won (queue_term node_memory_state) = election_won node_memory_state"
  "election_won (queue_state node_memory_state) = election_won node_memory_state"
  "join_votes (queue_term node_memory_state) = join_votes node_memory_state"
  "join_votes (queue_state node_memory_state) = join_votes node_memory_state"
  "publish_votes (queue_term node_memory_state) = publish_votes node_memory_state"
  "publish_votes (queue_state node_memory_state) = publish_votes node_memory_state"
  by (simp_all add: queue_term_def queue_state_def)

text \<open>
  The position of the last published state is the current term together with the
  last published version, as in \<open>handlePublishResponse\<close>. The position of a
  publication request is its term and version.
\<close>

abbreviation last_published_position :: "node_memory_state \<Rightarrow> position" where
  "last_published_position node_memory_state \<equiv>
    \<lparr>
      position_term    = current_term node_memory_state,
      position_version = last_published_version node_memory_state
    \<rparr>"

end
