theory Link
  imports Model "../Abstract/Current_History"
begin


section \<open>Relating the Java transcription to the abstract model\<close>

text \<open>
  The Java transcription of \<open>Model\<close> refines the abstract model of the abstract theories (\<open>State\<close> and the theories that import it).
  The relation \<open>linked initial_configuration state abstract_state\<close> holds between a Java state
  \<open>state\<close> and an abstract state \<open>abstract_state\<close> when the abstract state describes each node
  (\<open>node_link\<close>), the in-memory state and the set of recoverable disk states of each node that is not
  master-eligible are related to it (\<open>memory_link\<close>, \<open>disk_link\<close>), and each message
  (\<open>wire_link\<close>) corresponds to it.

  The abstract node of a master-eligible node is its state on disk, which its in-memory state writes
  through to, and the set of states that it might recover is the singleton of that state. The abstract node
  of any other node is frozen: nobody counts its votes or its acceptances, so the abstract model does not
  follow what the node writes to disk. Every state that such a node might recover only has to be one that the
  abstract node could catch up with (\<open>disk_catch_up\<close>), because a node votes from its disk after a restart:
  a restart into a master-eligible role makes the abstract node catch up with the state that it chooses, once.
  There is no ghost state: \<open>disk_catch_up\<close> is a declarative condition on one candidate.

  Every Java call is simulated by at most one abstract transition, or by a chain of silent
  transitions (\<open>abstract_moves\<close>), so the safety properties of the abstract model hold in the Java
  model.
  Everything in this theory is a proof aid with no counterpart in the Java code.
\<close>

text \<open>
  \<open>has_quorum\<close> of \<open>Model\<close>, which follows \<open>VotingConfiguration.hasQuorum\<close>, is the \<open>quorum\<close> of
  the abstract model.
\<close>

lemma has_quorum_eq[simp]: "has_quorum configuration votes = quorum configuration votes"
  unfolding has_quorum_def quorum_def majority_def by auto

text \<open>
  The abstract model gives a node with no history the position \<open>position_zero\<close>, whereas
  the position of a node at term zero carries the node's initial version.
  \<open>normalized\<close> maps every position at term zero to \<open>position_zero\<close>.
\<close>

definition normalized :: "position \<Rightarrow> position" where
  "normalized position = (if position_term position = 0 then position_zero else position)"

lemma normalized_mono:
  "position \<le> other_position \<Longrightarrow> normalized position \<le> normalized other_position"
  by (cases position; cases other_position) (auto simp: normalized_def position_le_iff)

lemma quorum_nonempty: "quorum initial_configuration votes \<Longrightarrow> initial_configuration \<noteq> {}"
  unfolding quorum_def majority_def voting_nodes_of_def by auto

text \<open>A superset of a quorum is a quorum.\<close>

lemma quorum_grow:
  assumes quorate: "quorum initial_configuration votes"
  assumes subset: "votes \<subseteq> more_votes"
  shows "quorum initial_configuration more_votes"
proof -
  have finite_voters: "finite (voting_nodes_of initial_configuration)"
    using quorate unfolding quorum_def majority_def by simp
  have "card (voting_nodes_of initial_configuration \<inter> votes) \<le> card (voting_nodes_of initial_configuration \<inter> more_votes)"
    by (rule card_mono) (use finite_voters subset in auto)
  with quorate finite_voters show ?thesis unfolding quorum_def majority_def by auto
qed

lemma is_election_quorum_insert:
  "java_is_election_quorum node_memory_state votes \<Longrightarrow>
    java_is_election_quorum node_memory_state (insert voter votes)"
  unfolding java_is_election_quorum_def by (auto intro: quorum_grow)

text \<open>
  The marker configuration \<open>stale_config\<close> has no real node in it, so no set of votes is a quorum of it.
  A node that has won an election therefore has real configurations: nobody votes as the stale
  marker.
\<close>

lemma quorum_stale: "\<not> quorum stale_config votes"
  unfolding quorum_def majority_def stale_config_def voting_nodes_of_def by simp

lemma quorum_not_stale:
  assumes "quorum configuration votes"
  shows "configuration \<noteq> stale_config"
  using assms quorum_stale by blast

text \<open>
  What a leader has published. Either it has won its election but not yet
  published, so the abstract tip is behind the term and equals its durable
  history, or it has published its tip, which is in \<open>publications_sent\<close> and matches
  its last published position and configuration.
\<close>

definition known_tip :: "config \<Rightarrow> abstract_state \<Rightarrow> node \<Rightarrow> node_memory_state \<Rightarrow> bool" where
  "known_tip initial_configuration abstract_state node node_memory_state \<longleftrightarrow>
    (term_of_tip_of (abstract_model.current_published_history abstract_state node) < current_term node_memory_state
     \<and> abstract_model.current_published_history abstract_state node = publications_accepted abstract_state node
     \<and> last_published_version node_memory_state = position_version (last_accepted_position node_memory_state))
    \<or> (abstract_model.current_published_history abstract_state node \<in> publications_sent abstract_state
       \<and> position_of_tip_of (abstract_model.current_published_history abstract_state node) = last_published_position node_memory_state
       \<and> owner_of_tip_of (abstract_model.current_published_history abstract_state node) = node
       \<and> last_published_configuration node_memory_state = config_of_tip_of initial_configuration (abstract_model.current_published_history abstract_state node)
       \<and> quorum (previous_config_of_tip_of initial_configuration (abstract_model.current_published_history abstract_state node)) (join_votes node_memory_state)
       \<and> quorum (config_of_tip_of initial_configuration (abstract_model.current_published_history abstract_state node)) (join_votes node_memory_state)
       \<and> (last_published_version node_memory_state = position_version (last_accepted_position node_memory_state) \<longrightarrow>
           abstract_model.current_published_history abstract_state node = publications_accepted abstract_state node))"

text \<open>
  The correspondence for one master-eligible node, between the abstract state and the node's in-memory state,
  which its disk equals (\<open>disk_of\<close>): what the node has on disk, together with its transient state. The
  abstract model describes the state on disk, since that is what the node votes from after a
  restart. The term is that of the abstract node. The last accepted position and configuration
  are those of the tip of its durable history, and an empty last accepted configuration means that
  there is no history. The last committed configuration is that of the abstract node, with the
  empty configuration standing for the initial one. The persisted configurations can instead both
  be the stale marker, in which case the abstract committed configuration is unconstrained: such a
  node cannot win an election, because the marker's node never votes (\<open>quorum_stale\<close>).

  For a master-eligible node that has started a join since its last restart, the term is positive and
  \<open>election_won\<close> holds exactly when the abstract node is an active leader. The abstract model does
  not record restarts, so after a restart \<open>election_won\<close> may be false for an active leader, and then
  the node cannot win again in its term. Whenever \<open>election_won\<close> holds, the node has started a join, its
  last committed configuration is effective for its current published history, and its election was won
  by a quorum of its join votes. A master-eligible node's join votes were cast for it in this term, with
  positions no later than its last accepted position. A node that has won an election is
  master-eligible, and a node that is not has no votes.\<close>

text \<open>
  The correspondence has two parts. \<open>persisted_link\<close> relates the node's state on disk to the
  abstract node, and depends only on the persisted fields of the node. \<open>transient_link\<close> relates the
  transient state of the node.
\<close>

definition persisted_link :: "config \<Rightarrow> abstract_state \<Rightarrow> node \<Rightarrow> node_memory_state \<Rightarrow> bool" where
  "persisted_link initial_configuration abstract_state node node_memory_state \<longleftrightarrow>
    current_term node_memory_state = current_term_of abstract_state node
    \<and> normalized (last_accepted_position node_memory_state) = position_of_tip_of (publications_accepted abstract_state node)
    \<and> (if last_accepted_configuration node_memory_state = {}
       then publications_accepted abstract_state node = []
            \<and> last_committed_configuration node_memory_state = {}
       else last_accepted_configuration node_memory_state = config_of_tip_of initial_configuration (publications_accepted abstract_state node)
            \<or> last_accepted_configuration node_memory_state = stale_config
              \<and> last_committed_configuration node_memory_state = stale_config)
    \<and> (last_committed_configuration node_memory_state = stale_config
       \<or> last_committed_configuration_of abstract_state node =
           (if last_committed_configuration node_memory_state = {} then initial_configuration
            else last_committed_configuration node_memory_state))"

definition transient_link :: "config \<Rightarrow> abstract_state \<Rightarrow> node \<Rightarrow> node_memory_state \<Rightarrow> bool" where
  "transient_link initial_configuration abstract_state node node_memory_state \<longleftrightarrow>
    (node_role node_memory_state = Master_Eligible \<longrightarrow>
      (started_join_since_last_reboot node_memory_state \<longrightarrow> 0 < current_term_of abstract_state node
                                                          \<and> election_won node_memory_state = abstract_model.active_leader abstract_state node)
      \<and> (election_won node_memory_state \<longrightarrow> started_join_since_last_reboot node_memory_state
                                          \<and> abstract_model.effective_config
                                                initial_configuration
                                                (publications_committed abstract_state)
                                                (abstract_model.current_published_history abstract_state node)
                                                (last_committed_configuration_of abstract_state node)))
    \<and> abstract_model.fresh_votes
          abstract_state
          node
          (current_term_of abstract_state node)
          (publications_accepted abstract_state node)
          (join_votes node_memory_state)
    \<and> (election_won node_memory_state \<longrightarrow>
        java_is_election_quorum node_memory_state (join_votes node_memory_state)
        \<and> known_tip initial_configuration abstract_state node node_memory_state)
    \<and> (election_won node_memory_state \<longrightarrow> node_role node_memory_state = Master_Eligible)
    \<and> (node_role node_memory_state = Master_Eligible
       \<or> join_votes node_memory_state = {} \<and> publish_votes node_memory_state = {})"

definition node_link :: "config \<Rightarrow> abstract_state \<Rightarrow> node \<Rightarrow> node_memory_state \<Rightarrow> bool" where
  "node_link initial_configuration abstract_state node node_memory_state \<longleftrightarrow>
    persisted_link initial_configuration abstract_state node node_memory_state
    \<and> transient_link initial_configuration abstract_state node node_memory_state"

lemmas node_link_defs = node_link_def persisted_link_def transient_link_def

lemma node_linkD:
  assumes "node_link initial_configuration abstract_state node node_memory_state"
  shows "current_term node_memory_state = current_term_of abstract_state node"
    "node_role node_memory_state = Master_Eligible \<Longrightarrow> started_join_since_last_reboot node_memory_state \<Longrightarrow>
      0 < current_term_of abstract_state node"
    "node_role node_memory_state = Master_Eligible \<Longrightarrow> election_won node_memory_state \<Longrightarrow>
      abstract_model.active_leader abstract_state node"
    "normalized (last_accepted_position node_memory_state) =
      position_of_tip_of (publications_accepted abstract_state node)"
    "last_accepted_configuration node_memory_state = {} \<Longrightarrow> publications_accepted abstract_state node = []
                                                          \<and> last_committed_configuration node_memory_state = {}"
    "last_accepted_configuration node_memory_state \<noteq> {} \<Longrightarrow>
      last_accepted_configuration node_memory_state \<noteq> stale_config \<Longrightarrow>
      last_accepted_configuration node_memory_state =
        config_of_tip_of initial_configuration (publications_accepted abstract_state node)"
    "last_committed_configuration node_memory_state \<noteq> stale_config \<Longrightarrow>
      last_committed_configuration_of abstract_state node =
        (if last_committed_configuration node_memory_state = {} then initial_configuration
         else last_committed_configuration node_memory_state)"
    "abstract_model.fresh_votes
         abstract_state
         node
         (current_term_of abstract_state node)
         (publications_accepted abstract_state node)
         (join_votes node_memory_state)"
    "election_won node_memory_state \<Longrightarrow>
      java_is_election_quorum node_memory_state (join_votes node_memory_state)"
    "election_won node_memory_state \<Longrightarrow>
      known_tip initial_configuration abstract_state node node_memory_state"
    "election_won node_memory_state \<Longrightarrow> node_role node_memory_state = Master_Eligible"
    "node_role node_memory_state \<noteq> Master_Eligible \<Longrightarrow> join_votes node_memory_state = {}"
    "node_role node_memory_state \<noteq> Master_Eligible \<Longrightarrow> publish_votes node_memory_state = {}"
    "node_role node_memory_state = Master_Eligible \<Longrightarrow> election_won node_memory_state \<Longrightarrow>
      abstract_model.effective_config
          initial_configuration
          (publications_committed abstract_state)
          (abstract_model.current_published_history abstract_state node)
          (last_committed_configuration_of abstract_state node)"
    "node_role node_memory_state = Master_Eligible \<Longrightarrow> started_join_since_last_reboot node_memory_state \<Longrightarrow>
      election_won node_memory_state = abstract_model.active_leader abstract_state node"
    "node_role node_memory_state = Master_Eligible \<Longrightarrow> election_won node_memory_state \<Longrightarrow>
      started_join_since_last_reboot node_memory_state"
  using assms unfolding node_link_defs by (auto split: if_splits)

lemma node_link_won_configurations:
  assumes "node_link initial_configuration abstract_state node node_memory_state"
    "election_won node_memory_state"
  shows "last_accepted_configuration node_memory_state \<noteq> stale_config"
    "last_committed_configuration node_memory_state \<noteq> stale_config"
proof -
  have "quorum (last_committed_configuration node_memory_state) (join_votes node_memory_state)"
    "quorum (last_accepted_configuration node_memory_state) (join_votes node_memory_state)"
    using node_linkD(9)[OF assms(1) assms(2)] unfolding java_is_election_quorum_def has_quorum_eq by simp_all
  hence "last_committed_configuration node_memory_state \<noteq> stale_config
         \<and> last_accepted_configuration node_memory_state \<noteq> stale_config"
    using quorum_not_stale by blast
  then show "last_accepted_configuration node_memory_state \<noteq> stale_config"
    "last_committed_configuration node_memory_state \<noteq> stale_config"
    by simp_all
qed

text \<open>
  The publish votes of a master-eligible node are not part of the link to the abstract state. They
  are related to the messages by \<open>linked\<close>.
\<close>

lemma node_link_publish_votes[simp]:
  "node_role node_memory_state = Master_Eligible \<Longrightarrow>
    node_link initial_configuration abstract_state node (node_memory_state\<lparr>publish_votes := votes\<rparr>)
    \<longleftrightarrow> node_link initial_configuration abstract_state node node_memory_state"
  by (simp add: node_link_defs known_tip_def java_is_election_quorum_def has_quorum_eq)

lemma normalized_term[simp]: "position_term (normalized position) = position_term position"
  by (auto simp: normalized_def position_le_iff)

text \<open>A published history has a positive term: no publication is made at term zero.\<close>

lemma publication_positive:
  assumes "single_state.empty_history_unpublished abstract_state"
    "single_state.published_terms_positive abstract_state"
    "publication_history \<in> publications_sent abstract_state"
  shows "0 < term_of_tip_of publication_history"
  using single_state.empty_history_unpublished[OF assms(1)] single_state.published_terms_positive[OF assms(2)] assms(3)
  by (cases publication_history) (auto simp: abstract_model.edge_term_positive_def)

text \<open>
  A node that has accepted a publication has the position of its tip, not the normalized position.
\<close>

lemma durable_position:
  assumes "node_link initial_configuration abstract_state node node_memory_state"
    "publications_accepted abstract_state node \<noteq> []"
    "abstract_model.abstract_reachable initial_configuration abstract_state"
  shows "last_accepted_position node_memory_state = position_of_tip_of (publications_accepted abstract_state node)"
proof -
  have sent: "publications_accepted abstract_state node \<in> publications_sent abstract_state"
    using single_state.accepted_history_published[OF single_state.accepted_history_published_invariant[OF assms(3)], of node] assms(2) by simp
  have positive: "0 < term_of_tip_of (publications_accepted abstract_state node)"
    by (rule publication_positive[OF single_state.empty_history_unpublished_invariant[OF assms(3)]
          single_state.published_terms_positive_invariant[OF assms(3)] sent])
  with node_linkD(4)[OF assms(1)] show ?thesis by (auto simp: normalized_def split: if_splits)
qed

lemma linked_position_equal:
  assumes "node_link initial_configuration abstract_state node node_memory_state"
    "election_won node_memory_state"
    "last_published_version node_memory_state = position_version (last_accepted_position node_memory_state)"
  shows "abstract_model.current_published_history abstract_state node = publications_accepted abstract_state node"
proof -
  show ?thesis using node_linkD(10)[OF assms(1,2)] assms(3) unfolding known_tip_def by auto
qed

lemma linked_boot_versions:
  assumes "node_link initial_configuration abstract_state node node_memory_state"
    "position_version (last_accepted_position node_memory_state) < version"
  shows "position_version (position_of_tip_of (publications_accepted abstract_state node)) < version"
proof -
  have "position_version (normalized (last_accepted_position node_memory_state))
        \<le> position_version (last_accepted_position node_memory_state)"
    by (simp add: normalized_def)
  then show ?thesis using node_linkD(4)[OF assms(1)] assms(2) by (metis le_less_trans)
qed

text \<open>
  The correspondence for messages. A \<open>Join_Msg\<close> was sent, a \<open>Publish_Msg\<close> carries
  a publication that was made, a \<open>Response_Msg\<close> is an acknowledgement of one, and
  a \<open>Commit_Msg\<close> is for a quorum commit. A publish request is determined by its
  position (\<open>wire_unique\<close>).
\<close>

fun wire_link :: "abstract_state \<Rightarrow> message \<Rightarrow> bool" where
  "wire_link abstract_state (Join_Msg voter voter_role candidate join_term voter_position) =
    (voter_role = Master_Eligible \<longrightarrow>
      (voter, candidate, join_term, normalized voter_position) \<in> joins_sent abstract_state)"
| "wire_link abstract_state (Publish_Msg sender destination request new_value) =
    (publication_config request \<noteq> {}
     \<and> publication_previous_config request \<noteq> {}
     \<and> (\<exists>parent. request # parent \<in> publications_sent abstract_state))"
| "wire_link abstract_state (Response_Msg voter voter_role leader position) =
    (voter_role = Master_Eligible \<longrightarrow>
      (\<exists>publication_history\<in>publications_sent abstract_state. (voter, publication_history) \<in> publish_responses_sent abstract_state
                                                              \<and> owner_of_tip_of publication_history = address_node leader
                                                              \<and> position_of_tip_of publication_history = position))"
| "wire_link abstract_state (Commit_Msg leader destination position) =
    (\<exists>publication_history\<in>publications_committed abstract_state. owner_of_tip_of publication_history = leader
                                                                 \<and> position_of_tip_of publication_history = position)"

text \<open>
  Two publish requests in the messages with the same position are the same request, with the same
  value.
\<close>

definition wire_unique :: "message set \<Rightarrow> bool" where
  "wire_unique msgs \<longleftrightarrow>
    (\<forall>destination sender destination' sender'
                      request
                      request'
                      new_value
                      new_value'.
                      Publish_Msg sender destination request new_value \<in> msgs \<longrightarrow> Publish_Msg
                                                                                    sender'
                                                                                    destination'
                                                                                    request'
                                                                                    new_value' \<in> msgs \<longrightarrow>
      publication_position request = publication_position request' \<longrightarrow> request = request'
                                                                     \<and> new_value = new_value')"

text \<open>
  The abstract model describes a node that is master-eligible by its state on disk, which its in-memory
  state is written through to (\<open>node_link\<close>). It describes any other node by the state that the node
  read when it last started, and does not follow what the node does after that: nobody counts the
  votes of a node that is not master-eligible (\<open>VoteCollection.addVote\<close>), so they do not matter while
  the node is not. The Java state does not need to remember that state. The abstract node is it.

  That state matters again when the node restarts, because a node votes from what is on its disk then.
  The restart simulation (\<open>simulate_restart_node\<close>) makes the abstract node catch up with the disk, and what
  it needs to know about the disk is \<open>disk_catch_up\<close>.

  \<open>disk_configs_ok initial_configuration abstract_state node disk\<close>: what a disk says about the
  configurations is what the abstract node says, or is the stale marker. These are the conjuncts of
  \<open>persisted_link\<close> that concern configurations, in terms of the disk.
\<close>

definition disk_configs_ok :: "config \<Rightarrow> abstract_state \<Rightarrow> node \<Rightarrow> node_disk_state \<Rightarrow> bool" where
  "disk_configs_ok initial_configuration abstract_state node disk_node \<longleftrightarrow>
    (if disk_accepted_configuration disk_node = {}
     then publications_accepted abstract_state node = []
          \<and> disk_committed_configuration disk_node = {}
     else disk_accepted_configuration disk_node = config_of_tip_of initial_configuration (publications_accepted abstract_state node)
          \<or> disk_accepted_configuration disk_node = stale_config
            \<and> disk_committed_configuration disk_node = stale_config)
    \<and> (disk_committed_configuration disk_node = stale_config
       \<or> last_committed_configuration_of abstract_state node =
           (if disk_committed_configuration disk_node = {} then initial_configuration
            else disk_committed_configuration disk_node))"

lemma persisted_link_disk:
  "persisted_link initial_configuration abstract_state node memory_node \<longleftrightarrow>
    current_term memory_node = current_term_of abstract_state node
    \<and> normalized (last_accepted_position memory_node) = position_of_tip_of (publications_accepted abstract_state node)
    \<and> disk_configs_ok initial_configuration abstract_state node (disk_of memory_node)"
  unfolding persisted_link_def disk_configs_ok_def disk_of_def by simp

lemma disk_configs_ok_stale:
  "disk_accepted_configuration disk_node = stale_config \<Longrightarrow> disk_committed_configuration disk_node = stale_config \<Longrightarrow>
    disk_configs_ok initial_configuration abstract_state node disk_node"
  unfolding disk_configs_ok_def by simp

text \<open>
  What the abstract model needs to know about the in-memory state of a node that is not master-eligible,
  because it will write that state to disk or learn the term from it, in terms of the abstract node of
  the node: the position that it has accepted is that of a publication, is not behind the position of
  the abstract node, and is no later than its current term. Its term is not behind that of the abstract node, and if it has accepted a
  position other than the abstract node's then that position is from a term that is no earlier than
  the abstract node's: the node accepts a publication only in its current term, and its term only grows.
\<close>

definition memory_link :: "abstract_state \<Rightarrow> node \<Rightarrow> node_memory_state \<Rightarrow> bool" where
  "memory_link abstract_state node memory_node \<longleftrightarrow>
    (position_term (last_accepted_position memory_node) = 0
     \<or> (\<exists>publication_history\<in>publications_sent abstract_state. position_of_tip_of publication_history = last_accepted_position memory_node))
    \<and> position_of_tip_of (publications_accepted abstract_state node) \<le> normalized (last_accepted_position memory_node)
    \<and> position_term (last_accepted_position memory_node) \<le> current_term memory_node
    \<and> current_term_of abstract_state node \<le> current_term memory_node
    \<and> (normalized (last_accepted_position memory_node) = position_of_tip_of (publications_accepted abstract_state node)
       \<or> current_term_of abstract_state node \<le> position_term (last_accepted_position memory_node))"

text \<open>
  How the disk of a node that is not master-eligible may differ from the abstract node of the node:
  \<open>disk_catch_up initial_configuration abstract_state node disk\<close>. The restart simulation makes the
  abstract node catch up with \<open>disk\<close> using abstract transitions, and the conjuncts are what that needs:
  a join raises a term, and an acceptance needs a publication that was sent, from the current term.

  Every state that a data node, or a coordinating-only node, might recover satisfies it, and a master-eligible
  node's state does too (\<open>node_link_disk_catch_up\<close>). The conjuncts:

  \<^item> The term on disk is not behind the term of the abstract node.
  \<^item> The term of the position on disk is not ahead of the term on disk.
  \<^item> The position on disk is not behind the position of the abstract node.
  \<^item> Either the position on disk is the abstract node's, or it is that of a publication that was
    sent, from a term that is no earlier than the abstract node's. A node that accepts a
    publication is in its term, and its term does not go backwards.
  \<^item> If the position on disk is not the abstract node's then both configurations on disk are the stale
    marker. This is how a data node writes, and how a coordinating-only node replaces its disk.
  \<^item> The configurations on disk are those of the abstract node, or the stale marker.

  The state on disk can be ahead of the abstract node in term, or in position: a candidate does not
  have to be ahead of the in-memory state of the node. Nothing compares it with the in-memory state.
\<close>

definition disk_catch_up :: "config \<Rightarrow> abstract_state \<Rightarrow> node \<Rightarrow> node_disk_state \<Rightarrow> bool" where
  "disk_catch_up initial_configuration abstract_state node disk_node \<longleftrightarrow>
    current_term_of abstract_state node \<le> disk_term disk_node
    \<and> position_term (disk_position disk_node) \<le> disk_term disk_node
    \<and> position_of_tip_of (publications_accepted abstract_state node) \<le> normalized (disk_position disk_node)
    \<and> (normalized (disk_position disk_node) = position_of_tip_of (publications_accepted abstract_state node)
       \<or> ((\<exists>publication_history\<in>publications_sent abstract_state.
              position_of_tip_of publication_history = disk_position disk_node)
          \<and> current_term_of abstract_state node \<le> position_term (disk_position disk_node)))
    \<and> (normalized (disk_position disk_node) \<noteq> position_of_tip_of (publications_accepted abstract_state node) \<longrightarrow>
        disk_accepted_configuration disk_node = stale_config
        \<and> disk_committed_configuration disk_node = stale_config)
    \<and> disk_configs_ok initial_configuration abstract_state node disk_node"

text \<open>
  What the recoverable states of a node that is not master-eligible may be. Those of a master-eligible node
  are the singleton of what its in-memory state writes through to the disk, and \<open>linked\<close> says so separately.

  The set is nonempty and every member is a state that the abstract node could catch up with
  (\<open>disk_catch_up\<close>), whatever role the node has. Nothing bounds a member by the in-memory state:
  after the node recovers an older state, another member can be ahead of the in-memory state of the node.

  A coordinating-only node that has not yet replaced its disk (\<open>startup_persisted\<close> is \<open>Some\<close>)
  remembers the term and the position of a member of the set, the one that it started from. The abstract node
  need not be at that term and position: the member that the node started from can be ahead of it.
\<close>

definition disk_link ::
  "config \<Rightarrow> abstract_state \<Rightarrow> node \<Rightarrow> node_memory_state \<Rightarrow> node_disk_state set \<Rightarrow> bool" where
  "disk_link initial_configuration abstract_state node memory_node disks \<longleftrightarrow>
    disks \<noteq> {}
    \<and> (\<forall>disk_node\<in>disks. disk_catch_up initial_configuration abstract_state node disk_node)
    \<and> (node_role memory_node = Coordinating_Only \<longrightarrow>
        (case startup_persisted memory_node of
           None \<Rightarrow> True
         | Some (startup_term, startup_position) \<Rightarrow>
             \<exists>disk_node\<in>disks. disk_term disk_node = startup_term \<and> disk_position disk_node = startup_position))"

lemma disk_linkD:
  assumes "disk_link initial_configuration abstract_state node memory_node disks"
  shows "disks \<noteq> {}"
    "disk_node \<in> disks \<Longrightarrow> disk_catch_up initial_configuration abstract_state node disk_node"
  using assms unfolding disk_link_def by blast+

text \<open>
  The ephemeral ID of a node is not something that the abstract model describes, so none of the links to a node's
  in-memory state depends on it.
\<close>

lemma ephemeral_id_fields[simp]:
  "current_term (memory\<lparr>ephemeral_id := i\<rparr>) = current_term memory"
  "first_write_pending (memory\<lparr>ephemeral_id := i\<rparr>) = first_write_pending memory"
  "last_accepted_position (memory\<lparr>ephemeral_id := i\<rparr>) = last_accepted_position memory"
  "startup_persisted (memory\<lparr>ephemeral_id := i\<rparr>) = startup_persisted memory"
  "node_role (memory\<lparr>ephemeral_id := i\<rparr>) = node_role memory"
  by simp_all

lemma disk_of_ephemeral_id[simp]: "disk_of (memory\<lparr>ephemeral_id := i\<rparr>) = disk_of memory"
  by (simp add: disk_of_def)

lemma persisted_link_ephemeral_id[simp]:
  "persisted_link initial_configuration abstract_state node (memory\<lparr>ephemeral_id := i\<rparr>)
   = persisted_link initial_configuration abstract_state node memory"
  by (simp add: persisted_link_def)

lemma transient_link_ephemeral_id[simp]:
  "transient_link initial_configuration abstract_state node (memory\<lparr>ephemeral_id := i\<rparr>)
   = transient_link initial_configuration abstract_state node memory"
  unfolding transient_link_def known_tip_def java_is_election_quorum_def by (simp add: Let_def)

lemma node_link_ephemeral_id[simp]:
  "node_link initial_configuration abstract_state node (memory\<lparr>ephemeral_id := i\<rparr>)
   = node_link initial_configuration abstract_state node memory"
  by (simp add: node_link_def)

lemma memory_link_ephemeral_id[simp]:
  "memory_link abstract_state node (memory\<lparr>ephemeral_id := i\<rparr>)
   = memory_link abstract_state node memory"
  by (simp add: memory_link_def)

lemma disk_link_ephemeral_id[simp]:
  "disk_link initial_configuration abstract_state node (memory\<lparr>ephemeral_id := i\<rparr>) disks
   = disk_link initial_configuration abstract_state node memory disks"
  by (simp add: disk_link_def split: option.splits prod.splits)

text \<open>
  The relation between a Java state and an abstract state. The abstract model describes every node
  that has not been decommissioned. A node that has not started is described as a node that has
  accepted nothing: its abstract node is the one of the bootstrapped state. A decommissioned node
  never does anything again, so the abstract node of a decommissioned node is whatever it was when
  the node was decommissioned: its votes and acceptances stay in the abstract state, and the link says
  nothing more about it. The conjuncts are, in order:
  \<^item> A master-eligible node is linked to the abstract node (\<open>node_link\<close>).
  \<^item> A master-eligible node's publish votes were responses, which are in the messages.
  \<^item> A master-eligible node might recover exactly what its in-memory state writes through to the disk.
  \<^item> The in-memory state of a node that is not master-eligible is linked to the abstract node (\<open>memory_link\<close>).
  \<^item> A node that is not master-eligible has not won an election, and has no votes.
  \<^item> Every message is linked to the abstract state (\<open>wire_link\<close>), and publish requests are unique
    by position (\<open>wire_unique\<close>).
  \<^item> The recoverable states of a node that is not master-eligible are related to the abstract node
    (\<open>disk_link\<close>).
\<close>

definition linked :: "config \<Rightarrow> java_state \<Rightarrow> abstract_state \<Rightarrow> bool" where
  "linked initial_configuration state abstract_state \<longleftrightarrow>
    (\<forall>node. \<not> java_decommissioned state node \<longrightarrow> node_role (java_memory state node) = Master_Eligible \<longrightarrow>
        node_link initial_configuration abstract_state node (java_memory state node))
    \<and> (\<forall>leader voter. \<not> java_decommissioned state leader \<longrightarrow> node_role (java_memory state leader) = Master_Eligible \<longrightarrow>
        voter \<in> publish_votes (java_memory state leader) \<longrightarrow>
        Response_Msg
            voter
            Master_Eligible
            (address_of state leader)
            (last_published_position (java_memory state leader))
          \<in> java_messages state)
    \<and> (\<forall>node. \<not> java_decommissioned state node \<longrightarrow> node_role (java_memory state node) = Master_Eligible \<longrightarrow>
        java_disks state node = {disk_of (java_memory state node)})
    \<and> (\<forall>node. \<not> java_decommissioned state node \<longrightarrow> node_role (java_memory state node) \<noteq> Master_Eligible \<longrightarrow>
        memory_link abstract_state node (java_memory state node))
    \<and> (\<forall>node. \<not> java_decommissioned state node \<longrightarrow> node_role (java_memory state node) \<noteq> Master_Eligible \<longrightarrow>
        \<not> election_won (java_memory state node)
        \<and> join_votes (java_memory state node) = {}
        \<and> publish_votes (java_memory state node) = {})
    \<and> (\<forall>message\<in>java_messages state. wire_link abstract_state message)
    \<and> wire_unique (java_messages state)
    \<and> (\<forall>node. \<not> java_decommissioned state node \<longrightarrow> node_role (java_memory state node) \<noteq> Master_Eligible \<longrightarrow>
        disk_link
            initial_configuration
            abstract_state
            node
            (java_memory state node)
            (java_disks state node))"

lemma linkedD:
  assumes "linked initial_configuration state abstract_state"
  shows "\<not> java_decommissioned state node \<Longrightarrow> node_role (java_memory state node) = Master_Eligible \<Longrightarrow>
      node_link initial_configuration abstract_state node (java_memory state node)"
    "\<not> java_decommissioned state node \<Longrightarrow> node_role (java_memory state node) = Master_Eligible \<Longrightarrow>
      voter \<in> publish_votes (java_memory state node) \<Longrightarrow>
      Response_Msg
          voter
          Master_Eligible
          (address_of state node)
          (last_published_position (java_memory state node))
        \<in> java_messages state"
    "message \<in> java_messages state \<Longrightarrow> wire_link abstract_state message"
    "wire_unique (java_messages state)"
    "\<not> java_decommissioned state node \<Longrightarrow> node_role (java_memory state node) = Master_Eligible \<Longrightarrow>
      java_disks state node = {disk_of (java_memory state node)}"
    "\<not> java_decommissioned state node \<Longrightarrow> node_role (java_memory state node) \<noteq> Master_Eligible \<Longrightarrow>
      memory_link abstract_state node (java_memory state node)"
    "\<not> java_decommissioned state node \<Longrightarrow> node_role (java_memory state node) \<noteq> Master_Eligible \<Longrightarrow>
      \<not> election_won (java_memory state node)"
    "\<not> java_decommissioned state node \<Longrightarrow> node_role (java_memory state node) \<noteq> Master_Eligible \<Longrightarrow>
      disk_link
          initial_configuration
          abstract_state
          node
          (java_memory state node)
          (java_disks state node)"
    "\<not> java_decommissioned state node \<Longrightarrow> node_role (java_memory state node) \<noteq> Master_Eligible \<Longrightarrow>
      join_votes (java_memory state node) = {}"
    "\<not> java_decommissioned state node \<Longrightarrow> node_role (java_memory state node) \<noteq> Master_Eligible \<Longrightarrow>
      publish_votes (java_memory state node) = {}"
  using assms unfolding linked_def by auto

text \<open>
  \<open>grows before after\<close>: the sets of messages that the abstract model records only gain elements. A
  link to \<open>before\<close> that only mentions these sets in the positive direction carries over to \<open>after\<close>.
\<close>

definition grows :: "abstract_state \<Rightarrow> abstract_state \<Rightarrow> bool" where
  "grows before after \<longleftrightarrow>
    joins_sent before \<subseteq> joins_sent after
    \<and> publications_sent before \<subseteq> publications_sent after
    \<and> publish_responses_sent before \<subseteq> publish_responses_sent after
    \<and> publications_committed before \<subseteq> publications_committed after"

text \<open>
  A call that changes the in-memory state of a node that is not master-eligible, but not its role or what
  it remembers of its startup, and writes nothing to disk, keeps \<open>disk_link\<close>.
\<close>

lemma disk_link_memory_update:
  assumes "disk_link initial_configuration abstract_state node memory_node disks"
    "node_role new_memory_node = node_role memory_node"
    "startup_persisted new_memory_node = startup_persisted memory_node"
  shows "disk_link initial_configuration abstract_state node new_memory_node disks"
  using assms unfolding disk_link_def by simp

lemma wire_frame:
  "grows abstract_state next_abstract_state \<Longrightarrow> wire_link abstract_state message \<Longrightarrow>
    wire_link next_abstract_state message"
  by (cases message) (auto simp: grows_def)

lemma fresh_frame:
  assumes "grows abstract_state next_abstract_state"
    "abstract_model.fresh_votes abstract_state node vote_term publication_history votes"
    "position_of_tip_of publication_history \<le> position_of_tip_of later_history"
    "fewer_votes \<subseteq> votes"
  shows "abstract_model.fresh_votes next_abstract_state node vote_term later_history fewer_votes"
proof (unfold abstract_model.fresh_votes_def, intro ballI)
  fix voter
  assume "voter \<in> fewer_votes"
  then have "voter \<in> votes" using assms(4) by blast
  then obtain position where "position \<le> position_of_tip_of publication_history"
    "(voter, node, vote_term, position) \<in> joins_sent abstract_state"
    using assms(2) unfolding abstract_model.fresh_votes_def by blast
  then have "position \<le> position_of_tip_of later_history" using assms(3) by order
  moreover have "(voter, node, vote_term, position) \<in> joins_sent next_abstract_state"
    using \<open>(voter, node, vote_term, position) \<in> joins_sent abstract_state\<close> assms(1) unfolding grows_def by blast
  ultimately show "\<exists>position\<le>position_of_tip_of later_history.
      (voter, node, vote_term, position) \<in> joins_sent next_abstract_state" by blast
qed

text \<open>
  \<open>node_frame before after node\<close>: the abstract node is the same in both abstract states, as far as
  the link to its in-memory state is concerned.
\<close>

definition node_frame :: "abstract_state \<Rightarrow> abstract_state \<Rightarrow> node \<Rightarrow> bool" where
  "node_frame before after node \<longleftrightarrow>
    current_term_of before node = current_term_of after node
    \<and> publications_accepted before node = publications_accepted after node
    \<and> last_committed_configuration_of before node = last_committed_configuration_of after node
    \<and> abstract_model.active_leader before node = abstract_model.active_leader after node
    \<and> abstract_model.current_published_history before node = abstract_model.current_published_history after node"

lemma known_tip_frame:
  assumes "known_tip initial_configuration abstract_state node node_memory_state"
    "grows abstract_state next_abstract_state" "node_frame abstract_state next_abstract_state node"
  shows "known_tip initial_configuration next_abstract_state node node_memory_state"
proof -
  have published_same: "abstract_model.current_published_history next_abstract_state node
      = abstract_model.current_published_history abstract_state node"
    using assms(3) unfolding node_frame_def by metis
  have accepted_same: "publications_accepted next_abstract_state node = publications_accepted abstract_state node"
    using assms(3) unfolding node_frame_def by metis
  have sent_grows: "publications_sent abstract_state \<subseteq> publications_sent next_abstract_state"
    using assms(2) unfolding grows_def by blast
  show ?thesis using assms(1) sent_grows unfolding known_tip_def published_same accepted_same by blast
qed

lemma node_link_frame:
  assumes linked_node: "node_link initial_configuration abstract_state node node_memory_state"
  assumes grown: "grows abstract_state next_abstract_state"
  assumes framed: "node_frame abstract_state next_abstract_state node"
  shows "node_link initial_configuration next_abstract_state node node_memory_state"
proof -
  from framed have eqs: "current_term_of next_abstract_state node = current_term_of abstract_state node"
    "publications_accepted next_abstract_state node = publications_accepted abstract_state node"
    "last_committed_configuration_of next_abstract_state node = last_committed_configuration_of abstract_state node"
    "abstract_model.active_leader next_abstract_state node = abstract_model.active_leader abstract_state node"
    "abstract_model.current_published_history next_abstract_state node
      = abstract_model.current_published_history abstract_state node"
    unfolding node_frame_def by metis+
  have committed: "publications_committed abstract_state \<subseteq> publications_committed next_abstract_state"
    using grown unfolding grows_def by blast
  have effective: "election_won node_memory_state \<Longrightarrow> node_role node_memory_state = Master_Eligible \<Longrightarrow>
      abstract_model.effective_config
          initial_configuration
          (publications_committed next_abstract_state)
          (abstract_model.current_published_history next_abstract_state node)
          (last_committed_configuration_of next_abstract_state node)"
    using abstract_model.effective_config_mono[OF node_linkD(14)[OF linked_node] committed] eqs by auto
  have fresh: "abstract_model.fresh_votes
                   next_abstract_state
                   node
                   (current_term_of next_abstract_state node)
                   (publications_accepted next_abstract_state node)
                   (join_votes node_memory_state)"
    using fresh_frame[OF grown node_linkD(8)[OF linked_node], of
        "publications_accepted abstract_state node" "join_votes node_memory_state"] framed
    unfolding node_frame_def by simp
  have known: "election_won node_memory_state \<Longrightarrow>
      known_tip initial_configuration next_abstract_state node node_memory_state"
    using known_tip_frame[OF node_linkD(10)[OF linked_node] grown framed] by blast
  show ?thesis using linked_node known fresh effective unfolding node_link_defs by (simp add: eqs)
qed

text \<open>
  The links of the disk and the memory of a node that is not master-eligible carry over to a later
  abstract state in which the abstract node is the same.
\<close>

lemma memory_link_frame:
  assumes "memory_link abstract_state node memory_node" "grows abstract_state next_abstract_state"
    "node_frame abstract_state next_abstract_state node"
  shows "memory_link next_abstract_state node memory_node"
proof -
  from assms(3) have eqs: "current_term_of next_abstract_state node = current_term_of abstract_state node"
    "publications_accepted next_abstract_state node = publications_accepted abstract_state node"
    unfolding node_frame_def by metis+
  show ?thesis using assms(1,2) unfolding memory_link_def grows_def eqs by blast
qed

lemma disk_configs_ok_frame:
  assumes "disk_configs_ok initial_configuration abstract_state node disk_node"
    "node_frame abstract_state next_abstract_state node"
  shows "disk_configs_ok initial_configuration next_abstract_state node disk_node"
proof -
  from assms(2) have eqs: "publications_accepted next_abstract_state node = publications_accepted abstract_state node"
    "last_committed_configuration_of next_abstract_state node = last_committed_configuration_of abstract_state node"
    unfolding node_frame_def by metis+
  show ?thesis using assms(1) unfolding disk_configs_ok_def eqs by blast
qed

lemma disk_catch_up_frame:
  assumes "disk_catch_up initial_configuration abstract_state node disk_node" "grows abstract_state next_abstract_state"
    "node_frame abstract_state next_abstract_state node"
  shows "disk_catch_up initial_configuration next_abstract_state node disk_node"
proof -
  from assms(3) have eqs: "current_term_of next_abstract_state node = current_term_of abstract_state node"
    "publications_accepted next_abstract_state node = publications_accepted abstract_state node"
    unfolding node_frame_def by metis+
  have "disk_configs_ok initial_configuration next_abstract_state node disk_node"
    using assms(1) assms(3) disk_configs_ok_frame unfolding disk_catch_up_def by blast
  then show ?thesis using assms(1,2) unfolding disk_catch_up_def grows_def eqs by blast
qed

lemma disk_link_frame:
  assumes "disk_link initial_configuration abstract_state node memory_node disks"
    "grows abstract_state next_abstract_state" "node_frame abstract_state next_abstract_state node"
  shows "disk_link initial_configuration next_abstract_state node memory_node disks"
  using assms disk_catch_up_frame[OF _ assms(2,3)] unfolding disk_link_def by blast

lemma node_link_quorum_commits:
  assumes "node_link initial_configuration abstract_state node node_memory_state"
    "publications_committed abstract_state \<subseteq> commits"
  shows "node_link
             initial_configuration
             (abstract_state\<lparr>publications_committed := commits\<rparr>)
             node
             node_memory_state"
proof (rule node_link_frame[OF assms(1)])
  show "grows abstract_state (abstract_state\<lparr>publications_committed := commits\<rparr>)"
    using assms(2) unfolding grows_def by simp
  show "node_frame abstract_state (abstract_state\<lparr>publications_committed := commits\<rparr>) node"
    unfolding node_frame_def abstract_model.active_leader_def by simp
qed

lemma transition_grows:
  "abstract_model.transition initial_configuration abstract_state next_abstract_state \<Longrightarrow>
    grows abstract_state next_abstract_state"
  by (erule abstract_model.transition.cases) (auto simp: grows_def)

lemma grows_refl[simp]: "grows abstract_state abstract_state"
  by (simp add: grows_def)

text \<open>
  A silent transition publishes and commits nothing. A node that restarts catches up with its disk by
  a chain of silent transitions (\<open>simulate_restart_node\<close>). \<open>abstract_moves\<close> is how one Java call moves
  the abstract state: not at all, by one transition, or by a chain of silent transitions.
\<close>

definition silent_transition :: "config \<Rightarrow> abstract_state \<Rightarrow> abstract_state \<Rightarrow> bool" where
  "silent_transition initial_configuration abstract_state next_abstract_state \<longleftrightarrow>
    abstract_model.transition initial_configuration abstract_state next_abstract_state
    \<and> publications_sent next_abstract_state = publications_sent abstract_state
    \<and> publications_committed next_abstract_state = publications_committed abstract_state"

definition abstract_moves :: "config \<Rightarrow> abstract_state \<Rightarrow> abstract_state \<Rightarrow> bool" where
  "abstract_moves initial_configuration abstract_state next_abstract_state \<longleftrightarrow>
    next_abstract_state = abstract_state
    \<or> abstract_model.transition initial_configuration abstract_state next_abstract_state
    \<or> (silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_abstract_state"

lemma silent_transition_grows:
  "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_abstract_state \<Longrightarrow> grows abstract_state next_abstract_state"
proof (induction rule: rtranclp.induct)
  case (rtrancl_refl a)
  show ?case by simp
next
  case (rtrancl_into_rtrancl a b c)
  then show ?case using transition_grows unfolding silent_transition_def grows_def by blast
qed

lemma silent_transitions_reachable:
  assumes "abstract_model.abstract_reachable initial_configuration abstract_state"
    "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_abstract_state"
  shows "abstract_model.abstract_reachable initial_configuration next_abstract_state"
  using assms(2,1)
  by (induction rule: rtranclp.induct) (auto intro: abstract_model.abstract_reachable.advance simp: silent_transition_def)

lemma silent_transitions_unchanged:
  "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_abstract_state \<Longrightarrow>
    publications_sent next_abstract_state = publications_sent abstract_state
    \<and> publications_committed next_abstract_state = publications_committed abstract_state"
  by (induction rule: rtranclp.induct) (auto simp: silent_transition_def)

lemma abstract_moves_reachable:
  assumes "abstract_model.abstract_reachable initial_configuration abstract_state"
    "abstract_moves initial_configuration abstract_state next_abstract_state"
  shows "abstract_model.abstract_reachable initial_configuration next_abstract_state"
  using assms unfolding abstract_moves_def
  by (auto intro: abstract_model.abstract_reachable.advance silent_transitions_reachable)

lemma abstract_moves_grows:
  "abstract_moves initial_configuration abstract_state next_abstract_state \<Longrightarrow> grows abstract_state next_abstract_state"
  unfolding abstract_moves_def by (auto intro: transition_grows silent_transition_grows)

lemma node_frame_refl[simp]: "node_frame abstract_state abstract_state node"
  by (simp add: node_frame_def)

lemma wire_unique_control:
  assumes "wire_unique messages" "\<And>destination sender publication payload_value. Publish_Msg
                                                                                     sender
                                                                                     destination
                                                                                     publication
                                                                                     payload_value \<notin> new_messages"
  shows "wire_unique (messages \<union> new_messages)"
  using assms unfolding wire_unique_def by blast

lemma fresh_vote_insert:
  assumes fresh: "abstract_model.fresh_votes
                      abstract_state
                      candidate
                      vote_term
                      publication_history
                      votes"
  assumes message: "(voter, candidate, vote_term, position) \<in> joins_sent abstract_state"
    "position \<le> position_of_tip_of publication_history"
  shows "abstract_model.fresh_votes
             abstract_state
             candidate
             vote_term
             publication_history
             (insert voter votes)"
proof (unfold abstract_model.fresh_votes_def, intro ballI)
  fix other_voter
  assume "other_voter \<in> insert voter votes"
  then show "\<exists>position\<le>position_of_tip_of publication_history.
      (other_voter, candidate, vote_term, position) \<in> joins_sent abstract_state"
    using fresh message unfolding abstract_model.fresh_votes_def by blast
qed

text \<open>No election has been won in a term that a node has not reached.\<close>

lemma certificate_future:
  assumes reaches: "abstract_model.abstract_reachable initial_configuration abstract_state"
  assumes newer: "current_term_of abstract_state node < vote_term"
  shows "elections_won abstract_state (node, vote_term) = None"
proof (rule ccontr)
  assume "elections_won abstract_state (node, vote_term) \<noteq> None"
  then have "vote_term \<le> current_term_of abstract_state node"
    using single_state.elections_term_bounded[OF single_state.current_published_history_ok_elections_term_bounded[OF
        single_state.current_published_history_ok_invariant[OF reaches]]] by blast
  with newer show False by simp
qed

lemma known_tip_insert_join:
  assumes "known_tip initial_configuration abstract_state node node_memory_state"
  shows "known_tip
             initial_configuration
             abstract_state
             node
             (node_memory_state\<lparr>join_votes := insert voter (join_votes node_memory_state)\<rparr>)"
  using assms unfolding known_tip_def by (auto simp: Let_def intro: quorum_grow)

lemma no_wire_collision:
  assumes unique: "wire_unique messages"
  assumes fresh: "\<And>destination sender publication payload_value.
    Publish_Msg sender destination publication payload_value \<in> messages \<Longrightarrow>
    publication_position publication \<noteq> publication_position new_publication"
  assumes new: "\<And>message. message \<in> new_messages \<Longrightarrow> \<exists>destination sender. message = Publish_Msg
                                                                                      sender
                                                                                      destination
                                                                                      new_publication
                                                                                      new_value"
  shows "wire_unique (messages \<union> new_messages)"
  unfolding wire_unique_def
proof (intro allI impI)
  fix destination sender other_destination other_sender publication other_publication payload_value other_payload_value
  let ?messages = "messages \<union> new_messages"
  assume first: "Publish_Msg sender destination publication payload_value \<in> ?messages"
    and second: "Publish_Msg other_sender other_destination other_publication other_payload_value \<in> ?messages"
    and position: "publication_position publication = publication_position other_publication"
  from first new have first': "Publish_Msg sender destination publication payload_value \<in> messages
                               \<or> publication = new_publication \<and> payload_value = new_value" by auto
  from second new have second': "Publish_Msg
                                     other_sender
                                     other_destination
                                     other_publication
                                     other_payload_value \<in> messages
                                 \<or> other_publication = new_publication
                                   \<and> other_payload_value = new_value" by auto
  have uniq: "\<And>destination sender destination' sender' request request' value value'.
      Publish_Msg sender destination request value \<in> messages \<Longrightarrow> Publish_Msg
                                                                    sender'
                                                                    destination'
                                                                    request'
                                                                    value' \<in> messages \<Longrightarrow>
      publication_position request = publication_position request' \<Longrightarrow> request = request'
                                                                     \<and> value = value'"
    using unique unfolding wire_unique_def by blast
  show "publication = other_publication \<and> payload_value = other_payload_value"
  proof (cases "Publish_Msg sender destination publication payload_value \<in> messages")
    case old1: True
    show ?thesis
    proof (cases "Publish_Msg other_sender other_destination other_publication other_payload_value \<in> messages")
      case old2: True
      then show ?thesis using uniq[OF old1 old2 position] by simp
    next
      case False
      with second' have "other_publication = new_publication \<and> other_payload_value = new_value" by blast
      with fresh[OF old1] position show ?thesis by simp
    qed
  next
    case False
    with first' have n1: "publication = new_publication \<and> payload_value = new_value" by blast
    show ?thesis
    proof (cases "Publish_Msg other_sender other_destination other_publication other_payload_value \<in> messages")
      case old2: True
      with fresh[OF old2] position n1 show ?thesis by simp
    next
      case False
      with second' have "other_publication = new_publication \<and> other_payload_value = new_value" by blast
      with n1 show ?thesis by simp
    qed
  qed
qed

text \<open>
  The update of one node. \<open>new_state\<close> is a state that differs from \<open>state\<close> in the memory and the
  disk of node \<open>node\<close>, and in having more messages. The abstract state \<open>next_abstract_state\<close> follows
  \<open>abstract_state\<close>.
\<close>

lemma link_update:
  assumes old: "linked initial_configuration state abstract_state"
  assumes grown: "grows abstract_state next_abstract_state"
  assumes same: "\<And>other_node. other_node \<noteq> node \<Longrightarrow>
    java_memory new_state other_node = java_memory state other_node
    \<and> java_disks new_state other_node = java_disks state other_node"
  assumes linked_node: "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
    node_link initial_configuration next_abstract_state node (java_memory new_state node)"
  assumes frame: "\<And>other_node. other_node \<noteq> node \<Longrightarrow> node_frame
                                                       abstract_state
                                                       next_abstract_state
                                                       other_node"
  assumes disk: "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
    java_disks new_state node = {disk_of (java_memory new_state node)}"
  assumes replies: "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
    \<forall>voter\<in>publish_votes (java_memory new_state node).
      Response_Msg
          voter
          Master_Eligible
          (address_of new_state node)
          (last_published_position (java_memory new_state node))
        \<in> java_messages new_state"
  assumes mem_link: "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
    memory_link next_abstract_state node (java_memory new_state node)"
  assumes no_won: "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
    \<not> election_won (java_memory new_state node)
    \<and> join_votes (java_memory new_state node) = {}
    \<and> publish_votes (java_memory new_state node) = {}"
  assumes disk_link: "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
    disk_link
        initial_configuration
        next_abstract_state
        node
        (java_memory new_state node)
        (java_disks new_state node)"
  assumes messages: "java_messages state \<subseteq> java_messages new_state"
  assumes news: "\<And>message. message \<in> java_messages new_state \<Longrightarrow> message \<notin> java_messages state \<Longrightarrow>
    wire_link next_abstract_state message"
  assumes unique: "wire_unique (java_messages new_state)"
  assumes lifecycle: "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_node new_state other_node = java_node state other_node"
  assumes alive: "\<not> java_decommissioned new_state node"
  shows "linked initial_configuration new_state next_abstract_state"
proof -
  have alive_other: "\<not> java_decommissioned new_state other_node \<Longrightarrow> \<not> java_decommissioned state other_node"
    if "other_node \<noteq> node" for other_node
    using lifecycle[OF that] by (simp add: java_decommissioned_def)
  have "\<not> java_decommissioned new_state other_node \<longrightarrow> node_role (java_memory new_state other_node) = Master_Eligible \<longrightarrow>
      node_link
          initial_configuration
          next_abstract_state
          other_node
          (java_memory new_state other_node)"
    for other_node
  proof (cases "other_node = node")
    case True
    then show ?thesis using linked_node by simp
  next
    case False
    then show ?thesis
      using node_link_frame[OF linkedD(1)[OF old, of other_node] grown] frame[of other_node] same[of other_node]
        alive_other[of other_node] by auto
  qed
  moreover have "\<not> java_decommissioned new_state leader \<longrightarrow> node_role (java_memory new_state leader) = Master_Eligible \<longrightarrow>
      voter \<in> publish_votes (java_memory new_state leader) \<longrightarrow>
      Response_Msg
          voter
          Master_Eligible
          (address_of new_state leader)
          (last_published_position (java_memory new_state leader))
        \<in> java_messages new_state" for voter leader
  proof (cases "leader = node")
    case True
    then show ?thesis using replies by simp
  next
    case False
    then show ?thesis
      using linkedD(2)[OF old, of leader voter] messages same[of leader] alive_other[of leader] by auto
  qed
  moreover have "\<not> java_decommissioned new_state other_node \<longrightarrow>
      node_role (java_memory new_state other_node) = Master_Eligible \<longrightarrow>
      java_disks new_state other_node = {disk_of (java_memory new_state other_node)}" for other_node
  proof (cases "other_node = node")
    case True
    then show ?thesis using disk by simp
  next
    case False
    then show ?thesis using linkedD(5)[OF old, of other_node] same[of other_node] alive_other[of other_node] by auto
  qed
  moreover have "\<not> java_decommissioned new_state other_node \<longrightarrow>
      node_role (java_memory new_state other_node) \<noteq> Master_Eligible \<longrightarrow>
      memory_link next_abstract_state other_node (java_memory new_state other_node)"
    for other_node
  proof (cases "other_node = node")
    case True
    then show ?thesis using mem_link by simp
  next
    case False
    then show ?thesis
      using linkedD(6)[OF old, of other_node] memory_link_frame[OF _ grown frame[of other_node]]
        same[of other_node] alive_other[of other_node] by auto
  qed
  moreover have "\<not> java_decommissioned new_state other_node \<longrightarrow>
      node_role (java_memory new_state other_node) \<noteq> Master_Eligible \<longrightarrow>
      \<not> election_won (java_memory new_state other_node)
      \<and> join_votes (java_memory new_state other_node) = {}
      \<and> publish_votes (java_memory new_state other_node) = {}" for other_node
  proof (cases "other_node = node")
    case True
    then show ?thesis using no_won by simp
  next
    case False
    then show ?thesis
      using linkedD(7)[OF old, of other_node] linkedD(9)[OF old, of other_node] linkedD(10)[OF old, of other_node]
        same[of other_node] alive_other[of other_node] by auto
  qed
  moreover have "\<not> java_decommissioned new_state other_node \<longrightarrow>
      node_role (java_memory new_state other_node) \<noteq> Master_Eligible \<longrightarrow>
      disk_link
          initial_configuration
          next_abstract_state
          other_node
          (java_memory new_state other_node)
          (java_disks new_state other_node)"
    for other_node
  proof (cases "other_node = node")
    case True
    then show ?thesis using disk_link by simp
  next
    case False
    then show ?thesis
      using linkedD(8)[OF old, of other_node] disk_link_frame[OF _ grown frame[of other_node]]
        same[of other_node] alive_other[of other_node] by auto
  qed
  moreover have "wire_link next_abstract_state message" if "message \<in> java_messages new_state" for message
    using that news[of message] wire_frame[OF grown linkedD(3)[OF old, of message]] by blast
  ultimately show ?thesis using unique unfolding linked_def by blast
qed

lemma linked_initial:
  "linked initial_configuration java_initial (abstract_model.bootstrapped initial_configuration)"
  unfolding linked_def wire_unique_def
  by (simp add: java_initial_def java_memory_def java_disks_def java_decommissioned_def unstarted_memory_def unstarted_disk_def
      disk_link_def memory_link_def disk_catch_up_def disk_configs_ok_def abstract_model.bootstrapped_def normalized_def stale_config_def)

text \<open>
  \<open>java_put\<close> unfolded for a condition that fails, and one that holds.
\<close>

lemma java_put_rejected: "\<not> (java_started state node \<and> condition) \<Longrightarrow> java_put
                                                                        state
                                                                        node
                                                                        condition
                                                                        new_node_memory_state
                                                                        new_messages
                                                                    =
                                         state"
  unfolding java_put_def by (rule if_not_P)

lemma java_put_accepted:
  "java_started state node \<Longrightarrow> condition \<Longrightarrow> java_put
                                             state
                                             node
                                             condition
                                             new_node_memory_state
                                             new_messages
                                         =
    (java_set
         state
         node
         (if node_role new_node_memory_state = Master_Eligible then {disk_of new_node_memory_state} else java_disks state node)
         new_node_memory_state)
      \<lparr>java_messages := java_messages state \<union> new_messages\<rparr>"
  by (simp add: java_put_def)

section \<open>Candidates that the abstract node can catch up with\<close>

text \<open>
  Supporting lemmas for the states that a node that is not master-eligible might recover.
  Only the lemmas that are needed to establish \<open>disk_catch_up\<close> of a state that is newly a candidate, and
  the bounds of the memory that is rebuilt from a candidate, appear here. The constructions of the
  abstract state that catch up with a candidate are in \<open>catch_up_correct\<close>, which is used when the node
  restarts into a master-eligible role.
\<close>

lemma position_le_zero: "position \<le> position_zero \<Longrightarrow> position = position_zero"
  by (cases position) (auto simp: position_le_iff)

lemma normalized_zero_least:
  assumes "normalized position \<le> position_zero"
  shows "normalized position = position_zero"
  using assms by (cases position) (auto simp: normalized_def position_le_iff)

text \<open>
  Lemma 1. The state of a linked master-eligible node, which is what it might recover, is a state that the abstract
  node has caught up with already.
\<close>

lemma node_link_disk_catch_up:
  assumes reach: "abstract_model.abstract_reachable initial_configuration abstract_state"
    and linked_node: "node_link initial_configuration abstract_state node memory_node"
  shows "disk_catch_up initial_configuration abstract_state node (disk_of memory_node)"
proof -
  have persisted: "persisted_link initial_configuration abstract_state node memory_node"
    using linked_node unfolding node_link_def by blast
  have term_eq: "current_term memory_node = current_term_of abstract_state node"
    and tip: "normalized (last_accepted_position memory_node) = position_of_tip_of (publications_accepted abstract_state node)"
    and configs: "disk_configs_ok initial_configuration abstract_state node (disk_of memory_node)"
    using persisted unfolding persisted_link_disk by simp_all
  have "position_term (last_accepted_position memory_node) \<le> current_term memory_node"
  proof (cases "publications_accepted abstract_state node = []")
    case True
    then show ?thesis using tip by (auto simp: normalized_def split: if_splits)
  next
    case False
    have "position_term (last_accepted_position memory_node) = term_of_tip_of (publications_accepted abstract_state node)"
      using arg_cong[where f = position_term, OF tip] by simp
    then show ?thesis
      using single_state.accepted_term_current[OF single_state.accepted_term_current_invariant[OF reach], of node] term_eq by simp
  qed
  then show ?thesis using term_eq tip configs unfolding disk_catch_up_def disk_of_def by simp
qed

text \<open>
  Lemma 1, continued. A state that the abstract node could catch up with bounds the in-memory state of a
  node that is rebuilt from it, whatever the role of the node, in the way that \<open>memory_link\<close> says:
  a position that equals that of the abstract node is that of a publication that was sent, because
  the abstract history is reachable.
\<close>

lemma disk_catch_up_memory_link:
  assumes reach: "abstract_model.abstract_reachable initial_configuration abstract_state"
    and catch_up: "disk_catch_up initial_configuration abstract_state node disk_node"
    and term_eq: "current_term memory_node = disk_term disk_node"
    and position_eq: "last_accepted_position memory_node = disk_position disk_node"
  shows "memory_link abstract_state node memory_node"
proof -
  have term_le: "current_term_of abstract_state node \<le> disk_term disk_node"
    and position_term_le: "position_term (disk_position disk_node) \<le> disk_term disk_node"
    and position_le: "position_of_tip_of (publications_accepted abstract_state node) \<le> normalized (disk_position disk_node)"
    and position_cases: "normalized (disk_position disk_node) = position_of_tip_of (publications_accepted abstract_state node)
                         \<or> ((\<exists>publication_history\<in>publications_sent abstract_state.
                                position_of_tip_of publication_history = disk_position disk_node)
                            \<and> current_term_of abstract_state node \<le> position_term (disk_position disk_node))"
    using catch_up unfolding disk_catch_up_def by blast+
  have provenance: "position_term (disk_position disk_node) = 0
      \<or> (\<exists>publication_history\<in>publications_sent abstract_state.
            position_of_tip_of publication_history = disk_position disk_node)"
  proof (cases "position_term (disk_position disk_node) = 0")
    case True
    then show ?thesis by simp
  next
    case nonzero: False
    show ?thesis
    proof (cases "normalized (disk_position disk_node) = position_of_tip_of (publications_accepted abstract_state node)")
      case True
      have same: "disk_position disk_node = position_of_tip_of (publications_accepted abstract_state node)"
        using True nonzero by (simp add: normalized_def)
      have accepted: "publications_accepted abstract_state node \<noteq> []"
        using same nonzero by (cases "publications_accepted abstract_state node") auto
      have "publications_accepted abstract_state node \<in> publications_sent abstract_state"
        using single_state.accepted_history_published[OF single_state.accepted_history_published_invariant[OF reach], of node] accepted
        by simp
      then show ?thesis using same by auto
    next
      case False
      then show ?thesis using position_cases by blast
    qed
  qed
  show ?thesis
    unfolding memory_link_def term_eq position_eq using provenance position_le position_term_le term_le position_cases
    by blast
qed

text \<open>
  Lemma 2. Changing the value, and replacing both configurations by the stale marker, while keeping the
  term and the position, preserves the catch-up condition, even if the position is ahead of the abstract
  node's. This is what the replacement of the disk of a coordinating-only node does to the state that it
  started from, and what a data node does to what it writes.
\<close>

lemma disk_catch_up_stale:
  assumes catch_up: "disk_catch_up initial_configuration abstract_state node disk_node"
    and "disk_term new_disk = disk_term disk_node" "disk_position new_disk = disk_position disk_node"
    and "disk_accepted_configuration new_disk = stale_config" "disk_committed_configuration new_disk = stale_config"
  shows "disk_catch_up initial_configuration abstract_state node new_disk"
  using assms(2-) catch_up disk_configs_ok_stale[of new_disk initial_configuration abstract_state node]
  unfolding disk_catch_up_def by simp

lemma disk_catch_up_replaced:
  assumes "disk_catch_up initial_configuration abstract_state node disk_node"
  shows "disk_catch_up initial_configuration abstract_state node (replaced_disk (disk_term disk_node) (disk_position disk_node))"
  by (rule disk_catch_up_stale[OF assms]) simp_all

text \<open>
  Lemma 3. A commit that a data node that is not master-eligible accepts makes a state that the abstract node could
  catch up with, from the bounds on its in-memory state, the commit guard (the term of the commit is the node's
  current term, and its position is the accepted one), and the stale configurations. It is
  the same candidate whether it replaces the set of recoverable states or is added to it, and the
  other candidates of the set are not involved. The commit is for a publication that was sent, because the
  accepted position is, so no further provenance of the commit is needed.
\<close>

lemma data_commit_disk_catch_up:
  assumes reach: "abstract_model.abstract_reachable initial_configuration abstract_state"
    and mem_link: "memory_link abstract_state node memory_node"
    and term_ok: "position_term position = current_term memory_node"
    and position_ok: "position = last_accepted_position memory_node"
  shows "disk_catch_up initial_configuration abstract_state node (data_commit_disk memory_node)"
proof -
  have provenance: "position_term (last_accepted_position memory_node) = 0
      \<or> (\<exists>publication_history\<in>publications_sent abstract_state.
            position_of_tip_of publication_history = last_accepted_position memory_node)"
    and tip_le: "position_of_tip_of (publications_accepted abstract_state node)
                 \<le> normalized (last_accepted_position memory_node)"
    and term_le: "current_term_of abstract_state node \<le> current_term memory_node"
    and cases: "normalized (last_accepted_position memory_node) = position_of_tip_of (publications_accepted abstract_state node)
                \<or> current_term_of abstract_state node \<le> position_term (last_accepted_position memory_node)"
    using mem_link unfolding memory_link_def by blast+
  have "current_term memory_node = position_term (last_accepted_position memory_node)"
    using term_ok position_ok by simp
  with term_le have term_le': "current_term_of abstract_state node \<le> position_term (last_accepted_position memory_node)"
    by simp
  have either: "normalized (last_accepted_position memory_node) = position_of_tip_of (publications_accepted abstract_state node)
      \<or> ((\<exists>publication_history\<in>publications_sent abstract_state.
             position_of_tip_of publication_history = last_accepted_position memory_node)
         \<and> current_term_of abstract_state node \<le> position_term (last_accepted_position memory_node))"
  proof (cases "position_term (last_accepted_position memory_node) = 0")
    case True
    then have z: "normalized (last_accepted_position memory_node) = position_zero" by (simp add: normalized_def)
    from tip_le have "position_of_tip_of (publications_accepted abstract_state node) \<le> position_zero" by (simp only: z)
    then have "position_of_tip_of (publications_accepted abstract_state node) = position_zero" by (rule position_le_zero)
    then show ?thesis using z by simp
  next
    case False
    then show ?thesis using provenance term_le' cases by metis
  qed
  show ?thesis
    unfolding disk_catch_up_def
    using either tip_le term_le' disk_configs_ok_stale
    by (auto simp: data_commit_disk_def)
qed

text \<open>
  Lemma 4. The frame lemmas \<open>memory_link_frame\<close>, \<open>disk_catch_up_frame\<close> and \<open>disk_link_frame\<close> lift across
  any step of the abstract model that grows the sets of messages and leaves the node alone. A candidate
  that is added to the recoverable states is a candidate in the abstract state that the commit is simulated in,
  because the node is not changed by it.
\<close>

lemma disk_link_insert:
  assumes "disk_link initial_configuration abstract_state node memory_node disks"
    "disk_catch_up initial_configuration abstract_state node new_disk"
    "node_role new_memory_node = node_role memory_node"
    "node_role memory_node \<noteq> Coordinating_Only \<or> startup_persisted new_memory_node = startup_persisted memory_node"
  shows "disk_link initial_configuration abstract_state node new_memory_node (insert new_disk disks)"
  using assms unfolding disk_link_def by (auto split: option.splits prod.splits)

lemma disk_link_replace:
  assumes "disk_catch_up initial_configuration abstract_state node new_disk"
    "node_role new_memory_node \<noteq> Coordinating_Only \<or> startup_persisted new_memory_node = None"
  shows "disk_link initial_configuration abstract_state node new_memory_node {new_disk}"
  using assms unfolding disk_link_def by (auto split: option.splits)

section \<open>Simulation of each call\<close>

text \<open>
  Each simulation lemma, in the theories that import this one, shows that, from linked states, a call
  that respects the caller contract gives a Java state that is linked to the same abstract state or
  to one that follows it by one transition. A call that the class rejects changes nothing, and
  stutters.
\<close>

locale simulation =
  fixes initial_configuration :: config and state :: "java_state" and abstract_state :: abstract_state
  assumes boot: "initial_configuration \<noteq> {}"
  assumes reach: "abstract_model.abstract_reachable initial_configuration abstract_state"
  assumes link: "linked initial_configuration state abstract_state"

context simulation
begin

text \<open>
  A proof aid, which has no equivalent in Java: the update of one master-eligible node, which \<open>java_put\<close>
  writes through to the disk. It specialises \<open>link_update\<close> to a new in-memory state
  \<open>new_node_state\<close> for \<open>node\<close>, which has started and whose disk is \<open>disk_of new_node_state\<close>, and to a new set of messages
  \<open>new_messages\<close>. \<open>next_abstract_state\<close> is the abstract state that the update is simulated by.
\<close>

lemma master_node_update:
  assumes grown: "grows abstract_state next_abstract_state"
  assumes master: "node_role new_node_state = Master_Eligible"
    "node_role (java_memory state node) = Master_Eligible"
  assumes node_linked: "node_link initial_configuration next_abstract_state node new_node_state"
  assumes frame: "\<And>other_node. other_node \<noteq> node \<Longrightarrow> node_frame
                                                       abstract_state
                                                       next_abstract_state
                                                       other_node"
  assumes replies: "\<forall>publish_voter\<in>publish_votes new_node_state.
    Response_Msg
        publish_voter
        Master_Eligible
        (address_of state node)
        (last_published_position new_node_state)
      \<in> new_messages"
  assumes messages: "java_messages state \<subseteq> new_messages"
  assumes news: "\<And>message. message \<in> new_messages \<Longrightarrow> message \<notin> java_messages state \<Longrightarrow>
    wire_link next_abstract_state message"
  assumes unique: "wire_unique new_messages"
  assumes same_ephemeral_id: "ephemeral_id new_node_state = ephemeral_id (java_memory state node)"
  shows "linked
             initial_configuration
             ((java_set state node {disk_of new_node_state} new_node_state)\<lparr>java_messages := new_messages\<rparr>)
             next_abstract_state"
proof (rule link_update[OF link grown _ _ frame])
  show "\<And>other_node. other_node \<noteq> node \<Longrightarrow>
      java_memory ((java_set state node {disk_of new_node_state} new_node_state)\<lparr>java_messages := new_messages\<rparr>) other_node
        = java_memory state other_node
      \<and> java_disks ((java_set state node {disk_of new_node_state} new_node_state)\<lparr>java_messages := new_messages\<rparr>) other_node
        = java_disks state other_node"
    by simp
  show "node_role (java_memory ((java_set state node {disk_of new_node_state} new_node_state)\<lparr>java_messages := new_messages\<rparr>) node)
          = Master_Eligible \<Longrightarrow>
        node_link
            initial_configuration
            next_abstract_state
            node
            (java_memory ((java_set state node {disk_of new_node_state} new_node_state)\<lparr>java_messages := new_messages\<rparr>) node)"
    using node_linked master(1) by simp
qed (use master replies messages news unique same_ephemeral_id in \<open>simp_all\<close>)

text \<open>
  A publication history that was published in the current term of an active leader was published
  by that leader, and is an ancestor of the history that the leader is currently extending.
\<close>

lemma current_publication_ancestor:
  assumes active: "abstract_model.active_leader abstract_state node"
  assumes published: "history \<in> publications_sent abstract_state"
  assumes same_term: "term_of_tip_of history = current_term_of abstract_state node"
  shows "owner_of_tip_of history = node"
    "ancestor_of history (abstract_model.current_published_history abstract_state node)"
proof -
  obtain owner_election leader_election where votes:
    "elections_won abstract_state (owner_of_tip_of history, current_term_of abstract_state node) = Some owner_election"
    "elections_won abstract_state (node, current_term_of abstract_state node) = Some leader_election"
    using single_state.published_after_election[OF single_state.published_after_election_invariant[OF reach] published] active same_term
    unfolding abstract_model.active_leader_def by auto
  show "owner_of_tip_of history = node"
    by (rule single_state.one_election_candidate_per_term[OF reach votes])
  with single_state.published_ancestor_of_last_published[OF single_state.finite_publications_invariant[OF reach] single_state.published_chain_invariant[OF reach] single_state.published_after_election_invariant[OF reach] published] same_term
  show "ancestor_of history (abstract_model.current_published_history abstract_state node)" by simp
qed

text \<open>
  A leader that is still extending the history that it accepted before it won its election, which
  ends in an earlier term, has published nothing in its current term.
\<close>

lemma older_tip_impossible:
  assumes active: "abstract_model.active_leader abstract_state node"
  assumes published: "history \<in> publications_sent abstract_state"
  assumes same_term: "term_of_tip_of history = current_term_of abstract_state node"
  assumes older: "term_of_tip_of (abstract_model.current_published_history abstract_state node)
                  < current_term_of abstract_state node"
  assumes base: "abstract_model.current_published_history abstract_state node
                 = publications_accepted abstract_state node"
  shows False
proof -
  have member: "abstract_model.current_published_history abstract_state node
                \<in> insert [] (publications_sent abstract_state)"
    using base single_state.accepted_history_published[OF single_state.accepted_history_published_invariant[OF reach], of node] by simp
  have "position_of_tip_of history
        \<le> position_of_tip_of (abstract_model.current_published_history abstract_state node)"
    using single_state.ancestor_of_sent[OF single_state.publications_parent_closed_invariant[OF reach]
        single_state.published_positions_advance_invariant[OF reach] member
        current_publication_ancestor(2)[OF active published same_term]] by auto
  from position_term_mono[OF this] older same_term
  show False by simp
qed

end

end
