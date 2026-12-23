theory Invariants
  imports State
begin

context abstract_model
begin

section \<open>Invariants\<close>

text \<open>
  The invariants are named clauses. Each clause holds in every reachable state, and a lemma can assume just the clauses that it
  uses. The clauses are in three groups, each in its own subsection below:

  \<^item> the clauses about messages and node state, which relate the messages that nodes have sent to the state of the node that
    sent them,
  \<^item> the clauses about published histories, which describe the set of published histories, and
  \<^item> the clauses about elections and the histories that follow them, which relate elections to the publications that follow them.

  The clauses are about a single state, so they are defined in the locale \<open>single_state\<close>, which fixes
  \<open>current_state\<close>. Outside it, \<open>single_state.clause initial_configuration abstract_state\<close> is the clause for a given state.

  A clause is a definition, a lemma of the same name that states what it says, and a lemma \<open>clause_invariant\<close> that it
  holds in every reachable state, by the induction principle of \<open>State\<close>.
\<close>

subsection \<open>Configurations that take effect\<close>

text \<open>
  \<open>effective_config commits publication_history configuration\<close>: \<open>configuration\<close> is a possible value for the last committed configuration of a node
  whose accepted history is \<open>publication_history\<close>, where \<open>commits\<close> is the set of committed histories.

  When the tip of \<open>publication_history\<close> was published it recorded the configuration that was committed at the time, its
  previous configuration (\<open>previous_config_of_tip_of publication_history\<close>). That stays the last committed configuration
  until \<open>publication_history\<close> itself is committed, at which point the configuration that \<open>publication_history\<close> proposed
  (\<open>config_of_tip_of publication_history\<close>) takes effect. So there are two cases: \<open>configuration\<close> is the previous configuration, or \<open>publication_history\<close>
  is committed and \<open>configuration\<close> is its own. For the empty history both are the initial configuration.

  It is used wherever a configuration is paired with a history: for a node's accepted history and its last
  committed configuration (\<open>committed_configuration_effective\<close>), for an election's accepted history and committed configuration
  (\<open>election_committed_configuration_effective\<close>), and for the parent of a publication and the previous configuration recorded in it
  (\<open>edge_hands_over_configuration\<close>). Committing more histories only adds to the second case, so it preserves the relation
  (\<open>effective_config_insert\<close>).
\<close>

definition effective_config :: "publication_history set \<Rightarrow> publication_history \<Rightarrow> config \<Rightarrow> bool" where
  "effective_config commits publication_history configuration \<longleftrightarrow>
    configuration = previous_config_of_tip_of publication_history
    \<or> publication_history \<in> commits
      \<and> configuration = config_of_tip_of publication_history"

lemma effective_config_insert:
  "effective_config commits publication_history configuration \<Longrightarrow>
    effective_config (insert commit commits) publication_history configuration"
  by (simp only: effective_config_def insert_iff) blast

lemma effective_config_mono:
  "effective_config commits publication_history configuration \<Longrightarrow> commits \<subseteq> commits' \<Longrightarrow>
    effective_config commits' publication_history configuration"
  unfolding effective_config_def by blast

end

subsection \<open>Messages and node state\<close>

context single_state
begin

text \<open>
  The clauses about messages and node state, which relate the messages that nodes have sent to the state of the node that
  sent them. The first four are about a node's own state: it has accepted a published history (or none), no
  later than its current term, whose last committed configuration is a possible one for that history, and
  any publish response that it sent is at a position that it has accepted. The next three are about joins: a
  join is not from a term later than its voter's, carries a position at least as recent as every earlier-term
  publication that its voter has responded to, and a voter joins at most one candidate in each term. Last, a
  node that has won an election in some term has a positive current term.
\<close>

definition accepted_history_published :: bool where
  "accepted_history_published \<longleftrightarrow>
    (\<forall>node. publications_accepted current_state node \<in> insert [] (publications_sent current_state))"

lemma accepted_history_published_invariant:
  assumes "abstract_reachable current_state"
  shows "accepted_history_published"
  using assms
  by (induction rule: abstract_reachable_induct_steps) (auto simp: single_state.accepted_history_published_def)

definition accepted_term_current :: bool where
  "accepted_term_current \<longleftrightarrow>
    (\<forall>node. term_of_tip_of (publications_accepted current_state node) \<le> current_term_of current_state node)"

lemma accepted_term_current_invariant:
  assumes "abstract_reachable current_state"
  shows "accepted_term_current"
  using assms
  by (induction rule: abstract_reachable_induct_steps) (auto intro: order_trans less_imp_le simp: single_state.accepted_term_current_def)

definition committed_configuration_effective :: bool where
  "committed_configuration_effective \<longleftrightarrow>
    (\<forall>node. effective_config
                (publications_committed current_state)
                (publications_accepted current_state node)
                (last_committed_configuration_of current_state node))"

lemma committed_configuration_effective_invariant:
  assumes "abstract_reachable current_state"
  shows "committed_configuration_effective"
  using assms
  by (induction rule: abstract_reachable_induct_steps) (auto simp: single_state.committed_configuration_effective_def effective_config_def)

definition response_position_accepted :: bool where
  "response_position_accepted \<longleftrightarrow>
    (\<forall>node publication_history. (node, publication_history) \<in> publish_responses_sent current_state \<longrightarrow>
        position_of_tip_of publication_history \<le> position_of_tip_of (publications_accepted current_state node))"

lemma response_position_accepted_invariant:
  assumes "abstract_reachable current_state"
  shows "response_position_accepted"
  using assms
proof (induction rule: abstract_reachable_induct_steps)
  case accept
  thus ?case unfolding single_state.response_position_accepted_def by (fastforce intro: order_trans less_imp_le)
qed (auto simp: single_state.response_position_accepted_def)

definition join_term_current :: bool where
  "join_term_current \<longleftrightarrow>
    (\<forall>voter candidate term position. (voter, candidate, term, position) \<in> joins_sent current_state \<longrightarrow>
        term \<le> current_term_of current_state voter)"

lemma join_term_current_invariant:
  assumes "abstract_reachable current_state"
  shows "join_term_current"
  using assms
proof (induction rule: abstract_reachable_induct_steps)
  case start_join
  thus ?case unfolding single_state.join_term_current_def by (fastforce intro: order_trans less_imp_le)
qed (auto simp: single_state.join_term_current_def)

definition join_position_covers_responses :: bool where
  "join_position_covers_responses \<longleftrightarrow>
    (\<forall>voter candidate term position publication_history.
        (voter, candidate, term, position) \<in> joins_sent current_state
        \<and> (voter, publication_history) \<in> publish_responses_sent current_state
        \<and> term_of_tip_of publication_history < term \<longrightarrow>
        position_of_tip_of publication_history \<le> position)"

lemma join_position_covers_responses_invariant:
  assumes "abstract_reachable current_state"
  shows "join_position_covers_responses"
  using assms
proof (induction rule: abstract_reachable_induct_steps)
  case start_join
  thus ?case unfolding single_state.join_position_covers_responses_def
    by (fastforce simp: single_state.response_position_accepted_def dest: single_state.response_position_accepted_invariant)
next
  case accept
  thus ?case unfolding single_state.join_position_covers_responses_def
    by (fastforce simp: single_state.join_term_current_def dest: single_state.join_term_current_invariant)
qed (auto simp: single_state.join_position_covers_responses_def)

definition join_one_candidate_per_term :: bool where
  "join_one_candidate_per_term \<longleftrightarrow>
    (\<forall>voter candidate candidate' term position position'.
        (voter, candidate, term, position) \<in> joins_sent current_state
        \<and> (voter, candidate', term, position') \<in> joins_sent current_state \<longrightarrow> candidate = candidate')"

lemma join_one_candidate_per_term_invariant:
  assumes "abstract_reachable current_state"
  shows "join_one_candidate_per_term"
  using assms
proof (induction rule: abstract_reachable_induct_steps)
  case (start_join old_state new_state node candidate vote_term)
  have joins: "joins_sent new_state = insert
      (node, candidate, vote_term, position_of_tip_of (publications_accepted old_state node)) (joins_sent old_state)"
    using start_join by simp
  have no_prior: "\<And>other_candidate join_position. (node, other_candidate, vote_term, join_position) \<notin> joins_sent old_state"
    using start_join single_state.join_term_current_invariant unfolding single_state.join_term_current_def by fastforce
  from start_join.IH show ?case unfolding single_state.join_one_candidate_per_term_def
    by (auto simp: joins no_prior) fastforce
qed (auto simp: single_state.join_one_candidate_per_term_def)

definition election_term_positive :: bool where
  "election_term_positive \<longleftrightarrow>
    (\<forall>node term. elections_won current_state (node, term) \<noteq> None \<longrightarrow> 0 < current_term_of current_state node)"

lemma election_term_positive_invariant:
  assumes "abstract_reachable current_state"
  shows "election_term_positive"
  using assms
  by (induction rule: abstract_reachable_induct_steps) (auto simp: single_state.election_term_positive_def)

lemma accepted_history_published:
  assumes "accepted_history_published"
  shows "publications_accepted current_state node \<in> insert [] (publications_sent current_state)"
  using assms unfolding accepted_history_published_def by blast

lemma accepted_term_current:
  assumes "accepted_term_current"
  shows "term_of_tip_of (publications_accepted current_state node) \<le> current_term_of current_state node"
  using assms unfolding accepted_term_current_def by blast

lemma committed_configuration_effective:
  assumes "committed_configuration_effective"
  shows "effective_config
             (publications_committed current_state)
             (publications_accepted current_state node)
             (last_committed_configuration_of current_state node)"
  using assms unfolding committed_configuration_effective_def by blast

lemma response_position_accepted:
  assumes "response_position_accepted"
  shows "(node,publication_history) \<in> publish_responses_sent current_state \<Longrightarrow> position_of_tip_of publication_history \<le> position_of_tip_of (publications_accepted current_state node)"
  using assms unfolding response_position_accepted_def by blast

lemma join_term_current:
  assumes "join_term_current"
  shows "(node,candidate,vote_term,join_position) \<in> joins_sent current_state \<Longrightarrow> vote_term \<le> current_term_of current_state node"
  using assms unfolding join_term_current_def by blast

lemma join_position_covers_responses:
  assumes "join_position_covers_responses"
  shows "(node,candidate,vote_term,join_position) \<in> joins_sent current_state \<Longrightarrow> (node,publication_history) \<in> publish_responses_sent current_state \<Longrightarrow>
      term_of_tip_of publication_history < vote_term \<Longrightarrow> position_of_tip_of publication_history \<le> join_position"
  using assms unfolding join_position_covers_responses_def by blast

lemma join_one_candidate_per_term:
  assumes "join_one_candidate_per_term"
  shows "(node,candidate,vote_term,join_position) \<in> joins_sent current_state \<Longrightarrow> (node,other_candidate,vote_term,other_join_position) \<in> joins_sent current_state \<Longrightarrow> candidate = other_candidate"
  using assms unfolding join_one_candidate_per_term_def by blast

lemma election_term_positive:
  assumes "election_term_positive" "elections_won current_state (node,vote_term) \<noteq> None"
  shows "0 < current_term_of current_state node"
  using assms unfolding election_term_positive_def by blast


end

subsection \<open>Published histories\<close>

context abstract_model
begin

text \<open>
  A publication that extends a parent history satisfies three properties, which are each used separately:
  \<^item> \<open>edge_advances_position\<close>: it is at a later term than its parent or the same one, and a later version.
  \<^item> \<open>edge_term_positive\<close>: its term is positive.
  \<^item> \<open>edge_hands_over_configuration\<close>: the committed configuration that it records is a possible one for its
    parent (see \<open>effective_config\<close>), and it changes the configuration only if that one has taken effect.
    This is the only property that depends on which histories have been committed.
\<close>

definition edge_advances_position :: "publication_history \<Rightarrow> publication \<Rightarrow> bool" where
  "edge_advances_position parent request \<longleftrightarrow>
    term_of_tip_of parent \<le> position_term (publication_position request)
    \<and> position_version (position_of_tip_of parent) < position_version (publication_position request)"

definition edge_term_positive :: "publication \<Rightarrow> bool" where
  "edge_term_positive request \<longleftrightarrow> 0 < position_term (publication_position request)"

definition edge_hands_over_configuration :: "publication_history set \<Rightarrow> publication_history \<Rightarrow> publication \<Rightarrow> bool" where
  "edge_hands_over_configuration commits parent request \<longleftrightarrow>
    effective_config commits parent (publication_previous_config request)
    \<and> (publication_config request \<noteq> config_of_tip_of parent \<longrightarrow> publication_previous_config request = config_of_tip_of parent)"

lemma edge_hands_over_configuration_insert:
  "edge_hands_over_configuration commits parent request \<Longrightarrow> edge_hands_over_configuration
                                                              (insert commit commits)
                                                              parent
                                                              request"
  unfolding edge_hands_over_configuration_def by (blast intro: effective_config_insert)

definition parent_closed :: "publication_history set \<Rightarrow> bool" where
  "parent_closed histories \<longleftrightarrow>
    (\<forall>parent request. request # parent \<in> histories \<longrightarrow> parent \<in> insert [] histories)"

end

context single_state
begin

definition finite_publications :: bool where
  "finite_publications \<longleftrightarrow> finite (publications_sent current_state)"

lemma finite_publications_invariant:
  assumes "abstract_reachable current_state"
  shows "finite_publications"
  using assms
  by (induction rule: abstract_reachable_induct_steps) (auto simp: single_state.finite_publications_def)

text \<open>
  The clauses about published histories, which describe the set of published histories: it is finite, does not contain
  the empty history, is closed under taking the parent (the history without its newest publication), and every publication
  extends its parent with a later position, a positive term and a valid handover of the configuration. Every committed history was published and is
  acknowledged by a joint quorum.
\<close>

definition empty_history_unpublished :: bool where
  "empty_history_unpublished \<longleftrightarrow> [] \<notin> publications_sent current_state"

lemma empty_history_unpublished_invariant:
  assumes "abstract_reachable current_state"
  shows "empty_history_unpublished"
  using assms
  by (induction rule: abstract_reachable_induct_steps) (auto simp: single_state.empty_history_unpublished_def)

definition published_positions_advance :: bool where
  "published_positions_advance \<longleftrightarrow>
    (\<forall>parent request. request # parent \<in> publications_sent current_state \<longrightarrow>
        edge_advances_position parent request)"

lemma published_positions_advance_invariant:
  assumes "abstract_reachable current_state"
  shows "published_positions_advance"
  using assms
proof (induction rule: abstract_reachable_induct_steps)
  case publish
  thus ?case unfolding single_state.published_positions_advance_def edge_advances_position_def by (auto dest: single_state.accepted_term_current_invariant simp: single_state.accepted_term_current_def intro: order_trans less_imp_le)
qed (auto simp: single_state.published_positions_advance_def edge_advances_position_def)

definition published_terms_positive :: bool where
  "published_terms_positive \<longleftrightarrow>
    (\<forall>parent request. request # parent \<in> publications_sent current_state \<longrightarrow>
        edge_term_positive request)"

lemma published_terms_positive_invariant:
  assumes "abstract_reachable current_state"
  shows "published_terms_positive"
  using assms
proof (induction rule: abstract_reachable_induct_steps)
  case publish
  thus ?case unfolding single_state.published_terms_positive_def edge_term_positive_def
    by (fastforce simp: single_state.election_term_positive_def active_leader_def dest: single_state.election_term_positive_invariant)
qed (auto simp: single_state.published_terms_positive_def edge_term_positive_def)

definition published_configurations_handed_over :: bool where
  "published_configurations_handed_over \<longleftrightarrow>
    (\<forall>parent request. request # parent \<in> publications_sent current_state \<longrightarrow>
        edge_hands_over_configuration (publications_committed current_state) parent request)"

lemma published_configurations_handed_over_invariant:
  assumes "abstract_reachable current_state"
  shows "published_configurations_handed_over"
  using assms
proof (induction rule: abstract_reachable_induct_steps)
  case (publish old_state new_state leader version new_config voters new_publication_history)
  have edge: "edge_hands_over_configuration
                  (publications_committed new_state)
                  (publications_accepted old_state leader)
                  (hd new_publication_history)"
    unfolding edge_hands_over_configuration_def using publish
    by (fastforce simp: single_state.committed_configuration_effective_def dest: single_state.committed_configuration_effective_invariant)
  show ?case unfolding single_state.published_configurations_handed_over_def
    using publish publish.IH edge by (auto simp: single_state.published_configurations_handed_over_def)
next
  case commit
  thus ?case unfolding single_state.published_configurations_handed_over_def
    by (fastforce intro: edge_hands_over_configuration_insert)
qed (auto simp: single_state.published_configurations_handed_over_def edge_hands_over_configuration_def)

definition committed_published :: bool where
  "committed_published \<longleftrightarrow>
    (\<forall>publication_history\<in>publications_committed current_state.
        publication_history \<in> publications_sent current_state)"

lemma committed_published_invariant:
  assumes "abstract_reachable current_state"
  shows "committed_published"
  using assms
  by (induction rule: abstract_reachable_induct_steps) (auto simp: single_state.committed_published_def)

definition committed_acknowledged :: bool where
  "committed_acknowledged \<longleftrightarrow>
    (\<forall>publication_history\<in>publications_committed current_state.
        acknowledged_by_joint_quorum current_state publication_history)"

lemma committed_acknowledged_invariant:
  assumes "abstract_reachable current_state"
  shows "committed_acknowledged"
  using assms
proof (induction rule: abstract_reachable_induct_steps)
  case accept
  thus ?case unfolding single_state.committed_acknowledged_def acknowledged_by_joint_quorum_def by (fastforce intro: order_trans less_imp_le)
qed (auto simp: single_state.committed_acknowledged_def acknowledged_by_joint_quorum_def)

definition publications_parent_closed :: bool where
  "publications_parent_closed \<longleftrightarrow> parent_closed (publications_sent current_state)"

lemma publications_parent_closed_invariant:
  assumes "abstract_reachable current_state"
  shows "publications_parent_closed"
  using assms
proof (induction rule: abstract_reachable_induct_steps)
  case publish
  thus ?case unfolding single_state.publications_parent_closed_def parent_closed_def by (fastforce dest: single_state.accepted_history_published_invariant simp: single_state.accepted_history_published_def)
qed (auto simp: single_state.publications_parent_closed_def parent_closed_def)

lemma finite_publications:
  assumes "finite_publications"
  shows "finite (publications_sent current_state)"
  using assms unfolding finite_publications_def by blast

lemma empty_history_unpublished:
  assumes "empty_history_unpublished"
  shows "[] \<notin> publications_sent current_state"
  using assms unfolding empty_history_unpublished_def by blast

lemma publications_parent_closed:
  assumes "publications_parent_closed"
  shows "parent_closed (publications_sent current_state)"
  using assms unfolding publications_parent_closed_def by blast

lemma published_positions_advance:
  assumes "published_positions_advance"
  shows "publication # publication_history \<in> publications_sent current_state \<Longrightarrow> edge_advances_position publication_history publication"
  using assms unfolding published_positions_advance_def by blast

lemma published_terms_positive:
  assumes "published_terms_positive"
  shows "publication # publication_history \<in> publications_sent current_state \<Longrightarrow> edge_term_positive publication"
  using assms unfolding published_terms_positive_def by blast

lemma published_configurations_handed_over:
  assumes "published_configurations_handed_over"
  shows "publication # publication_history \<in> publications_sent current_state \<Longrightarrow>
    edge_hands_over_configuration
        (publications_committed current_state)
        publication_history
        publication"
  using assms unfolding published_configurations_handed_over_def by blast

lemma committed_published:
  assumes "committed_published"
  shows "publication_history \<in> publications_committed current_state \<Longrightarrow> publication_history \<in> publications_sent current_state"
  using assms unfolding committed_published_def by blast

lemma committed_acknowledged:
  assumes "committed_acknowledged"
  shows "publication_history \<in> publications_committed current_state \<Longrightarrow> acknowledged_by_joint_quorum current_state publication_history"
  using assms unfolding committed_acknowledged_def by blast


end

subsection \<open>Elections and the histories that follow them\<close>

context abstract_model
begin

text \<open>
  \<open>voted abstract_state candidate term voters\<close>: every node in \<open>voters\<close> has sent \<open>candidate\<close> a join for \<open>term\<close>, so each
  has promised not to accept publications from earlier terms.
\<close>

definition voted :: "abstract_state \<Rightarrow> node \<Rightarrow> nat \<Rightarrow> node set \<Rightarrow> bool" where
  "voted abstract_state candidate term voters \<longleftrightarrow>
    (\<forall>voter\<in>voters. \<exists>position. (voter, candidate, term, position) \<in> joins_sent abstract_state)"

lemma fresh_votes_voted:
  assumes  "fresh_votes abstract_state candidate term publication_history voters"
  shows "voted abstract_state candidate term voters"
  using assms unfolding voted_def fresh_votes_def by blast

text \<open>
  A state with more joins has at least the votes of a state with fewer.
\<close>

lemma voted_mono:
  assumes "joins_sent abstract_state \<subseteq> joins_sent other_state"
  assumes "voted abstract_state candidate term voters"
  shows "voted other_state candidate term voters"
  using assms unfolding voted_def by blast

end

context single_state
begin

text \<open>
  Two voters sets that are quorums of the same configuration intersect, so if each set joined a candidate in one term,
  and a voter joins only one candidate in each term, the two candidates are the same.
\<close>

lemma same_config_vote:
  assumes one_candidate: "join_one_candidate_per_term"
  assumes quorum_fact: "quorum new_configuration voters" "quorum new_configuration other_voters"
  assumes votes: "voted current_state candidate vote_term voters" "voted
                                                                       current_state
                                                                       other_candidate
                                                                       vote_term
                                                                       other_voters"
  shows "candidate = other_candidate"
proof -
  obtain node where "node \<in> voters" "node \<in> other_voters" using quorum_intersects[OF quorum_fact] by blast
  with votes obtain join_position other_join_position where "(node,candidate,vote_term,join_position) \<in> joins_sent current_state"
    "(node,other_candidate,vote_term,other_join_position) \<in> joins_sent current_state"
    unfolding voted_def by blast
  then show ?thesis by (rule join_one_candidate_per_term[OF one_candidate])
qed

end

context single_state
begin

text \<open>
  The clauses about elections and the histories that follow them, which relate elections to the publications that follow them. The first six
  describe each election that a candidate won: the history that it had accepted (\<open>election_last_accepted_history\<close>)
  has been published, is from an earlier term, and takes effect with the committed configuration that the election
  recorded, and the voters of the election form a quorum of both configurations, with joins that are fresh with
  respect to that history. The last four describe every published history: it extends the history of its
  owner's election, it has a quorum of voters who joined its owner in its term, and two histories by one owner in
  one term are comparable under \<open>ancestor_of\<close>.
\<close>

definition election_history_published :: bool where
  "election_history_published \<longleftrightarrow>
    (\<forall>candidate term election. elections_won current_state (candidate, term) = Some election \<longrightarrow>
      election_last_accepted_history election \<in> insert [] (publications_sent current_state))"

lemma election_history_published_invariant:
  assumes "abstract_reachable current_state"
  shows "election_history_published"
  using assms
proof (induction rule: abstract_reachable_induct_steps)
  case win_election
  thus ?case unfolding single_state.election_history_published_def
    by (fastforce simp: single_state.accepted_history_published_def split: if_splits dest: single_state.accepted_history_published_invariant)
qed (auto simp: single_state.election_history_published_def)

definition election_history_older :: bool where
  "election_history_older \<longleftrightarrow>
    (\<forall>candidate term election. elections_won current_state (candidate, term) = Some election \<longrightarrow>
      term_of_tip_of (election_last_accepted_history election) < term)"

definition election_committed_configuration_effective :: bool where
  "election_committed_configuration_effective \<longleftrightarrow>
    (\<forall>candidate term election. elections_won current_state (candidate, term) = Some election \<longrightarrow>
      effective_config
          (publications_committed current_state)
          (election_last_accepted_history election)
          (election_committed_configuration election))"

lemma election_committed_configuration_effective_invariant:
  assumes "abstract_reachable current_state"
  shows "election_committed_configuration_effective"
  using assms
proof (induction rule: abstract_reachable_induct_steps)
  case win_election
  thus ?case unfolding single_state.election_committed_configuration_effective_def
    by (fastforce simp: single_state.committed_configuration_effective_def split: if_splits dest: single_state.committed_configuration_effective_invariant)
next
  case commit
  thus ?case unfolding single_state.election_committed_configuration_effective_def
    by (fastforce intro: effective_config_insert)
qed (auto simp: single_state.election_committed_configuration_effective_def)

definition election_votes_committed_quorum :: bool where
  "election_votes_committed_quorum \<longleftrightarrow>
    (\<forall>candidate term election. elections_won current_state (candidate, term) = Some election \<longrightarrow>
      quorum (election_committed_configuration election) (election_votes election))"

lemma election_votes_committed_quorum_invariant:
  assumes "abstract_reachable current_state"
  shows "election_votes_committed_quorum"
  using assms
  by (induction rule: abstract_reachable_induct_steps) (auto simp: single_state.election_votes_committed_quorum_def)

definition election_votes_accepted_quorum :: bool where
  "election_votes_accepted_quorum \<longleftrightarrow>
    (\<forall>candidate term election. elections_won current_state (candidate, term) = Some election \<longrightarrow>
      quorum (config_of_tip_of (election_last_accepted_history election)) (election_votes election))"

lemma election_votes_accepted_quorum_invariant:
  assumes "abstract_reachable current_state"
  shows "election_votes_accepted_quorum"
  using assms
  by (induction rule: abstract_reachable_induct_steps) (auto simp: single_state.election_votes_accepted_quorum_def)

definition election_votes_fresh :: bool where
  "election_votes_fresh \<longleftrightarrow>
    (\<forall>candidate term election. elections_won current_state (candidate, term) = Some election \<longrightarrow>
      fresh_votes
          current_state
          candidate
          term
          (election_last_accepted_history election)
          (election_votes election))"

lemma election_votes_fresh_invariant:
  assumes "abstract_reachable current_state"
  shows "election_votes_fresh"
  using assms
proof (induction rule: abstract_reachable_induct_steps)
  case start_join
  thus ?case unfolding single_state.election_votes_fresh_def fresh_votes_def voted_def by (fastforce intro: order_trans less_imp_le)
qed (auto simp: single_state.election_votes_fresh_def fresh_votes_def voted_def)

definition published_after_election :: bool where
  "published_after_election \<longleftrightarrow>
    (\<forall>publication_history\<in>publications_sent current_state.
      \<exists>election. elections_won current_state (owner_of_tip_of publication_history, term_of_tip_of publication_history) = Some election
                 \<and> ancestor_of (election_last_accepted_history election) publication_history)"

definition published_voted_quorum :: bool where
  "published_voted_quorum \<longleftrightarrow>
    (\<forall>publication_history\<in>publications_sent current_state.
      \<exists>voters. quorum (config_of_tip_of publication_history) voters
               \<and> voted
                     current_state
                     (owner_of_tip_of publication_history)
                     (term_of_tip_of publication_history)
                     voters)"

lemma published_voted_quorum_insert:
  assumes ok: "single_state.published_voted_quorum initial_configuration old_state"
  assumes sent: "publications_sent new_state = insert new_history (publications_sent old_state)"
  assumes joins: "joins_sent old_state \<subseteq> joins_sent new_state"
  assumes quorum: "quorum (config_of_tip_of new_history) voters"
  assumes voted: "voted new_state (owner_of_tip_of new_history) (term_of_tip_of new_history) voters"
  shows "single_state.published_voted_quorum initial_configuration new_state"
  unfolding single_state.published_voted_quorum_def
proof (intro ballI)
  fix publication_history
  assume published: "publication_history \<in> publications_sent new_state"
  show "\<exists>voters. quorum (config_of_tip_of publication_history) voters
                 \<and> voted
                       new_state
                       (owner_of_tip_of publication_history)
                       (term_of_tip_of publication_history)
                       voters"
  proof (cases "publication_history = new_history")
    case True
    with quorum voted show ?thesis by blast
  next
    case False
    with sent published have "publication_history \<in> publications_sent old_state" by simp
    then show ?thesis
      using ok[unfolded single_state.published_voted_quorum_def] by (fastforce intro: voted_mono[OF joins])
  qed
qed

lemma published_voted_quorum_invariant:
  assumes "abstract_reachable current_state"
  shows "published_voted_quorum"
  using assms
proof (induction rule: abstract_reachable_induct_steps)
  case start_join
  thus ?case unfolding single_state.published_voted_quorum_def by (fastforce intro: voted_mono)
next
  case (publish old_state new_state leader version new_config voters new_publication_history)
  hence "owner_of_tip_of new_publication_history = leader"
    "term_of_tip_of new_publication_history = current_term_of old_state leader"
    "config_of_tip_of new_publication_history = new_config"
    "publications_sent new_state = insert new_publication_history (publications_sent old_state)"
    "joins_sent old_state \<subseteq> joins_sent new_state"
    by simp_all
  with publish published_voted_quorum_insert[where voters = voters] voted_mono fresh_votes_voted
  show ?case by metis
qed (auto simp: single_state.published_voted_quorum_def voted_def)

definition published_chain :: bool where
  "published_chain \<longleftrightarrow>
    (\<forall>first_history\<in>publications_sent current_state. \<forall>second_history\<in>publications_sent current_state.
      owner_of_tip_of first_history = owner_of_tip_of second_history
      \<and> term_of_tip_of first_history = term_of_tip_of second_history \<longrightarrow>
      ancestor_of first_history second_history \<or> ancestor_of second_history first_history)"

end

context abstract_model
begin

text \<open>
  Publications by one leader in one term form a chain, so there is a greatest one.
  This is what makes the computed \<open>last_published_history_of\<close> well defined.
\<close>

lemma chain_greatest:
  assumes "finite histories" "histories \<noteq> {}"
  assumes "\<forall>first_history\<in>histories. \<forall>second_history\<in>histories.
    ancestor_of first_history second_history \<or> ancestor_of second_history first_history"
  shows "\<exists>greatest\<in>histories. \<forall>publication_history\<in>histories. ancestor_of publication_history greatest"
  using assms
proof (induction rule: finite_ne_induct)
  case (singleton history)
  then show ?case by simp
next
  case (insert history histories)
  then obtain greatest where is_greatest: "greatest \<in> histories" "\<forall>publication_history\<in>histories. ancestor_of publication_history greatest" by auto
  from insert.prems is_greatest(1) have "ancestor_of history greatest \<or> ancestor_of greatest history" by simp
  then show ?case
  proof
    assume "ancestor_of history greatest"
    then show ?thesis using is_greatest by (intro bexI[of _ greatest]) auto
  next
    assume "ancestor_of greatest history"
    then show ?thesis using is_greatest by (intro bexI[of _ history]) (auto elim: suffix_order.order_trans)
  qed
qed

end

context single_state
begin

lemma published_by_self:
  assumes "publication_history \<in> publications_sent current_state"
  shows "publication_history \<in> published_by
                                   current_state
                                   (owner_of_tip_of publication_history)
                                   (term_of_tip_of publication_history)"
  using assms unfolding published_by_def by simp

lemma last_published_history_publication:
  assumes finite: "finite_publications"
  assumes chain: "published_chain"
  assumes elected: "published_after_election"
  assumes pub: "publication_history \<in> published_by current_state leader vote_term"
  shows "last_published_history_of current_state (leader, vote_term) \<in> published_by
                                                                           current_state
                                                                           leader
                                                                           vote_term"
    "ancestor_of publication_history (last_published_history_of current_state (leader, vote_term))"
proof -
  let ?set = "published_by current_state leader vote_term"
  have fin: "finite ?set" using finite unfolding finite_publications_def published_by_def by auto
  have chain: "\<forall>first_history\<in>?set. \<forall>second_history\<in>?set. ancestor_of first_history second_history
                                                          \<or> ancestor_of second_history first_history"
    using chain unfolding published_chain_def published_by_def by (auto simp del: split_paired_All)
  obtain greatest where is_greatest: "greatest \<in> ?set" "\<forall>history\<in>?set. ancestor_of history greatest"
    using chain_greatest[OF fin _ chain] pub by auto
  have unique: "\<exists>!greatest. greatest \<in> ?set \<and> (\<forall>history\<in>?set. ancestor_of history greatest)"
  proof (rule ex1I[of _ greatest])
    show "greatest \<in> ?set \<and> (\<forall>history\<in>?set. ancestor_of history greatest)" using is_greatest by simp
    fix other assume "other \<in> ?set \<and> (\<forall>history\<in>?set. ancestor_of history other)"
    then show "other = greatest" using is_greatest by (blast intro: suffix_order.antisym)
  qed
  obtain election where "elections_won current_state (leader, vote_term) = Some election"
    using elected pub unfolding published_after_election_def published_by_def by fastforce
  then have "last_published_history_of current_state (leader, vote_term) =
      (THE greatest. greatest \<in> ?set \<and> (\<forall>history\<in>?set. ancestor_of history greatest))"
    using pub by (auto simp: last_published_history_of.simps)
  from theI'[OF unique] this
  show "last_published_history_of current_state (leader, vote_term) \<in> ?set"
    "ancestor_of publication_history (last_published_history_of current_state (leader, vote_term))"
    using pub by auto
qed

lemma last_published_history_election:
  assumes finite: "finite_publications"
  assumes chain: "published_chain"
  assumes elected: "published_after_election"
  assumes won: "elections_won current_state (leader, vote_term) = Some election"
  shows "ancestor_of (election_last_accepted_history election) (last_published_history_of current_state (leader, vote_term))"
proof (cases "published_by current_state leader vote_term = {}")
  case True
  then show ?thesis using won by (simp add: last_published_history_of.simps)
next
  case False
  then obtain publication_history where pub: "publication_history \<in> published_by
                                                                        current_state
                                                                        leader
                                                                        vote_term" by blast
  then obtain other where "elections_won current_state (leader, vote_term) = Some other"
    "ancestor_of (election_last_accepted_history other) publication_history"
    using elected unfolding published_after_election_def published_by_def by fastforce
  with won have "ancestor_of (election_last_accepted_history election) publication_history" by simp
  with last_published_history_publication(2)[OF finite chain elected pub]
  show ?thesis by (blast intro: suffix_order.order_trans)
qed

lemma last_published_history_eq:
  assumes finite: "finite_publications"
  assumes chain: "published_chain"
  assumes elected: "published_after_election"
  assumes pub: "greatest \<in> published_by current_state leader vote_term"
  assumes max: "\<forall>publication_history\<in>published_by current_state leader vote_term. ancestor_of publication_history greatest"
  shows "last_published_history_of current_state (leader, vote_term) = greatest"
  using last_published_history_publication[OF finite chain elected pub] max pub
  by (blast intro: suffix_order.antisym)

lemma last_published_history_publish_new:
  assumes finite: "finite_publications"
  assumes chain: "published_chain"
  assumes elected: "published_after_election"
  assumes next_finite: "single_state.finite_publications (current_state\<lparr>publications_sent := insert publication_history (publications_sent current_state)\<rparr>)"
  assumes next_chain: "single_state.published_chain (current_state\<lparr>publications_sent := insert publication_history (publications_sent current_state)\<rparr>)"
  assumes next_elected: "single_state.published_after_election (current_state\<lparr>publications_sent := insert publication_history (publications_sent current_state)\<rparr>)"
  assumes meta: "owner_of_tip_of publication_history = candidate" "term_of_tip_of publication_history = vote_term"
  assumes new: "publication_history = publication # parent"
  assumes tip: "last_published_history_of current_state (candidate, vote_term) = parent"
  shows "last_published_history_of (current_state\<lparr>publications_sent := insert publication_history (publications_sent current_state)\<rparr>) (candidate, vote_term)
       = publication_history"
proof -
  let ?next = "current_state\<lparr>publications_sent := insert publication_history (publications_sent current_state)\<rparr>"
  have new_in: "publication_history \<in> published_by ?next candidate vote_term" using meta unfolding published_by_def by simp
  have greatest: "\<forall>other\<in>published_by ?next candidate vote_term. ancestor_of other publication_history"
  proof (intro ballI)
    fix other assume other_published: "other \<in> published_by ?next candidate vote_term"
    show "ancestor_of other publication_history"
    proof (cases "other = publication_history")
      case True
      then show ?thesis by simp
    next
      case False
      then have "other \<in> published_by current_state candidate vote_term" using other_published unfolding published_by_def by auto
      from last_published_history_publication(2)[OF finite chain elected this] tip
      obtain zs where "parent = zs @ other" unfolding suffix_def by auto
      with new show ?thesis unfolding suffix_def by auto
    qed
  qed
  interpret after: single_state initial_configuration ?next .
  show ?thesis by (rule after.last_published_history_eq[OF next_finite next_chain next_elected new_in greatest])
qed

end

context abstract_model
begin

lemma last_published_history_win_other:
  assumes "key \<noteq> (candidate, vote_term)"
  shows "last_published_history_of (abstract_state\<lparr>elections_won := (elections_won abstract_state)((candidate, vote_term) := new_election)\<rparr>) key
       = last_published_history_of abstract_state key"
proof (rule last_published_history_cong_key)
  show "elections_won (abstract_state\<lparr>elections_won := (elections_won abstract_state)((candidate, vote_term) := new_election)\<rparr>) key = elections_won abstract_state key"
    using assms by auto
  show "published_by
            (abstract_state\<lparr>elections_won := (elections_won abstract_state)((candidate, vote_term) := new_election)\<rparr>)
            (fst key)
            (snd key)
        =
         published_by abstract_state (fst key) (snd key)"
    unfolding published_by_def by simp
qed

lemma last_published_history_win_new:
  assumes "published_by abstract_state candidate vote_term = {}"
  shows "last_published_history_of (abstract_state\<lparr>elections_won := (elections_won abstract_state)((candidate, vote_term) := Some election)\<rparr>) (candidate, vote_term)
       = election_last_accepted_history election"
  using assms by (simp add: published_by_def last_published_history_of.simps)

lemma last_published_history_publish_other:
  assumes "owner_of_tip_of publication_history = candidate" "term_of_tip_of publication_history = vote_term"
  assumes "key \<noteq> (candidate, vote_term)"
  shows "last_published_history_of (abstract_state\<lparr>publications_sent := insert publication_history (publications_sent abstract_state)\<rparr>) key
       = last_published_history_of abstract_state key"
proof (rule last_published_history_cong_key)
  show "elections_won (abstract_state\<lparr>publications_sent := insert publication_history (publications_sent abstract_state)\<rparr>) key = elections_won abstract_state key"
    by simp
  show "published_by
            (abstract_state\<lparr>publications_sent := insert publication_history (publications_sent abstract_state)\<rparr>)
            (fst key)
            (snd key)
        =
         published_by abstract_state (fst key) (snd key)"
    using assms unfolding published_by_def by (cases key) auto
qed

end

context single_state
begin

lemma election_history_published:
  assumes ok: "election_history_published"
  shows "elections_won current_state (candidate,vote_term) = Some election \<Longrightarrow> election_last_accepted_history election \<in> insert [] (publications_sent current_state)"
  using ok unfolding election_history_published_def by blast

lemma election_history_older:
  assumes ok: "election_history_older"
  shows "elections_won current_state (candidate,vote_term) = Some election \<Longrightarrow> term_of_tip_of (election_last_accepted_history election) < vote_term"
  using ok unfolding election_history_older_def by blast

lemma election_committed_configuration_effective:
  assumes ok: "election_committed_configuration_effective"
  shows "elections_won current_state (candidate,vote_term) = Some election \<Longrightarrow>
      effective_config
          (publications_committed current_state)
          (election_last_accepted_history election)
          (election_committed_configuration election)"
  using ok unfolding election_committed_configuration_effective_def by blast

lemma election_votes_committed_quorum:
  assumes ok: "election_votes_committed_quorum"
  shows "elections_won current_state (candidate,vote_term) = Some election \<Longrightarrow> quorum (election_committed_configuration election) (election_votes election)"
  using ok unfolding election_votes_committed_quorum_def by blast

lemma election_votes_accepted_quorum:
  assumes ok: "election_votes_accepted_quorum"
  shows "elections_won current_state (candidate,vote_term) = Some election \<Longrightarrow> quorum (config_of_tip_of (election_last_accepted_history election)) (election_votes election)"
  using ok unfolding election_votes_accepted_quorum_def by blast

lemma election_votes_fresh:
  assumes ok: "election_votes_fresh"
  shows "elections_won current_state (candidate,vote_term) = Some election \<Longrightarrow> fresh_votes
                                                                                 current_state
                                                                                 candidate
                                                                                 vote_term
                                                                                 (election_last_accepted_history election)
                                                                                 (election_votes election)"
  using ok unfolding election_votes_fresh_def by blast

lemma election_ancestor_of_last_published:
  assumes finite: "finite_publications"
  assumes chain: "published_chain"
  assumes elected: "published_after_election"
  shows "elections_won current_state (candidate,vote_term) = Some election \<Longrightarrow> ancestor_of (election_last_accepted_history election) (last_published_history_of current_state (candidate,vote_term))"
  by (rule last_published_history_election[OF finite chain elected])

lemma published_after_election:
  assumes ok: "published_after_election"
  shows "publication_history \<in> publications_sent current_state \<Longrightarrow> \<exists>election. elections_won current_state (owner_of_tip_of publication_history,term_of_tip_of publication_history) = Some election
                                                                            \<and> ancestor_of (election_last_accepted_history election) publication_history"
  using ok unfolding published_after_election_def by blast

lemma published_ancestor_of_last_published:
  assumes finite: "finite_publications"
  assumes chain: "published_chain"
  assumes elected: "published_after_election"
  shows "publication_history \<in> publications_sent current_state \<Longrightarrow> ancestor_of publication_history (last_published_history_of current_state (owner_of_tip_of publication_history,term_of_tip_of publication_history))"
  by (rule last_published_history_publication(2)[OF finite chain elected published_by_self])

lemma published_voted_quorum:
  assumes ok: "published_voted_quorum"
  shows "publication_history \<in> publications_sent current_state \<Longrightarrow> \<exists>voters. quorum (config_of_tip_of publication_history) voters
                                                                          \<and> voted
                                                                                current_state
                                                                                (owner_of_tip_of publication_history)
                                                                                (term_of_tip_of publication_history)
                                                                                voters"
  using ok unfolding published_voted_quorum_def by blast

lemma
  assumes "abstract_reachable current_state"
  shows published_after_election_invariant: "published_after_election"
    and published_chain_invariant: "published_chain"
proof -
  have "published_after_election \<and> published_chain"
    using assms
  proof (induction rule: abstract_reachable_induct_steps)
    case win_election
    thus ?case unfolding single_state.published_after_election_def single_state.published_chain_def
      by (fastforce split: if_splits)
  next
    case (publish old_state new_state leader version new_config voters new_publication_history)
    have finite: "single_state.finite_publications old_state"
      using publish by (blast dest: single_state.finite_publications_invariant)
    have elected: "single_state.published_after_election old_state" and chain: "single_state.published_chain old_state"
      using publish.IH by blast+
    have tip: "last_published_history_of old_state (leader, current_term_of old_state leader) = publications_accepted old_state leader"
      using publish by blast
    have owner: "owner_of_tip_of new_publication_history = leader"
      and new_term: "term_of_tip_of new_publication_history = current_term_of old_state leader"
      and sent: "publications_sent new_state = insert new_publication_history (publications_sent old_state)"
      and elections: "elections_won new_state = elections_won old_state"
      and extends: "\<And>history. ancestor_of history (publications_accepted old_state leader) \<Longrightarrow>
        ancestor_of history new_publication_history"
      using publish by (simp_all add: suffix_Cons)
    obtain election where election: "elections_won old_state (leader, current_term_of old_state leader) = Some election"
      using publish unfolding active_leader_def by auto
    have base: "ancestor_of (election_last_accepted_history election) new_publication_history"
      using single_state.election_ancestor_of_last_published[OF finite chain elected election] tip extends by simp
    have newest: "\<And>other. other \<in> publications_sent old_state \<Longrightarrow> owner_of_tip_of other = leader \<Longrightarrow>
        term_of_tip_of other = current_term_of old_state leader \<Longrightarrow> ancestor_of other new_publication_history"
    proof -
      fix other
      assume "other \<in> publications_sent old_state" "owner_of_tip_of other = leader"
        "term_of_tip_of other = current_term_of old_state leader"
      then have "other \<in> published_by old_state leader (current_term_of old_state leader)"
        unfolding published_by_def by simp
      then have "ancestor_of other (last_published_history_of old_state (leader, current_term_of old_state leader))"
        by (rule single_state.last_published_history_publication(2)[OF finite chain elected])
      then show "ancestor_of other new_publication_history" using tip extends by metis
    qed
    show ?case unfolding single_state.published_after_election_def single_state.published_chain_def
      using elected chain election base newest
      by (auto simp: owner new_term sent elections single_state.published_after_election_def single_state.published_chain_def)
  qed (auto simp: single_state.published_after_election_def single_state.published_chain_def)
  then show "published_after_election" "published_chain" by blast+
qed

lemma accepted_term_before_current_term:
  assumes accepted_published: "accepted_history_published"
  assumes accepted_current: "accepted_term_current"
  assumes one_candidate: "join_one_candidate_per_term"
  assumes voted_quorum: "published_voted_quorum"
  assumes elected: "published_after_election"
  assumes started: "0 < current_term_of current_state candidate"
  assumes none: "elections_won current_state (candidate, current_term_of current_state candidate) = None"
  assumes accepted_quorum: "quorum (config_of_tip_of (publications_accepted current_state candidate)) voters"
  assumes fresh: "fresh_votes
                      current_state
                      candidate
                      (current_term_of current_state candidate)
                      (publications_accepted current_state candidate)
                      voters"
  shows "term_of_tip_of (publications_accepted current_state candidate) < current_term_of current_state candidate"
proof (rule ccontr)
  let ?publication_history = "publications_accepted current_state candidate"
  let ?vote_term = "current_term_of current_state candidate"
  assume "\<not> term_of_tip_of ?publication_history < ?vote_term"
  then have eq: "term_of_tip_of ?publication_history = ?vote_term"
    using accepted_term_current[OF accepted_current, of candidate] by simp
  have pub: "?publication_history \<in> publications_sent current_state"
    using accepted_history_published[OF accepted_published, of candidate] started eq by auto
  obtain other_voters where "quorum (config_of_tip_of ?publication_history) other_voters"
    "voted current_state (owner_of_tip_of ?publication_history) ?vote_term other_voters"
    using published_voted_quorum[OF voted_quorum pub] eq by auto
  then have "candidate = owner_of_tip_of ?publication_history"
    by (rule same_config_vote[OF one_candidate accepted_quorum _ fresh_votes_voted[OF fresh]])
  with published_after_election[OF elected pub] eq none
  show False by auto
qed

lemma election_history_older_invariant:
  assumes "abstract_reachable current_state"
  shows "election_history_older"
  using assms
proof (induction rule: abstract_reachable_induct_steps)
  case (win_election old_state new_state candidate voters)
  have base: "term_of_tip_of (publications_accepted old_state candidate) < current_term_of old_state candidate"
    using win_election
    by (metis single_state.accepted_term_before_current_term single_state.accepted_history_published_invariant single_state.accepted_term_current_invariant
              single_state.join_one_candidate_per_term_invariant single_state.published_voted_quorum_invariant single_state.published_after_election_invariant)
  from win_election base show ?case unfolding single_state.election_history_older_def
    by (fastforce split: if_splits)
qed (auto simp: single_state.election_history_older_def)


end

end
