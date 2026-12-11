theory Commit_Safety
  imports Invariants
begin

context single_state
begin

section \<open>Quorums between committed configurations\<close>

text \<open>
  The lemmas below take \<open>earlier_history\<close>, a ancestor_of of a publication history \<open>publication_history\<close>: an earlier state on the same
  chain, usually one that has been committed or that an election started from. They ask which configurations
  \<open>publication_history\<close> may require quorums of.

  The \<open>gap\<close> hypothesis says that no committed history lies strictly between \<open>earlier_history\<close> and \<open>publication_history\<close> (by
  position). Without such a commit the configuration cannot move on twice: by \<open>edge_hands_over_configuration\<close> a publication
  may only change the configuration if the one before it has taken effect, which happens by being committed.
  So with a gap, the configuration at \<open>earlier_history\<close> is still one of the two that \<open>publication_history\<close> relies on
  (\<open>earlier_config\<close>), and quorums of it can be intersected with those of \<open>h\<close>
  (\<open>earlier_election_quorum\<close>, \<open>earlier_commit_quorum\<close>).
\<close>

lemma ancestor_of_sent:
  assumes parent_closed: "publications_parent_closed"
  assumes positions: "published_positions_advance"
  assumes ran: "publication_history \<in> insert [] (publications_sent current_state)"
  assumes pref: "ancestor_of earlier_history publication_history"
  shows "earlier_history \<in> insert [] (publications_sent current_state)
         \<and> (earlier_history = publication_history
            \<or> position_of_tip_of earlier_history < position_of_tip_of publication_history)"
  using ran pref
proof (induction publication_history)
  case Nil
  then show ?case by simp
next
  case (Cons publication publication_history)
  then have pub: "publication # publication_history \<in> publications_sent current_state" by simp
  then have parent: "publication_history \<in> insert [] (publications_sent current_state)"
    using publications_parent_closed[OF parent_closed] unfolding parent_closed_def by blast
  have inc: "position_of_tip_of publication_history < position_of_tip_of (publication # publication_history)"
    using published_positions_advance[OF positions pub] by (auto simp: edge_advances_position_def position_less_iff)
  show ?case
  proof (cases "earlier_history = publication # publication_history")
    case True
    with pub show ?thesis by simp
  next
    case False
    then have "ancestor_of earlier_history publication_history" using Cons.prems by (simp add: suffix_Cons)
    from Cons.IH[OF parent this] inc show ?thesis by (auto intro: less_trans)
  qed
qed

text \<open>
  Starting at an earlier history, either the old or the new configuration remains the
  that history's configuration until an intervening publication is committed.
  A change to both would require applying such a commit before proposing again.
\<close>

lemma earlier_config:
  assumes parent_closed: "publications_parent_closed"
  assumes positions: "published_positions_advance"
  assumes handover: "published_configurations_handed_over"
  assumes mem: "publication_history \<in> insert [] (publications_sent current_state)"
  assumes ancestor_fact: "ancestor_of earlier_history publication_history"
  assumes gap: "\<forall>commit\<in>publications_committed current_state. \<not> (position_of_tip_of earlier_history < position_of_tip_of commit
                                                                 \<and> position_of_tip_of commit < position_of_tip_of publication_history)"
  shows "config_of_tip_of earlier_history = previous_config_of_tip_of publication_history
         \<or> config_of_tip_of earlier_history = config_of_tip_of publication_history"
  using mem ancestor_fact gap
proof (induction publication_history)
  case Nil
  then show ?case by simp
next
  case (Cons publication publication_history)
  show ?case
  proof (cases "earlier_history = publication # publication_history")
    case True
    then show ?thesis by simp
  next
    case False
    have pub: "publication # publication_history \<in> publications_sent current_state" using Cons.prems(1) by simp
    have parent: "publication_history \<in> insert [] (publications_sent current_state)"
      using ancestor_of_sent[OF parent_closed positions Cons.prems(1), of publication_history] by (simp add: suffix_Cons)
    have pref: "ancestor_of earlier_history publication_history" using Cons.prems(2) False by (simp add: suffix_Cons)
    have inc: "position_of_tip_of publication_history < position_of_tip_of (publication # publication_history)"
      using ancestor_of_sent[OF parent_closed positions Cons.prems(1), of publication_history] by (simp add: suffix_Cons)
    have no_commit: "publication_history \<in> publications_committed current_state \<Longrightarrow> earlier_history = publication_history"
      using ancestor_of_sent[OF parent_closed positions parent pref] Cons.prems(3) inc by blast
    have earlier_gap: "\<forall>commit\<in>publications_committed current_state. \<not> (position_of_tip_of earlier_history < position_of_tip_of commit
                                                                        \<and> position_of_tip_of commit < position_of_tip_of publication_history)"
      using Cons.prems(3) inc by (meson less_trans)
    have ih: "config_of_tip_of earlier_history = previous_config_of_tip_of publication_history
              \<or> config_of_tip_of earlier_history = config_of_tip_of publication_history"
      by (rule Cons.IH[OF parent pref earlier_gap])
    have edge: "edge_hands_over_configuration
                    (publications_committed current_state)
                    publication_history
                    publication" by (rule published_configurations_handed_over[OF handover pub])
    from ih edge no_commit show ?thesis
      unfolding edge_hands_over_configuration_def effective_config_def by auto
  qed
qed

lemma earlier_election_quorum:
  assumes parent_closed: "publications_parent_closed"
  assumes positions: "published_positions_advance"
  assumes handover: "published_configurations_handed_over"
  assumes history_published: "election_history_published"
  assumes committed_effective: "election_committed_configuration_effective"
  assumes committed_quorum: "election_votes_committed_quorum"
  assumes accepted_quorum: "election_votes_accepted_quorum"
  assumes cert: "elections_won current_state (candidate,vote_term) = Some election"
  assumes pref: "ancestor_of earlier_history (election_last_accepted_history election)"
  assumes gap: "\<forall>publication_history\<in>publications_committed current_state. \<not> (position_of_tip_of earlier_history < position_of_tip_of publication_history
                                                                              \<and> position_of_tip_of publication_history < position_of_tip_of (election_last_accepted_history election))"
  assumes applied: "election_last_accepted_history election \<in> publications_committed current_state \<Longrightarrow> earlier_history = election_last_accepted_history election"
  shows "quorum (config_of_tip_of earlier_history) (election_votes election)"
  using earlier_config[OF parent_closed positions handover election_history_published[OF history_published cert] pref gap]
    election_committed_configuration_effective[OF committed_effective cert] election_votes_committed_quorum[OF committed_quorum cert] election_votes_accepted_quorum[OF accepted_quorum cert] applied
  unfolding effective_config_def by auto

lemma earlier_commit_quorum:
  assumes parent_closed: "publications_parent_closed"
  assumes positions: "published_positions_advance"
  assumes handover: "published_configurations_handed_over"
  assumes committed_sent: "committed_published"
  assumes acknowledged: "committed_acknowledged"
  assumes committed: "publication_history \<in> publications_committed current_state"
  assumes pref: "ancestor_of earlier_history publication_history"
  assumes gap: "\<forall>commit\<in>publications_committed current_state. \<not> (position_of_tip_of earlier_history < position_of_tip_of commit
                                                                 \<and> position_of_tip_of commit < position_of_tip_of publication_history)"
  obtains voters where "quorum (config_of_tip_of earlier_history) voters" "\<forall>node\<in>voters. (node,publication_history) \<in> publish_responses_sent current_state"
proof -
  have "publication_history \<in> insert [] (publications_sent current_state)" using committed_published[OF committed_sent committed] by simp
  from earlier_config[OF parent_closed positions handover this pref gap]
  have cfg: "config_of_tip_of earlier_history = previous_config_of_tip_of publication_history
             \<or> config_of_tip_of earlier_history = config_of_tip_of publication_history" .
  obtain voters where "quorum (previous_config_of_tip_of publication_history) voters" "quorum (config_of_tip_of publication_history) voters"
    and receipts: "\<forall>node\<in>voters. (node,publication_history) \<in> publish_responses_sent current_state"
    using committed_acknowledged[OF acknowledged committed] unfolding acknowledged_by_joint_quorum_def by blast
  with cfg have "quorum (config_of_tip_of earlier_history) voters" by auto
  from this receipts show thesis by (rule that)
qed

text \<open>
  \<open>unique_leader term\<close>: at most one node has won an election in \<open>term\<close>. Elections need a quorum of
  joins and a node only joins one candidate per term (\<open>join_one_candidate_per_term\<close>), so two winners in one term would need
  an overlapping voter to have joined both; this is proved from that (\<open>safe_term_invariant\<close>).

  \<open>safe_term term\<close>: \<open>term\<close> cannot lose anything that has been committed in an earlier term. It has a
  unique leader, and every history published in \<open>term\<close> extends every history committed in an earlier term.
  This is the property that the main safety argument establishes for every term by strong induction on
  the term (\<open>safe_term_invariant\<close>), and it is what \<open>earlier_ancestor\<close> assumes for all lower terms.
\<close>

definition unique_leader :: "nat \<Rightarrow> bool" where
  "unique_leader term \<longleftrightarrow>
    (\<forall>candidate candidate' election election'.
      elections_won current_state (candidate, term) = Some election \<longrightarrow>
      elections_won current_state (candidate', term) = Some election' \<longrightarrow> candidate = candidate')"

definition safe_term :: "nat \<Rightarrow> bool" where
  "safe_term term \<longleftrightarrow> unique_leader term
                    \<and> (\<forall>committed\<in>publications_committed current_state. \<forall>published\<in>publications_sent current_state.
                        (term_of_tip_of committed < term
                         \<and> term_of_tip_of published = term)
                            \<longrightarrow> ancestor_of committed published)"

lemma same_term_comparable:
  assumes finite: "finite_publications"
  assumes chain: "published_chain"
  assumes elected: "published_after_election"
  assumes unique: "unique_leader (term_of_tip_of first_history)"
  assumes pub: "first_history \<in> publications_sent current_state" "second_history \<in> publications_sent current_state"
  assumes same: "term_of_tip_of first_history = term_of_tip_of second_history"
  shows "ancestor_of first_history second_history \<or> ancestor_of second_history first_history"
proof -
  have "owner_of_tip_of first_history = owner_of_tip_of second_history"
    using published_after_election[OF elected pub(1)] published_after_election[OF elected pub(2)] unique same
    unfolding unique_leader_def by fastforce
  with published_ancestor_of_last_published[OF finite chain elected pub(1)] published_ancestor_of_last_published[OF finite chain elected pub(2)] same
  show ?thesis by (metis suffix_same_cases)
qed

lemma earlier_ancestor:
  assumes parent_closed: "publications_parent_closed"
  assumes positions: "published_positions_advance"
  assumes committed_sent: "committed_published"
  assumes finite: "finite_publications"
  assumes chain: "published_chain"
  assumes elected: "published_after_election"
  assumes lower: "\<And>other_join_position. other_join_position < vote_term \<Longrightarrow> safe_term other_join_position"
  assumes first_history_fact: "first_history \<in> insert [] (publications_committed current_state)"
  assumes second_history_fact: "second_history \<in> insert [] (publications_sent current_state)"
  assumes bt: "term_of_tip_of second_history < vote_term"
  assumes position: "position_of_tip_of first_history \<le> position_of_tip_of second_history"
  shows "ancestor_of first_history second_history"
proof (cases "first_history = []")
  case True
  then show ?thesis by simp
next
  case False
  then have commit: "first_history \<in> publications_committed current_state" using first_history_fact by simp
  have a_pub: "first_history \<in> publications_sent current_state" by (rule committed_published[OF committed_sent commit])
  have b_pub: "second_history \<in> publications_sent current_state"
  proof (rule ccontr)
    assume "second_history \<notin> publications_sent current_state"
    with second_history_fact have "second_history = []" by simp
    moreover have "position_of_tip_of [] < position_of_tip_of first_history"
      using ancestor_of_sent[OF parent_closed positions, of first_history "[]"] a_pub False by simp
    ultimately show False using position by simp
  qed
  have safe: "safe_term (term_of_tip_of second_history)" by (rule lower[OF bt])
  show ?thesis
  proof (cases "term_of_tip_of first_history = term_of_tip_of second_history")
    case True
    have "unique_leader (term_of_tip_of first_history)" using safe True unfolding safe_term_def by simp
    from same_term_comparable[OF finite chain elected this a_pub b_pub True]
    show ?thesis using ancestor_of_sent[OF parent_closed positions, of first_history second_history] a_pub position by auto
  next
    case False
    then have "term_of_tip_of first_history < term_of_tip_of second_history" using position_term_mono[OF position] by simp
    with safe commit b_pub show ?thesis unfolding safe_term_def by blast
  qed
qed

lemma older_commit_bound:
  assumes covers: "join_position_covers_responses"
  assumes parent_closed: "publications_parent_closed"
  assumes positions: "published_positions_advance"
  assumes handover: "published_configurations_handed_over"
  assumes committed_sent: "committed_published"
  assumes acknowledged: "committed_acknowledged"
  assumes finite: "finite_publications"
  assumes chain: "published_chain"
  assumes elected: "published_after_election"
  assumes history_published: "election_history_published"
  assumes history_older: "election_history_older"
  assumes committed_effective: "election_committed_configuration_effective"
  assumes committed_quorum: "election_votes_committed_quorum"
  assumes accepted_quorum: "election_votes_accepted_quorum"
  assumes votes_fresh: "election_votes_fresh"
  assumes lower: "\<And>other_join_position. other_join_position < vote_term \<Longrightarrow> safe_term other_join_position"
  assumes cert: "elections_won current_state (candidate,vote_term) = Some election"
  assumes committed: "first_history \<in> publications_committed current_state"
  assumes older: "term_of_tip_of first_history < vote_term"
  shows "position_of_tip_of first_history \<le> position_of_tip_of (election_last_accepted_history election)"
proof (rule ccontr)
  let ?second_history = "election_last_accepted_history election"
  let ?commit_set = "publications_committed current_state"
  let ?small = "insert [] {publication_history \<in> ?commit_set. position_of_tip_of publication_history \<le> position_of_tip_of ?second_history}"
  let ?large = "{publication_history \<in> ?commit_set. term_of_tip_of publication_history < vote_term
                 \<and> position_of_tip_of ?second_history < position_of_tip_of publication_history}"
  assume not_le: "\<not> position_of_tip_of first_history \<le> position_of_tip_of ?second_history"
  have fin: "finite ?commit_set" using finite_publications[OF finite] committed_published[OF committed_sent] by (meson finite_subset subsetI)
  obtain commit where kin: "commit \<in> ?small" and kmax: "\<And>publication_history. publication_history \<in> ?small \<Longrightarrow> position_of_tip_of publication_history \<le> position_of_tip_of commit"
    by (rule position_maximum[of ?small position_of_tip_of]) (use fin in auto)
  obtain publication where xin: "publication \<in> ?large" and xmin: "\<And>publication_history. publication_history \<in> ?large \<Longrightarrow> position_of_tip_of publication \<le> position_of_tip_of publication_history"
    by (rule position_minimum[of ?large position_of_tip_of]) (use fin committed older not_le in auto)
  from kin have kcomm: "commit \<in> insert [] ?commit_set" and kb: "position_of_tip_of commit \<le> position_of_tip_of ?second_history"
    by (auto simp: position_le_iff split: list.splits)
  from xin have xc: "publication \<in> ?commit_set" and xt: "term_of_tip_of publication < vote_term" and bx: "position_of_tip_of ?second_history < position_of_tip_of publication" by auto
  have kp: "ancestor_of commit ?second_history"
    by (rule earlier_ancestor[OF parent_closed positions committed_sent finite chain elected lower kcomm election_history_published[OF history_published cert] election_history_older[OF history_older cert] kb])
  have x_pub: "publication \<in> insert [] (publications_sent current_state)" using committed_published[OF committed_sent xc] by simp
  have kx: "ancestor_of commit publication"
    by (rule earlier_ancestor[OF parent_closed positions committed_sent finite chain elected lower kcomm x_pub xt less_imp_le[OF le_less_trans[OF kb bx]]])
  have b_gap: "publication_history \<in> ?commit_set \<Longrightarrow> position_of_tip_of commit < position_of_tip_of publication_history \<Longrightarrow>
    position_of_tip_of publication_history \<le> position_of_tip_of ?second_history \<Longrightarrow> False" for publication_history
    using kmax[of publication_history] by auto
  have x_gap: "publication_history \<in> ?commit_set \<Longrightarrow> position_of_tip_of commit < position_of_tip_of publication_history \<Longrightarrow>
    position_of_tip_of publication_history < position_of_tip_of publication \<Longrightarrow> False" for publication_history
  proof -
    assume hc: "publication_history \<in> ?commit_set" and kh: "position_of_tip_of commit < position_of_tip_of publication_history" and hx: "position_of_tip_of publication_history < position_of_tip_of publication"
    have "position_of_tip_of ?second_history < position_of_tip_of publication_history" by (rule not_le_imp_less) (rule notI, erule b_gap[OF hc kh])
    moreover have "term_of_tip_of publication_history < vote_term" using position_term_mono[OF less_imp_le[OF hx]] xt by simp
    ultimately have "publication_history \<in> ?large" using hc by simp
    from xmin[OF this] hx show False by simp
  qed
  have applied: "commit = ?second_history" if "?second_history \<in> ?commit_set"
  proof (rule ccontr)
    assume "commit \<noteq> ?second_history"
    from ancestor_of_sent[OF parent_closed positions election_history_published[OF history_published cert] kp] this
    have "position_of_tip_of commit < position_of_tip_of ?second_history" by blast
    from b_gap[OF that this order_refl] show False .
  qed
  have bg: "\<forall>publication_history\<in>?commit_set. \<not> (position_of_tip_of commit < position_of_tip_of publication_history
                                                 \<and> position_of_tip_of publication_history < position_of_tip_of ?second_history)"
    using b_gap by (meson less_imp_le)
  have xg: "\<forall>publication_history\<in>?commit_set. \<not> (position_of_tip_of commit < position_of_tip_of publication_history
                                                 \<and> position_of_tip_of publication_history < position_of_tip_of publication)"
    using x_gap by blast
  have eq: "quorum (config_of_tip_of commit) (election_votes election)"
    by (rule earlier_election_quorum[OF parent_closed positions handover history_published committed_effective committed_quorum accepted_quorum cert kp bg applied])
  obtain voters where quorum_fact: "quorum (config_of_tip_of commit) voters" and receipts: "\<forall>node\<in>voters. (node,publication) \<in> publish_responses_sent current_state"
    by (rule earlier_commit_quorum[OF parent_closed positions handover committed_sent acknowledged xc kx xg])
  obtain node where node_fact: "node \<in> election_votes election" "node \<in> voters" using quorum_intersects[OF eq quorum_fact] by blast
  obtain join_position where join_position_fact: "join_position \<le> position_of_tip_of ?second_history" "(node,candidate,vote_term,join_position) \<in> joins_sent current_state"
    using election_votes_fresh[OF votes_fresh cert] node_fact(1) unfolding fresh_votes_def by blast
  have "(node,publication) \<in> publish_responses_sent current_state" using receipts node_fact(2) by blast
  from join_position_covers_responses[OF covers join_position_fact(2) this xt] join_position_fact(1) bx
  show False by order
qed

theorem every_term_safe:
  assumes covers: "join_position_covers_responses"
  assumes one_candidate: "join_one_candidate_per_term"
  assumes parent_closed: "publications_parent_closed"
  assumes positions: "published_positions_advance"
  assumes handover: "published_configurations_handed_over"
  assumes committed_sent: "committed_published"
  assumes acknowledged: "committed_acknowledged"
  assumes finite: "finite_publications"
  assumes chain: "published_chain"
  assumes elected: "published_after_election"
  assumes history_published: "election_history_published"
  assumes history_older: "election_history_older"
  assumes committed_effective: "election_committed_configuration_effective"
  assumes committed_quorum: "election_votes_committed_quorum"
  assumes accepted_quorum: "election_votes_accepted_quorum"
  assumes votes_fresh: "election_votes_fresh"
  shows "safe_term vote_term"
proof (induction vote_term rule: less_induct)
  case (less vote_term)
  have older: "position_of_tip_of first_history \<le> position_of_tip_of (election_last_accepted_history election)"
    if "elections_won current_state (candidate,vote_term) = Some election" "first_history \<in> publications_committed current_state" "term_of_tip_of first_history < vote_term" for first_history candidate election
    by (rule older_commit_bound[OF covers parent_closed positions handover committed_sent acknowledged finite chain elected
          history_published history_older committed_effective committed_quorum accepted_quorum votes_fresh less.IH that])
  have unique: "unique_leader vote_term"
  proof (unfold unique_leader_def, intro allI impI)
    fix candidate other_candidate election other_election
    assume cert: "elections_won current_state (candidate,vote_term) = Some election" "elections_won current_state (other_candidate,vote_term) = Some other_election"
    let ?commit_set = "publications_committed current_state"
    let ?older = "insert [] {publication_history \<in> ?commit_set. term_of_tip_of publication_history < vote_term}"
    have fin: "finite ?commit_set" using finite_publications[OF finite] committed_published[OF committed_sent] by (meson finite_subset subsetI)
    obtain commit where commit_fact: "commit \<in> ?older" and max: "\<And>publication_history. publication_history \<in> ?older \<Longrightarrow> position_of_tip_of publication_history \<le> position_of_tip_of commit"
      by (rule position_maximum[of ?older position_of_tip_of]) (use fin in auto)
    have kcomm: "commit \<in> insert [] ?commit_set" using commit_fact by auto
    have votes: "quorum (config_of_tip_of commit) (election_votes certified_election)" if certg: "elections_won current_state (node,vote_term) = Some certified_election" for node certified_election
    proof -
      let ?second_history = "election_last_accepted_history certified_election"
      have old: "term_of_tip_of ?second_history < vote_term" by (rule election_history_older[OF history_older certg])
      have kb: "position_of_tip_of commit \<le> position_of_tip_of ?second_history" using commit_fact older[OF certg, of commit]
        by (auto simp: position_le_iff split: list.splits)
      have mem: "?second_history \<in> insert [] (publications_sent current_state)" by (rule election_history_published[OF history_published certg])
      have pref: "ancestor_of commit ?second_history" by (rule earlier_ancestor[OF parent_closed positions committed_sent finite chain elected less.IH kcomm mem old kb])
      have cutoff: "publication_history \<in> ?commit_set \<Longrightarrow> position_of_tip_of publication_history \<le> position_of_tip_of ?second_history \<Longrightarrow> position_of_tip_of publication_history \<le> position_of_tip_of commit" for publication_history
        using old max[of publication_history] position_term_mono[of "position_of_tip_of publication_history" "position_of_tip_of ?second_history"] by auto
      have gap: "\<forall>publication_history\<in>?commit_set. \<not> (position_of_tip_of commit < position_of_tip_of publication_history
                                                      \<and> position_of_tip_of publication_history < position_of_tip_of ?second_history)"
      proof (intro ballI notI, elim conjE)
        fix publication_history
        assume hc: "publication_history \<in> ?commit_set" and kh: "position_of_tip_of commit < position_of_tip_of publication_history" and hb: "position_of_tip_of publication_history < position_of_tip_of ?second_history"
        from cutoff[OF hc less_imp_le[OF hb]] kh show False by order
      qed
      have applied: "?second_history \<in> ?commit_set \<Longrightarrow> commit = ?second_history"
        using cutoff[of ?second_history] ancestor_of_sent[OF parent_closed positions mem pref] by auto
      show ?thesis by (rule earlier_election_quorum[OF parent_closed positions handover history_published committed_effective committed_quorum accepted_quorum certg pref gap applied])
    qed
    show "candidate = other_candidate" by (rule same_config_vote[OF one_candidate votes[OF cert(1)] votes[OF cert(2)]
          fresh_votes_voted[OF election_votes_fresh[OF votes_fresh cert(1)]]
          fresh_votes_voted[OF election_votes_fresh[OF votes_fresh cert(2)]]])
  qed
  have "ancestor_of first_history second_history" if ac: "first_history \<in> publications_committed current_state" and bp: "second_history \<in> publications_sent current_state"
    and at: "term_of_tip_of first_history < vote_term" and bt: "term_of_tip_of second_history = vote_term" for first_history second_history
  proof -
    obtain election where cert: "elections_won current_state (owner_of_tip_of second_history,vote_term) = Some election" and base: "ancestor_of (election_last_accepted_history election) second_history"
      using published_after_election[OF elected bp] bt by blast
    have "first_history \<in> insert [] (publications_committed current_state)" using ac by simp
    from earlier_ancestor[OF parent_closed positions committed_sent finite chain elected less.IH this election_history_published[OF history_published cert] election_history_older[OF history_older cert] older[OF cert ac at]] base
    show ?thesis by (rule suffix_order.trans)
  qed
  with unique show ?case unfolding safe_term_def by blast
qed

section \<open>Safety for reachable executions\<close>

lemma safe_term_invariant:
  assumes "abstract_reachable current_state"
  shows "safe_term vote_term"
  using join_position_covers_responses_invariant[OF assms]
    join_one_candidate_per_term_invariant[OF assms]
    publications_parent_closed_invariant[OF assms]
    published_positions_advance_invariant[OF assms]
    published_configurations_handed_over_invariant[OF assms]
    committed_published_invariant[OF assms]
    committed_acknowledged_invariant[OF assms]
    finite_publications_invariant[OF assms]
    published_chain_invariant[OF assms]
    published_after_election_invariant[OF assms]
    election_history_published_invariant[OF assms]
    election_history_older_invariant[OF assms]
    election_committed_configuration_effective_invariant[OF assms]
    election_votes_committed_quorum_invariant[OF assms]
    election_votes_accepted_quorum_invariant[OF assms]
    election_votes_fresh_invariant[OF assms]
  by (blast intro: every_term_safe)

theorem one_election_candidate_per_term:
  assumes "abstract_reachable current_state"
    "elections_won current_state (candidate,vote_term) = Some election" "elections_won current_state (other_candidate,vote_term) = Some other_election"
  shows "candidate = other_candidate"
  using safe_term_invariant[OF assms(1), of vote_term] assms(2,3)
  unfolding safe_term_def unique_leader_def by blast

theorem unique_publication:
  assumes reach: "abstract_reachable current_state"
  assumes pub: "first_history \<in> publications_sent current_state" "second_history \<in> publications_sent current_state"
  assumes position: "position_of_tip_of first_history = position_of_tip_of second_history"
  shows "first_history = second_history"
proof -
  have unique: "unique_leader (term_of_tip_of first_history)" using safe_term_invariant[OF reach, of "term_of_tip_of first_history"]
    unfolding safe_term_def by simp
  from same_term_comparable[OF finite_publications_invariant[OF reach] published_chain_invariant[OF reach] published_after_election_invariant[OF reach] unique pub] position
  have "ancestor_of first_history second_history \<or> ancestor_of second_history first_history" by simp
  with ancestor_of_sent[OF publications_parent_closed_invariant[OF reach] published_positions_advance_invariant[OF reach], of first_history second_history] ancestor_of_sent[OF publications_parent_closed_invariant[OF reach] published_positions_advance_invariant[OF reach], of second_history first_history] pub position
  show ?thesis by auto
qed

theorem committed_states_form_chain:
  assumes reach: "abstract_reachable current_state"
  assumes commits: "first_history \<in> publications_committed current_state" "second_history \<in> publications_committed current_state"
  shows "ancestor_of first_history second_history \<or> ancestor_of second_history first_history"
proof -
  have pub: "first_history \<in> publications_sent current_state" "second_history \<in> publications_sent current_state"
    using committed_published[OF committed_published_invariant[OF reach] commits(1)] committed_published[OF committed_published_invariant[OF reach] commits(2)] by auto
  consider (earlier) "term_of_tip_of first_history < term_of_tip_of second_history" | (same) "term_of_tip_of first_history = term_of_tip_of second_history" | (later) "term_of_tip_of second_history < term_of_tip_of first_history" by linarith
  then show ?thesis
  proof cases
    case earlier
    then show ?thesis using safe_term_invariant[OF reach, of "term_of_tip_of second_history"] commits(1) pub(2)
      unfolding safe_term_def by blast
  next
    case same
    have "unique_leader (term_of_tip_of first_history)" using safe_term_invariant[OF reach, of "term_of_tip_of first_history"]
      unfolding safe_term_def by simp
    then show ?thesis by (rule same_term_comparable[OF finite_publications_invariant[OF reach] published_chain_invariant[OF reach] published_after_election_invariant[OF reach] _ pub same])
  next
    case later
    then show ?thesis using safe_term_invariant[OF reach, of "term_of_tip_of first_history"] commits(2) pub(1)
      unfolding safe_term_def by blast
  qed
qed

theorem leader_completeness:
  assumes reach: "abstract_reachable current_state"
  assumes committed: "committed_history \<in> publications_committed current_state"
  assumes published: "published_history \<in> publications_sent current_state"
  assumes later: "position_of_tip_of committed_history < position_of_tip_of published_history"
  shows "ancestor_of committed_history published_history"
proof -
  have committed_sent: "committed_history \<in> publications_sent current_state"
    using committed_published[OF committed_published_invariant[OF reach] committed] .
  consider (earlier) "term_of_tip_of committed_history < term_of_tip_of published_history"
    | (same) "term_of_tip_of committed_history = term_of_tip_of published_history"
    using later unfolding position_less_iff by fastforce
  then show ?thesis
  proof cases
    case earlier
    then show ?thesis using safe_term_invariant[OF reach, of "term_of_tip_of published_history"] committed published
      unfolding safe_term_def by blast
  next
    case same
    have "unique_leader (term_of_tip_of committed_history)"
      using safe_term_invariant[OF reach, of "term_of_tip_of committed_history"] unfolding safe_term_def by simp
    from same_term_comparable[OF finite_publications_invariant[OF reach] published_chain_invariant[OF reach]
        published_after_election_invariant[OF reach] this committed_sent published same]
    show ?thesis
    proof
      assume "ancestor_of committed_history published_history"
      then show ?thesis .
    next
      assume "ancestor_of published_history committed_history"
      from ancestor_of_sent[OF publications_parent_closed_invariant[OF reach]
          published_positions_advance_invariant[OF reach] _ this] committed_sent later
      show ?thesis by auto
    qed
  qed
qed

end

end
