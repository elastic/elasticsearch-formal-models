
theory Current_History
  imports Commit_Safety
begin

section \<open>The quorum for a first commit\<close>

context abstract_model
begin

abbreviation current_published_history :: "abstract_state \<Rightarrow> node \<Rightarrow> publication_history" where
  "current_published_history abstract_state node \<equiv> last_published_history_of abstract_state (node, current_term_of abstract_state node)"

end

context single_state
begin

text \<open>
  The clauses that make up \<open>current_published_history_ok\<close> (defined below), which relate a node's current term to the histories that it
  extends in that term. Every election that a node has won is in a term no later than its current one
  (\<open>elections_term_bounded\<close>). A node for which \<open>has_published_in_current_term\<close> holds has published that history (\<open>current_published_history_published\<close>), and has either
  accepted it or accepted its parent (\<open>current_published_history_accepted\<close>): it accepts each publication that it
  makes only after publishing it.
\<close>

text \<open>
  \<open>has_published_in_current_term node\<close>: \<open>node\<close> is the active leader of its current term, and the
  history that it is extending (\<open>current_published_history\<close>) ends in that term. A leader that has just won extends
  the history that it won with, which ends in an earlier term, so this says that it has published in its current
  term.
\<close>

definition has_published_in_current_term :: "node \<Rightarrow> bool" where
  "has_published_in_current_term node \<longleftrightarrow>
    active_leader current_state node
    \<and> term_of_tip_of (current_published_history current_state node) = current_term_of current_state node"

definition elections_term_bounded :: bool where
  "elections_term_bounded \<longleftrightarrow>
    (\<forall>node term. elections_won current_state (node, term) \<noteq> None \<longrightarrow> term \<le> current_term_of current_state node)"

lemma elections_term_bounded_invariant:
  assumes "abstract_reachable current_state"
  shows "elections_term_bounded"
  using assms
proof (induction rule: abstract_reachable_induct_steps)
  case start_join
  thus ?case unfolding single_state.elections_term_bounded_def
    by (fastforce split: if_splits intro: order_trans less_imp_le)
next
  case win_election
  thus ?case unfolding single_state.elections_term_bounded_def by (fastforce split: if_splits)
qed (auto simp: single_state.elections_term_bounded_def)

definition current_published_history_published :: bool where
  "current_published_history_published \<longleftrightarrow>
    (\<forall>node. has_published_in_current_term node \<longrightarrow>
        current_published_history current_state node \<in> publications_sent current_state)"

lemma current_published_history_publish:
  assumes old_reachable: "abstract_reachable old_state"
  assumes new_reachable: "abstract_reachable new_state"
  assumes tip: "last_published_history_of old_state (leader, current_term_of old_state leader) = parent"
  assumes new: "new_history = request # parent"
  assumes sent: "publications_sent new_state = insert new_history (publications_sent old_state)"
  assumes owner: "owner_of_tip_of new_history = leader"
  assumes new_term: "term_of_tip_of new_history = current_term_of old_state leader"
  assumes terms: "current_term_of new_state = current_term_of old_state"
  shows "current_published_history new_state leader = new_history"
proof -
  have finite: "single_state.finite_publications old_state" and next_finite: "single_state.finite_publications new_state"
    using old_reachable new_reachable by (blast dest: single_state.finite_publications_invariant)+
  have chain: "single_state.published_chain old_state" and next_chain: "single_state.published_chain new_state"
    and elected: "single_state.published_after_election old_state"
    and next_elected: "single_state.published_after_election new_state"
    using old_reachable new_reachable
    by (blast dest: single_state.published_chain_invariant single_state.published_after_election_invariant)+
  have extends: "\<And>history. ancestor_of history parent \<Longrightarrow> ancestor_of history new_history"
    using new by (simp add: suffix_Cons)
  have new_in: "new_history \<in> published_by new_state leader (current_term_of old_state leader)"
    unfolding published_by_def using owner new_term sent by simp
  have greatest: "\<forall>other\<in>published_by new_state leader (current_term_of old_state leader). ancestor_of other new_history"
  proof
    fix other
    assume "other \<in> published_by new_state leader (current_term_of old_state leader)"
    then have "other = new_history
               \<or> other \<in> published_by old_state leader (current_term_of old_state leader)"
      unfolding published_by_def using sent by auto
    then show "ancestor_of other new_history"
    proof
      assume "other = new_history"
      then show ?thesis by simp
    next
      assume "other \<in> published_by old_state leader (current_term_of old_state leader)"
      then have "ancestor_of other (last_published_history_of old_state (leader, current_term_of old_state leader))"
        by (rule single_state.last_published_history_publication(2)[OF finite chain elected])
      then show ?thesis using tip extends by metis
    qed
  qed
  show ?thesis
    using single_state.last_published_history_eq[OF next_finite next_chain next_elected new_in greatest] by (simp add: terms)
qed

lemma current_published_history_published_invariant:
  assumes "abstract_reachable current_state"
  shows "current_published_history_published"
  using assms
proof (induction rule: abstract_reachable_induct_steps)
  case (start_join old_state new_state node candidate vote_term)
  have bounded: "single_state.elections_term_bounded old_state"
    using start_join by (blast dest: single_state.elections_term_bounded_invariant)
  have not_won: "elections_won old_state (node, vote_term) = None"
    using bounded start_join unfolding single_state.elections_term_bounded_def by fastforce
  have terms: "current_term_of new_state = (current_term_of old_state)(node := vote_term)"
    and elections: "elections_won new_state = elections_won old_state"
    and sent: "publications_sent new_state = publications_sent old_state"
    and lph: "\<And>key. last_published_history_of new_state key = last_published_history_of old_state key"
    using start_join by simp_all
  show ?case unfolding single_state.current_published_history_published_def single_state.has_published_in_current_term_def
      active_leader_def
  proof (intro allI impI)
    fix voter
    assume published: "elections_won new_state (voter, current_term_of new_state voter) \<noteq> None
                       \<and> term_of_tip_of (current_published_history new_state voter) = current_term_of new_state voter"
    show "current_published_history new_state voter \<in> publications_sent new_state"
    proof (cases "voter = node")
      case True
      then show ?thesis using published not_won terms elections by simp
    next
      case False
      have old_published: "single_state.has_published_in_current_term old_state voter"
        using published False terms elections lph
        unfolding single_state.has_published_in_current_term_def active_leader_def by simp
      then have "current_published_history old_state voter \<in> publications_sent old_state"
        using start_join.IH unfolding single_state.current_published_history_published_def by blast
      then show ?thesis using False terms lph sent by simp
    qed
  qed
next
  case (win_election old_state new_state candidate voters)
  have elected: "single_state.published_after_election old_state"
    using win_election by (blast dest: single_state.published_after_election_invariant)
  have base: "term_of_tip_of (publications_accepted old_state candidate) < current_term_of old_state candidate"
    using win_election
    by (metis single_state.accepted_term_before_current_term single_state.accepted_history_published_invariant
              single_state.accepted_term_current_invariant single_state.join_one_candidate_per_term_invariant
              single_state.published_voted_quorum_invariant single_state.published_after_election_invariant)
  have empty: "published_by old_state candidate (current_term_of old_state candidate) = {}"
    using elected win_election unfolding single_state.published_after_election_def published_by_def by fastforce
  have terms: "current_term_of new_state = current_term_of old_state" "publications_sent new_state = publications_sent old_state"
    using win_election by simp_all
  have winner: "current_published_history new_state candidate = publications_accepted old_state candidate"
    using last_published_history_win_new[OF empty] win_election terms by simp
  have others: "\<And>node. node \<noteq> candidate \<Longrightarrow> current_published_history new_state node = current_published_history old_state node"
    using last_published_history_win_other win_election terms by simp
  show ?case unfolding single_state.current_published_history_published_def single_state.has_published_in_current_term_def
      active_leader_def
  proof (intro allI impI)
    fix node
    assume published: "elections_won new_state (node, current_term_of new_state node) \<noteq> None
                       \<and> term_of_tip_of (current_published_history new_state node) = current_term_of new_state node"
    show "current_published_history new_state node \<in> publications_sent new_state"
    proof (cases "node = candidate")
      case True
      then show ?thesis using published winner terms base by simp
    next
      case False
      have old_published: "single_state.has_published_in_current_term old_state node"
        using published False others terms win_election
        unfolding single_state.has_published_in_current_term_def active_leader_def by auto
      then have "current_published_history old_state node \<in> publications_sent old_state"
        using win_election.IH unfolding single_state.current_published_history_published_def by blast
      then show ?thesis using False others terms by simp
    qed
  qed
next
  case (publish old_state new_state leader version new_config voters new_publication_history)
  have tip: "last_published_history_of old_state (leader, current_term_of old_state leader) = publications_accepted old_state leader"
    using publish by blast
  have owner: "owner_of_tip_of new_publication_history = leader"
    and new_term: "term_of_tip_of new_publication_history = current_term_of old_state leader"
    and sent: "publications_sent new_state = insert new_publication_history (publications_sent old_state)"
    and new: "new_publication_history = hd new_publication_history # publications_accepted old_state leader"
    and terms: "current_term_of new_state = current_term_of old_state"
    using publish by simp_all
  have same: "current_published_history new_state leader = new_publication_history"
    using current_published_history_publish[OF _ _ tip new sent owner new_term terms] publish by blast
  have elections: "elections_won new_state = elections_won old_state" using publish by simp
  have others: "\<And>node. node \<noteq> leader \<Longrightarrow> current_published_history new_state node = current_published_history old_state node"
    using last_published_history_publish_other[OF owner new_term, of _ old_state] publish terms by auto
  show ?case unfolding single_state.current_published_history_published_def single_state.has_published_in_current_term_def
      active_leader_def
  proof (intro allI impI)
    fix node
    assume published: "elections_won new_state (node, current_term_of new_state node) \<noteq> None
                       \<and> term_of_tip_of (current_published_history new_state node) = current_term_of new_state node"
    show "current_published_history new_state node \<in> publications_sent new_state"
    proof (cases "node = leader")
      case True
      then show ?thesis using same sent by simp
    next
      case False
      then have old_published: "single_state.has_published_in_current_term old_state node"
        using published others elections terms
        unfolding single_state.has_published_in_current_term_def active_leader_def by simp
      then have "current_published_history old_state node \<in> publications_sent old_state"
        using publish.IH unfolding single_state.current_published_history_published_def by blast
      then show ?thesis using False others sent by simp
    qed
  qed
qed (auto simp: single_state.current_published_history_published_def single_state.has_published_in_current_term_def
            active_leader_def)

definition current_published_history_accepted :: bool where
  "current_published_history_accepted \<longleftrightarrow>
    (\<forall>node. has_published_in_current_term node \<longrightarrow>
        publications_accepted current_state node = current_published_history current_state node
        \<or> publications_accepted current_state node = tl (current_published_history current_state node))"

lemma elections_term_bounded:
  assumes "elections_term_bounded"
  shows "elections_won current_state (node,vote_term) \<noteq> None \<Longrightarrow> vote_term \<le> current_term_of current_state node"
  using assms unfolding elections_term_bounded_def by blast

lemma current_published_history_published:
  assumes "current_published_history_published"
  shows "has_published_in_current_term node \<Longrightarrow>
    current_published_history current_state node \<in> publications_sent current_state"
  using assms unfolding current_published_history_published_def by blast

lemma current_published_history_accepted:
  assumes "current_published_history_accepted"
  shows "has_published_in_current_term node \<Longrightarrow>
    publications_accepted current_state node = current_published_history current_state node
    \<or> publications_accepted current_state node = tl (current_published_history current_state node)"
  using assms unfolding current_published_history_accepted_def by blast

text \<open>
  The invariant \<open>current_published_history_ok\<close> is the conjunction of these clauses. A lemma that needs
  only some of them assumes just those, so the invariant itself is only needed to establish all of them together.
  The bundle \<open>current_published_history_ok_defs\<close> unfolds the invariant and every clause.
\<close>

definition current_published_history_ok :: bool where
  "current_published_history_ok \<longleftrightarrow>
    elections_term_bounded
    \<and> current_published_history_published
    \<and> current_published_history_accepted"

lemmas current_published_history_ok_defs = current_published_history_ok_def has_published_in_current_term_def elections_term_bounded_def
  current_published_history_published_def current_published_history_accepted_def

text \<open>
  Each clause of \<open>current_published_history_ok\<close> follows from it. They are stated together in
  \<open>current_published_history_ok_clauses\<close>, and each is available as \<open>current_published_history_ok_clause\<close>.
\<close>

lemma current_published_history_ok_clauses:
  assumes "current_published_history_ok"
  shows current_published_history_ok_elections_term_bounded: "elections_term_bounded"
    and current_published_history_ok_current_published_history_published: "current_published_history_published"
    and current_published_history_ok_current_published_history_accepted: "current_published_history_accepted"
  using assms unfolding current_published_history_ok_def by blast+


text \<open>
  A leader that is extending its own current-term history has accepted all of it, or all but its newest
  publication, so it can only accept a newer publication of that term by accepting the publication that it has
  just published. This is the one clause that mentions \<open>publications_accepted\<close>, so it is the only one to
  re-establish when a node accepts a publication.
\<close>

lemma accept_at_current_published_history:
  assumes reach: "abstract_reachable current_state"
  assumes local: "current_published_history_accepted"
  assumes published: "has_published_in_current_term node"
  assumes pub: "publication_history \<in> publications_sent current_state"
  assumes same: "term_of_tip_of publication_history = current_term_of current_state node"
  assumes inc: "position_of_tip_of (publications_accepted current_state node) < position_of_tip_of publication_history"
  shows "publication_history = current_published_history current_state node"
proof -
  from published have active: "active_leader current_state node"
    and current: "term_of_tip_of (current_published_history current_state node) = current_term_of current_state node"
    unfolding has_published_in_current_term_def by simp_all
  let ?vote_term = "current_term_of current_state node"
  let ?tip = "current_published_history current_state node"
  let ?first_history = "publications_accepted current_state node"
  obtain election other_election where certs: "elections_won current_state (node,?vote_term) = Some election" "elections_won current_state (owner_of_tip_of publication_history,?vote_term) = Some other_election"
    using active published_after_election[OF published_after_election_invariant[OF reach] pub] same unfolding active_leader_def by auto
  have node_fact: "node = owner_of_tip_of publication_history" by (rule one_election_candidate_per_term[OF reach certs])
  have pref: "ancestor_of publication_history ?tip" using published_ancestor_of_last_published[OF finite_publications_invariant[OF reach] published_chain_invariant[OF reach] published_after_election_invariant[OF reach] pub] node_fact same by simp
  have accepted: "?first_history = ?tip \<or> ?first_history = tl ?tip"
    by (rule current_published_history_accepted[OF local published])
  show ?thesis
  proof (rule ccontr)
    assume ne: "publication_history \<noteq> ?tip"
    have "ancestor_of publication_history (tl ?tip)"
      using pref ne by (cases ?tip) (auto simp: suffix_Cons)
    with pref accepted have "ancestor_of publication_history ?first_history" by auto
    from ancestor_of_sent[OF publications_parent_closed_invariant[OF reach] published_positions_advance_invariant[OF reach] accepted_history_published[OF accepted_history_published_invariant[OF reach], of node] this] inc
    show False by auto
  qed
qed

lemma current_published_history_accepted_invariant:
  assumes "abstract_reachable current_state"
  shows "current_published_history_accepted"
  using assms
proof (induction rule: abstract_reachable_induct_steps)
  case (start_join old_state new_state node candidate vote_term)
  have bounded: "single_state.elections_term_bounded old_state"
    using start_join by (blast dest: single_state.elections_term_bounded_invariant)
  have not_won: "elections_won old_state (node, vote_term) = None"
    using bounded start_join unfolding single_state.elections_term_bounded_def by fastforce
  have terms: "current_term_of new_state = (current_term_of old_state)(node := vote_term)"
    and elections: "elections_won new_state = elections_won old_state"
    and accepted: "publications_accepted new_state = publications_accepted old_state"
    and lph: "\<And>key. last_published_history_of new_state key = last_published_history_of old_state key"
    using start_join by simp_all
  show ?case unfolding single_state.current_published_history_accepted_def single_state.has_published_in_current_term_def
      active_leader_def
  proof (intro allI impI)
    fix voter
    assume published: "elections_won new_state (voter, current_term_of new_state voter) \<noteq> None
                       \<and> term_of_tip_of (current_published_history new_state voter) = current_term_of new_state voter"
    show "publications_accepted new_state voter = current_published_history new_state voter
          \<or> publications_accepted new_state voter = tl (current_published_history new_state voter)"
    proof (cases "voter = node")
      case True
      then show ?thesis using published not_won terms elections by simp
    next
      case False
      have old_published: "single_state.has_published_in_current_term old_state voter"
        using published False terms elections lph
        unfolding single_state.has_published_in_current_term_def active_leader_def by simp
      then have "publications_accepted old_state voter = current_published_history old_state voter
                 \<or> publications_accepted old_state voter = tl (current_published_history old_state voter)"
        using start_join.IH unfolding single_state.current_published_history_accepted_def by blast
      then show ?thesis using False terms lph accepted by simp
    qed
  qed
next
  case (win_election old_state new_state candidate voters)
  have elected: "single_state.published_after_election old_state"
    using win_election by (blast dest: single_state.published_after_election_invariant)
  have base: "term_of_tip_of (publications_accepted old_state candidate) < current_term_of old_state candidate"
    using win_election
    by (metis single_state.accepted_term_before_current_term single_state.accepted_history_published_invariant
              single_state.accepted_term_current_invariant single_state.join_one_candidate_per_term_invariant
              single_state.published_voted_quorum_invariant single_state.published_after_election_invariant)
  have empty: "published_by old_state candidate (current_term_of old_state candidate) = {}"
    using elected win_election unfolding single_state.published_after_election_def published_by_def by fastforce
  have terms: "current_term_of new_state = current_term_of old_state" "publications_accepted new_state = publications_accepted old_state"
    using win_election by simp_all
  have winner: "current_published_history new_state candidate = publications_accepted old_state candidate"
    using last_published_history_win_new[OF empty] win_election terms by simp
  have others: "\<And>node. node \<noteq> candidate \<Longrightarrow> current_published_history new_state node = current_published_history old_state node"
    using last_published_history_win_other win_election terms by simp
  show ?case unfolding single_state.current_published_history_accepted_def single_state.has_published_in_current_term_def
      active_leader_def
  proof (intro allI impI)
    fix node
    assume published: "elections_won new_state (node, current_term_of new_state node) \<noteq> None
                       \<and> term_of_tip_of (current_published_history new_state node) = current_term_of new_state node"
    show "publications_accepted new_state node = current_published_history new_state node
          \<or> publications_accepted new_state node = tl (current_published_history new_state node)"
    proof (cases "node = candidate")
      case True
      then show ?thesis using published winner terms base by simp
    next
      case False
      have old_published: "single_state.has_published_in_current_term old_state node"
        using published False others terms win_election
        unfolding single_state.has_published_in_current_term_def active_leader_def by auto
      then have "publications_accepted old_state node = current_published_history old_state node
                 \<or> publications_accepted old_state node = tl (current_published_history old_state node)"
        using win_election.IH unfolding single_state.current_published_history_accepted_def by blast
      then show ?thesis using False others terms by simp
    qed
  qed
next
  case (publish old_state new_state leader version new_config voters new_publication_history)
  have tip: "last_published_history_of old_state (leader, current_term_of old_state leader) = publications_accepted old_state leader"
    using publish by blast
  have owner: "owner_of_tip_of new_publication_history = leader"
    and new_term: "term_of_tip_of new_publication_history = current_term_of old_state leader"
    and sent: "publications_sent new_state = insert new_publication_history (publications_sent old_state)"
    and new: "new_publication_history = hd new_publication_history # publications_accepted old_state leader"
    and terms: "current_term_of new_state = current_term_of old_state"
    and accepted: "publications_accepted new_state = publications_accepted old_state"
    and elections: "elections_won new_state = elections_won old_state"
    using publish by simp_all
  have same: "current_published_history new_state leader = new_publication_history"
    using current_published_history_publish[OF _ _ tip new sent owner new_term terms] publish by blast
  have parent: "tl new_publication_history = publications_accepted old_state leader" using publish by simp
  have others: "\<And>node. node \<noteq> leader \<Longrightarrow> current_published_history new_state node = current_published_history old_state node"
    using last_published_history_publish_other[OF owner new_term, of _ old_state] publish terms by auto
  show ?case unfolding single_state.current_published_history_accepted_def single_state.has_published_in_current_term_def
      active_leader_def
  proof (intro allI impI)
    fix node
    assume published: "elections_won new_state (node, current_term_of new_state node) \<noteq> None
                       \<and> term_of_tip_of (current_published_history new_state node) = current_term_of new_state node"
    show "publications_accepted new_state node = current_published_history new_state node
          \<or> publications_accepted new_state node = tl (current_published_history new_state node)"
    proof (cases "node = leader")
      case True
      then show ?thesis using same parent accepted by simp
    next
      case False
      have old_published: "single_state.has_published_in_current_term old_state node"
        using published False others elections terms
        unfolding single_state.has_published_in_current_term_def active_leader_def by simp
      then have "publications_accepted old_state node = current_published_history old_state node
                 \<or> publications_accepted old_state node = tl (current_published_history old_state node)"
        using publish.IH unfolding single_state.current_published_history_accepted_def by blast
      then show ?thesis using False others accepted by simp
    qed
  qed
next
  case (accept old_state new_state accepting_node publication_history)
  have terms: "current_term_of new_state = current_term_of old_state"
    and elections: "elections_won new_state = elections_won old_state"
    and accepted: "publications_accepted new_state = (publications_accepted old_state)(accepting_node := publication_history)"
    and lph: "\<And>key. last_published_history_of new_state key = last_published_history_of old_state key"
    using accept by simp_all
  show ?case unfolding single_state.current_published_history_accepted_def single_state.has_published_in_current_term_def
      active_leader_def
  proof (intro allI impI)
    fix node
    assume published: "elections_won new_state (node, current_term_of new_state node) \<noteq> None
                       \<and> term_of_tip_of (current_published_history new_state node) = current_term_of new_state node"
    have old_published: "single_state.has_published_in_current_term old_state node"
      using published terms elections lph
      unfolding single_state.has_published_in_current_term_def active_leader_def by simp
    show "publications_accepted new_state node = current_published_history new_state node
          \<or> publications_accepted new_state node = tl (current_published_history new_state node)"
    proof (cases "node = accepting_node")
      case True
      then have "publication_history = current_published_history old_state node"
        using accept accept.IH old_published by (metis single_state.accept_at_current_published_history)
      then show ?thesis using True accepted lph terms by simp
    next
      case False
      from old_published accept.IH
      have "publications_accepted old_state node = current_published_history old_state node
            \<or> publications_accepted old_state node = tl (current_published_history old_state node)"
        unfolding single_state.current_published_history_accepted_def by blast
      then show ?thesis using False accepted lph terms by simp
    qed
  qed
qed (auto simp: single_state.current_published_history_accepted_def single_state.has_published_in_current_term_def
            active_leader_def)

lemma current_published_history_ok_invariant:
  assumes "abstract_reachable current_state"
  shows "current_published_history_ok"
  unfolding current_published_history_ok_def
  using elections_term_bounded_invariant[OF assms] current_published_history_published_invariant[OF assms]
    current_published_history_accepted_invariant[OF assms] by blast

theorem first_commit_quorums_agree:
  assumes reach: "abstract_reachable current_state"
  assumes effective: "effective_config
                          (publications_committed current_state)
                          publication_history
                          (last_committed_configuration_of current_state candidate)"
  assumes uncommitted: "publication_history \<notin> publications_committed current_state"
  shows "acknowledged_by_joint_quorum current_state publication_history \<longleftrightarrow>
    (\<exists>voters. quorum (last_committed_configuration_of current_state candidate) voters
              \<and> quorum (config_of_tip_of publication_history) voters
              \<and> (\<forall>node\<in>voters. (node,publication_history) \<in> publish_responses_sent current_state))"
proof -
  from effective have "last_committed_configuration_of current_state candidate = previous_config_of_tip_of publication_history"
    using uncommitted unfolding effective_config_def by simp
  then show ?thesis unfolding acknowledged_by_joint_quorum_def by simp
qed

end

end
