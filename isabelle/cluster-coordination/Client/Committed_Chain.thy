theory Committed_Chain
  imports "../Abstract/Commit_Safety"
begin

section \<open>The sequence of register states\<close>

text \<open>
  A client of the service sees a register that is updated by publishing: an update is applied to the history that the
  leader has accepted, and it takes effect once some history that extends it has been committed. Every update goes
  through a publication and a commit, so there is no way for an update to take effect that does not appear in the
  committed histories.

  A history is \<open>effectively_committed\<close> in a state if it is the initial (empty) history or an ancestor of a committed
  history. A history that was published but never committed is still effectively committed if a later committed
  history was published on top of it, because the update that produced that later history was computed from it.
  The register states are the effectively committed histories. They form a single chain, and each one is
  one publication on top of the one before it, which is what makes an update atomic.
\<close>

context abstract_model
begin

definition effectively_committed :: "abstract_state \<Rightarrow> publication_history \<Rightarrow> bool" where
  "effectively_committed abstract_state history \<longleftrightarrow>
    history = [] \<or> (\<exists>committed\<in>publications_committed abstract_state. ancestor_of history committed)"

lemma committed_effectively_committed:
  assumes "history \<in> publications_committed abstract_state"
  shows "effectively_committed abstract_state history"
  using assms unfolding effectively_committed_def by auto

lemma ancestor_effectively_committed:
  assumes "effectively_committed abstract_state later"
  assumes "ancestor_of earlier later"
  shows "effectively_committed abstract_state earlier"
  using assms unfolding effectively_committed_def by (auto elim: suffix_order.order_trans)

lemma parent_effectively_committed:
  assumes "effectively_committed abstract_state (request # parent)"
  shows "effectively_committed abstract_state parent"
  using assms by (rule ancestor_effectively_committed) (simp add: suffix_ConsI)

text \<open>
  A transition never uncommits a history, so a history that is effectively committed stays so.
\<close>

lemma transition_grows_committed:
  assumes "transition abstract_state next_abstract_state"
  shows "publications_committed abstract_state \<subseteq> publications_committed next_abstract_state"
  using assms by (cases rule: transition.cases) auto

lemma effectively_committed_stable:
  assumes "transition abstract_state next_abstract_state"
  assumes "effectively_committed abstract_state history"
  shows "effectively_committed next_abstract_state history"
  using assms transition_grows_committed unfolding effectively_committed_def by blast

end

context single_state
begin

text \<open>
  Any two register states are comparable, so there is a single sequence of them.
\<close>

theorem effectively_committed_chain:
  assumes reach: "abstract_reachable current_state"
  assumes first: "effectively_committed current_state first_history"
  assumes second: "effectively_committed current_state second_history"
  shows "ancestor_of first_history second_history \<or> ancestor_of second_history first_history"
proof (cases "first_history = [] \<or> second_history = []")
  case True
  then show ?thesis by auto
next
  case False
  then obtain first_committed second_committed where
    first_commit: "first_committed \<in> publications_committed current_state" "ancestor_of first_history first_committed" and
    second_commit: "second_committed \<in> publications_committed current_state" "ancestor_of second_history second_committed"
    using first second unfolding effectively_committed_def by auto
  from committed_states_form_chain[OF reach first_commit(1) second_commit(1)]
  show ?thesis
  proof
    assume "ancestor_of first_committed second_committed"
    with first_commit(2) have "ancestor_of first_history second_committed" by (auto elim: suffix_order.order_trans)
    from suffix_same_cases[OF this second_commit(2)]
    show ?thesis by auto
  next
    assume "ancestor_of second_committed first_committed"
    with second_commit(2) have "ancestor_of second_history first_committed" by (auto elim: suffix_order.order_trans)
    from suffix_same_cases[OF this first_commit(2)]
    show ?thesis by auto
  qed
qed

end

text \<open>
  There is no register state strictly between a state and the state that was published directly on top of it. This
  says that an update is applied to the state that it was computed from, with no other update applied in between.
\<close>

lemma nothing_between_parent_and_child:
  assumes "ancestor_of between (request # parent)"
  assumes "ancestor_of parent between"
  shows "between = parent \<or> between = request # parent"
proof -
  from assms(1) have "between = request # parent \<or> ancestor_of between parent" by (simp add: suffix_Cons)
  then show ?thesis
  proof
    assume "between = request # parent"
    then show ?thesis by simp
  next
    assume "ancestor_of between parent"
    with assms(2) have "between = parent" by (blast intro: suffix_order.antisym)
    then show ?thesis by simp
  qed
qed

end
