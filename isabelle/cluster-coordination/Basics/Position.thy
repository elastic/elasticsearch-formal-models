theory Position
  imports Quorum "HOL-Library.Product_Lexorder"
begin

section \<open>Positions\<close>

text \<open>
  A position is a term together with a version. It orders published states by how recent they are,
  and in any execution of the protocol it identifies a published state: no two publications have
  the same position (\<open>unique_publication\<close>).
\<close>

record position =
  position_term :: nat
  position_version :: nat

abbreviation position_zero :: position where
  "position_zero \<equiv> \<lparr>position_term = 0, position_version = 0\<rparr>"

text \<open>
  Positions are ordered lexicographically, by term and then by version. A record cannot
  inherit the order of a pair, so the order is defined on every record extension and
  is the lexicographic order on the two fields followed by the extension.
\<close>

instantiation position_ext :: (linorder) linorder
begin

definition less_eq_position_ext :: "'a position_ext \<Rightarrow> 'a position_ext \<Rightarrow> bool" where
  "first \<le> second \<longleftrightarrow> (position_term first, position_version first, position.more first) \<le> (position_term second, position_version second, position.more second)"

definition less_position_ext :: "'a position_ext \<Rightarrow> 'a position_ext \<Rightarrow> bool" where
  "first < second \<longleftrightarrow> (position_term first, position_version first, position.more first) < (position_term second, position_version second, position.more second)"

instance
proof
  fix first second third :: "'a position_ext"
  show "first < second \<longleftrightarrow> first \<le> second \<and> \<not> second \<le> first"
    unfolding less_eq_position_ext_def less_position_ext_def by (simp add: less_le_not_le)
  show "first \<le> first" unfolding less_eq_position_ext_def by simp
  show "first \<le> second \<Longrightarrow> second \<le> third \<Longrightarrow> first \<le> third"
    unfolding less_eq_position_ext_def by (rule order_trans)
  show "first \<le> second \<Longrightarrow> second \<le> first \<Longrightarrow> first = second"
  proof -
    assume "first \<le> second" "second \<le> first"
    then have "(position_term first, position_version first, position.more first) = (position_term second, position_version second, position.more second)"
      unfolding less_eq_position_ext_def by (rule antisym)
    then show "first = second" by (simp add: position.equality)
  qed
  show "first \<le> second \<or> second \<le> first"
    unfolding less_eq_position_ext_def by (rule linear)
qed

end

lemma position_eta[simp]: "\<lparr>
  position_term    = position_term (some_position :: position),
  position_version = position_version some_position
\<rparr> = some_position"
  by (cases some_position) simp

lemma position_le_iff:
  fixes first second :: position
  shows "first \<le> second \<longleftrightarrow> position_term first < position_term second
                          \<or> position_term first = position_term second
                            \<and> position_version first \<le> position_version second"
  unfolding less_eq_position_ext_def by (auto simp: less_eq_prod_def less_prod_def order_le_less)

lemma position_less_iff:
  fixes first second :: position
  shows "first < second \<longleftrightarrow> position_term first < position_term second
                          \<or> position_term first = position_term second
                            \<and> position_version first < position_version second"
  unfolding less_position_ext_def by (auto simp: less_prod_def order_le_less)

lemma position_term_mono: "(position :: position) \<le> other_position \<Longrightarrow> position_term position \<le> position_term other_position"
  by (auto simp: position_le_iff)

lemma position_maximum:
  fixes rank :: "'a \<Rightarrow> 'b::linorder"
  assumes "finite elements" "elements \<noteq> {}"
  obtains selected where "selected \<in> elements" "\<And>other. other \<in> elements \<Longrightarrow> rank other \<le> rank selected"
proof -
  have fin: "finite (image rank elements)" using assms by simp
  have "Max (image rank elements) \<in> image rank elements" using Max_in[OF fin] assms by simp
  then obtain selected where selected: "selected \<in> elements" and eq: "Max (image rank elements) = rank selected" by blast
  show thesis
  proof (rule that[OF selected])
    fix other
    assume "other \<in> elements"
    then have "rank other \<le> Max (image rank elements)" by (intro Max_ge[OF fin]) simp
    then show "rank other \<le> rank selected" by (simp only: eq)
  qed
qed

lemma position_minimum:
  fixes rank :: "'a \<Rightarrow> 'b::linorder"
  assumes "finite elements" "elements \<noteq> {}"
  obtains selected where "selected \<in> elements" "\<And>other. other \<in> elements \<Longrightarrow> rank selected \<le> rank other"
proof -
  have fin: "finite (image rank elements)" using assms by simp
  have "Min (image rank elements) \<in> image rank elements" using Min_in[OF fin] assms by simp
  then obtain selected where selected: "selected \<in> elements" and eq: "Min (image rank elements) = rank selected" by blast
  show thesis
  proof (rule that[OF selected])
    fix other
    assume "other \<in> elements"
    then have "Min (image rank elements) \<le> rank other" by (intro Min_le[OF fin]) simp
    then show "rank selected \<le> rank other" by (simp only: eq)
  qed
qed

end
