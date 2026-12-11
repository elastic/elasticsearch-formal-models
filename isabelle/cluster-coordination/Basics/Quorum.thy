theory Quorum
  imports Main
begin

section \<open>Nodes and majority quorums\<close>

text \<open>
  Node IDs and the strict-majority relation that underlies every quorum in these theories.
\<close>

typedecl node

text \<open>
  Every value of type \<open>node\<close> is a legal node ID, and there is no bound on their number. A
  configuration whose voting nodes are infinite is never satisfied by any finite set of votes, so
  no election or commit can use one.
\<close>

definition majority :: "node set \<Rightarrow> node set \<Rightarrow> bool" where
  "majority electorate votes \<longleftrightarrow> finite electorate
                               \<and> votes \<subseteq> electorate
                               \<and> card electorate < 2 * card votes"

lemma majority_intersects:
  assumes "majority electorate votes" "majority electorate other_votes"
  shows "\<exists>node\<in>votes. node \<in> other_votes"
proof (rule ccontr)
  assume "\<not> (\<exists>node\<in>votes. node \<in> other_votes)"
  then have disjoint: "votes \<inter> other_votes = {}" by blast
  from assms have "finite votes" "finite other_votes" "votes \<union> other_votes \<subseteq> electorate" "finite electorate"
    unfolding majority_def by (auto intro: finite_subset)
  then have "card votes + card other_votes \<le> card electorate"
    using card_Un_disjoint[OF \<open>finite votes\<close> \<open>finite other_votes\<close> disjoint]
    by (metis card_mono)
  with assms show False unfolding majority_def by linarith
qed

datatype configuration_element
  = ConfigNode node
  | StaleConfigurationMarker

type_synonym config = "configuration_element set"

text \<open>
  A configuration is the set of nodes whose votes count. A set of votes is a quorum of a
  configuration if it contains a majority of the configuration's nodes.
\<close>

definition voting_nodes_of :: "config \<Rightarrow> node set" where
  "voting_nodes_of config \<equiv> {node. ConfigNode node \<in> config}"

definition quorum :: "config \<Rightarrow> node set \<Rightarrow> bool" where
  "quorum configuration votes \<longleftrightarrow> majority (voting_nodes_of configuration) ((voting_nodes_of configuration) \<inter> votes)"

lemma quorum_intersects:
  assumes "quorum configuration votes" "quorum configuration other_votes"
  obtains node where "node \<in> votes" "node \<in> other_votes"
  using majority_intersects assms unfolding quorum_def by blast

end
