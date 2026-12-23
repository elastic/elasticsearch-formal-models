theory Publication
  imports Position "HOL-Library.Sublist"
begin

section \<open>Publications and publication histories\<close>

text \<open>
  A publication is the metadata of a published state, and a publication history is the chain of publications
  that led to a state, newest first. Its tip is its first publication, and the rest of the list is the history
  that the tip was published on top of.
\<close>

record publication =
  publication_position :: position
  publication_owner :: node
  publication_config :: config
  publication_previous_config :: config

type_synonym publication_history = "publication list"

fun at_tip :: "'a \<Rightarrow> (publication \<Rightarrow> 'a) \<Rightarrow> publication_history \<Rightarrow> 'a" where
  "at_tip empty_value project [] = empty_value"
| "at_tip empty_value project (request # requests) = project request"

text \<open>
  \<open>ancestor_of earlier later\<close>: the history \<open>earlier\<close> is \<open>later\<close> or one of its ancestors. A history is built by
  publishing on top of its parent, so its ancestors are the histories that it was published on top of, and the history
  \<open>later\<close> is \<open>earlier\<close> with more publications on top of it. Since the newest publication comes first in the list,
  \<open>earlier\<close> is a suffix of \<open>later\<close>. It is reflexive, and we use the suffix lemmas of the \<open>Sublist\<close> library for it.
\<close>

abbreviation ancestor_of :: "publication_history \<Rightarrow> publication_history \<Rightarrow> bool" where
  "ancestor_of earlier later \<equiv> suffix earlier later"

abbreviation position_of_tip_of :: "publication_history \<Rightarrow> position" where
  "position_of_tip_of \<equiv> at_tip position_zero
    publication_position"

abbreviation term_of_tip_of :: "publication_history \<Rightarrow> nat" where
  "term_of_tip_of publication_history \<equiv> position_term (position_of_tip_of publication_history)"

abbreviation config_of_tip_of :: "config \<Rightarrow> publication_history \<Rightarrow> config" where
  "config_of_tip_of initial_configuration \<equiv> at_tip initial_configuration publication_config"

abbreviation previous_config_of_tip_of :: "config \<Rightarrow> publication_history \<Rightarrow> config" where
  "previous_config_of_tip_of initial_configuration \<equiv> at_tip initial_configuration publication_previous_config"

abbreviation owner_of_tip_of :: "publication_history \<Rightarrow> node" where
  "owner_of_tip_of \<equiv> at_tip (SOME node. True) publication_owner"

end
