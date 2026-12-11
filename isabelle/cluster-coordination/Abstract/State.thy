theory State
  imports "../Basics/Publication" "HOL-Library.Sublist"
begin

section \<open>The abstract state and its transitions\<close>

text \<open>
  An abstract, history-based model of the coordination protocol, from which the
  safety properties are proved. It is not a transcription of any Java class: it
  is the target that the Java transcription of \<open>Model\<close> refines. Its state corresponds to the
  concrete protocol as follows.

  Conventions used throughout these theories:
  \<^item> \<open>node\<close>: a node ID. Where a field is indexed by a node, it is that node's own state (for
    example \<open>current_term_of node\<close> is the term of \<open>node\<close>). In a tuple, the position of the node
    says whether it is the sender or the receiver, as described for each field below.
  \<^item> \<open>term\<close> (a \<open>nat\<close>): an election term. It is the term of a node's current state, of a join,
    of an election, or of a publication.
  \<^item> \<open>version\<close> (a \<open>nat\<close>): the version of a publication within its term, chosen by the leader in
    \<open>publish\<close>. A \<open>position\<close> is a term and a version, ordered by term and then by version.
  \<^item> \<open>publication_history\<close>: a chain of publications, newest first. Its tip is its first publication,
    so \<open>position_of_tip_of\<close>, \<open>term_of_tip_of\<close> and \<open>owner_of_tip_of\<close> describe the tip, and the owner is the
    leader that published it.

  The fields of \<open>abstract_state\<close>:
  \<^item> \<open>current_term_of node\<close>: the current term of node \<open>node\<close> (\<open>CoordinationState.getCurrentTerm\<close>).
  \<^item> \<open>joins_sent (voter, candidate, term, position)\<close>: \<open>voter\<close> sent a \<open>Join\<close> to \<open>candidate\<close> for \<open>term\<close>,
    carrying \<open>voter\<close>'s last accepted position (the tip of its accepted history).
  \<^item> \<open>elections_won (candidate, term)\<close>: the election that \<open>candidate\<close> won in \<open>term\<close>, if any. Its
    \<open>election_votes\<close> are the voters whose joins formed the quorum, \<open>election_last_accepted_history\<close> is
    the history \<open>candidate\<close> had accepted when it won, and \<open>election_committed_configuration\<close> is its last
    committed configuration then.
  \<^item> \<open>publications_sent\<close>: every publication history that has been published, by its owner.
  \<^item> \<open>publications_accepted node\<close>: the publication history that node \<open>node\<close> has accepted
    (\<open>durable_history\<close>).
  \<^item> \<open>last_committed_configuration_of node\<close>: the last configuration committed by node \<open>node\<close>.
  \<^item> \<open>publish_responses_sent (node, publication_history)\<close>: node \<open>node\<close> sent a \<open>PublishResponse\<close> acknowledging history \<open>publication_history\<close>.
  \<^item> \<open>publications_committed\<close>: the histories with a quorum of acknowledgements, for which a commit may be
    sent (\<open>ApplyCommitRequest\<close>).

  The history that a leader is extending in a term is not a field of the state; it is computed by
  \<open>last_published_history_of\<close>, defined below.

  The actions of \<open>transition\<close>, with the node that performs each one:
  \<^item> \<open>start_join\<close>: \<open>voter\<close> raises its term to \<open>new_term\<close> and sends a join to \<open>candidate\<close>.
  \<^item> \<open>win_election\<close>: \<open>candidate\<close> wins its current term, which must have started, with a quorum of
    \<open>voters\<close>.
  \<^item> \<open>publish\<close>: \<open>leader\<close> publishes a new history at its current term and \<open>version\<close>, with configuration
    \<open>new_config\<close>. The cluster state that is published is not modelled, only its voting configuration. A
    \<^emph>\<open>configuration change\<close> is a publication whose \<open>new_config\<close> differs from the configuration at the tip
    of the leader's accepted history. It is allowed only if that configuration has been committed, so
    there is never more than one uncommitted configuration change in a history. A publication that keeps
    the configuration of the tip is not a configuration change, however much of the cluster state it
    alters, and is allowed even while an earlier configuration change is still being committed.
  \<^item> \<open>accept\<close>: \<open>node\<close> accepts \<open>publication_history\<close> and sends a publish response for it.
  \<^item> \<open>commit\<close>: \<open>leader\<close> commits \<open>publication_history\<close> once a joint quorum has acknowledged it.
  \<^item> \<open>apply_commit\<close>: \<open>node\<close> applies a commit of its accepted history.

  The abstract model is split over four theories. This one defines the state and the \<open>transition\<close> relation, which
  define the reachable states, and an induction principle for them (\<open>abstract_reachable_induct_steps\<close>). \<open>Invariants\<close>
  defines the invariants, which are named clauses about messages and node state, about published histories, and about elections,
  and shows that each clause holds in every reachable state, next to its definition (the \<open>_invariant\<close> lemmas).
  \<open>Commit_Safety\<close> proves the safety properties that follow (\<open>every_term_safe\<close> and the theorems that follow it).
  \<open>Current_History\<close> proves a further invariant about the history that a leader is extending
  (\<open>current_published_history_ok\<close>), from which \<open>first_commit_quorums_agree\<close> follows.
\<close>

record election =
  election_votes :: "node set"
  election_last_accepted_history :: publication_history
  election_committed_configuration :: config

record abstract_state =
  current_term_of :: "node \<Rightarrow> nat"
  joins_sent :: "(node \<times> node \<times> nat \<times> position) set"
  elections_won :: "(node \<times> nat) \<Rightarrow> election option"
  publications_sent :: "publication_history set"
  publications_accepted :: "node \<Rightarrow> publication_history"
  last_committed_configuration_of :: "node \<Rightarrow> config"
  publish_responses_sent :: "(node \<times> publication_history) set"
  publications_committed :: "publication_history set"

locale abstract_model =
  fixes initial_configuration :: config
begin

abbreviation config_of_tip_of :: "publication_history \<Rightarrow> config" where
  "config_of_tip_of \<equiv> at_tip initial_configuration publication_config"

abbreviation previous_config_of_tip_of :: "publication_history \<Rightarrow> config" where
  "previous_config_of_tip_of \<equiv> at_tip initial_configuration publication_previous_config"

text \<open>
  \<open>published_by abstract_state leader term\<close> is the set of histories in \<open>publications_sent\<close> whose tip was published by
  \<open>leader\<close> in \<open>term\<close>.

  \<open>last_published_history_of abstract_state (leader, term)\<close> is the history that \<open>leader\<close> is extending in \<open>term\<close>,
  computed from \<open>elections_won\<close> and \<open>publications_sent\<close>. It is the greatest history that \<open>leader\<close> has
  published in \<open>term\<close> (greatest under \<open>ancestor_of\<close>: \<open>published_chain\<close> ensures these histories form a chain), or,
  if it has published none, the accepted history recorded in the election that \<open>leader\<close> won in \<open>term\<close>.
  If \<open>leader\<close> did not win \<open>term\<close> the value is unspecified (\<open>undefined\<close>); nothing relies on it.
  A new \<open>publish\<close> extends this history by one publication, so it becomes the new greatest.

  The equations are not used by \<open>simp\<close> (see below): unfold them only where the value is needed.
\<close>

definition published_by :: "abstract_state \<Rightarrow> node \<Rightarrow> nat \<Rightarrow> publication_history set" where
  "published_by abstract_state leader vote_term =
    {publication_history\<in>publications_sent abstract_state. owner_of_tip_of publication_history = leader
     \<and> term_of_tip_of publication_history = vote_term}"

fun last_published_history_of :: "abstract_state \<Rightarrow> node \<times> nat \<Rightarrow> publication_history" where
  "last_published_history_of abstract_state (leader, vote_term) =
    (case elections_won abstract_state (leader, vote_term) of
      None \<Rightarrow> undefined
    | Some election \<Rightarrow>
        if published_by abstract_state leader vote_term = {}
        then election_last_accepted_history election
        else THE greatest. greatest \<in> published_by abstract_state leader vote_term
             \<and> (\<forall>publication_history\<in>published_by abstract_state leader vote_term. ancestor_of publication_history greatest))"

lemma last_published_history_cong_key:
  assumes "elections_won other_state key = elections_won abstract_state key"
  assumes "published_by other_state (fst key) (snd key)
           = published_by abstract_state (fst key) (snd key)"
  shows "last_published_history_of other_state key = last_published_history_of abstract_state key"
proof (cases key)
  case (Pair leader vote_term)
  from assms have won: "elections_won other_state (leader, vote_term) = elections_won abstract_state (leader, vote_term)"
    and sent: "published_by other_state leader vote_term
               = published_by abstract_state leader vote_term"
    by (simp_all add: Pair)
  show ?thesis unfolding Pair last_published_history_of.simps won sent by (rule refl)
qed

lemma last_published_history_cong:
  assumes "elections_won other_state = elections_won abstract_state"
  assumes "publications_sent other_state = publications_sent abstract_state"
  shows "last_published_history_of other_state key = last_published_history_of abstract_state key"
proof (cases key)
  case (Pair leader vote_term)
  have same: "published_by other_state leader vote_term
              = published_by abstract_state leader vote_term"
    unfolding published_by_def using assms(2) by simp
  show ?thesis unfolding Pair last_published_history_of.simps same assms(1) by (rule refl)
qed

text \<open>
  The computed value is only unfolded on purpose. Updates to any other field leave it unchanged.
\<close>

declare last_published_history_of.simps [simp del]

lemma last_published_history_of_update_current_term_of[simp]:
  "last_published_history_of (abstract_state\<lparr>current_term_of := field_value\<rparr>) key = last_published_history_of abstract_state key"
  by (rule last_published_history_cong) simp_all

lemma last_published_history_of_update_joins_sent[simp]:
  "last_published_history_of (abstract_state\<lparr>joins_sent := field_value\<rparr>) key = last_published_history_of abstract_state key"
  by (rule last_published_history_cong) simp_all

lemma last_published_history_of_update_publications_accepted[simp]:
  "last_published_history_of (abstract_state\<lparr>publications_accepted := field_value\<rparr>) key = last_published_history_of abstract_state key"
  by (rule last_published_history_cong) simp_all

lemma last_published_history_of_update_last_committed_configuration_of[simp]:
  "last_published_history_of (abstract_state\<lparr>last_committed_configuration_of := field_value\<rparr>) key = last_published_history_of abstract_state key"
  by (rule last_published_history_cong) simp_all

lemma last_published_history_of_update_publish_responses_sent[simp]:
  "last_published_history_of (abstract_state\<lparr>publish_responses_sent := field_value\<rparr>) key = last_published_history_of abstract_state key"
  by (rule last_published_history_cong) simp_all

lemma last_published_history_of_update_publications_committed[simp]:
  "last_published_history_of (abstract_state\<lparr>publications_committed := field_value\<rparr>) key = last_published_history_of abstract_state key"
  by (rule last_published_history_cong) simp_all

text \<open>
  \<open>fresh_votes abstract_state candidate term publication_history voters\<close> is the stronger condition that each of those joins carried a
  position no later than the tip of \<open>publication_history\<close>. A voter's join position is the tip of what it had accepted when
  it voted (see \<open>join_position_covers_responses\<close>), so \<open>publication_history\<close> is at least as recent as anything those voters had accepted. This is
  what lets a leader at \<open>term\<close> base its history on \<open>publication_history\<close> without losing anything committed by a quorum
  that intersects \<open>voters\<close>. It is required of the election's accepted history (\<open>win_election\<close>) and of the history
  each \<open>publish\<close> extends.
\<close>

definition fresh_votes ::
  "abstract_state \<Rightarrow> node \<Rightarrow> nat \<Rightarrow> publication_history \<Rightarrow> node set \<Rightarrow> bool" where
  "fresh_votes abstract_state candidate term publication_history voters \<longleftrightarrow>
    (\<forall>voter\<in>voters. \<exists>position\<le>position_of_tip_of publication_history. (voter, candidate, term, position) \<in> joins_sent abstract_state)"

text \<open>
  \<open>active_leader abstract_state node\<close>: \<open>node\<close> has won the election for its current term. The abstract model does not
  record restarts. A node that restarts after winning loses its election in the implementation, but
  it stays an active leader here, so everything that is claimed of active leaders must hold of it
  too. This is why \<open>apply_commit\<close> is not restricted for leaders, and why the configuration that a
  leader has committed is related to its current published history only in the refinement.
\<close>

definition active_leader :: "abstract_state \<Rightarrow> node \<Rightarrow> bool" where
  "active_leader abstract_state node \<longleftrightarrow>
    elections_won abstract_state (node, current_term_of abstract_state node) \<noteq> None"

text \<open>
  \<open>acknowledged_by_joint_quorum abstract_state publication_history\<close>: a single set of nodes that is a quorum of both the configuration
  that \<open>publication_history\<close>'s tip was published against (\<open>previous_config_of_tip_of\<close>) and the configuration it proposes
  (\<open>config_of_tip_of\<close>) has sent a publish response for \<open>publication_history\<close>. This is what must hold for \<open>publication_history\<close> to be
  committed.
\<close>

definition acknowledged_by_joint_quorum :: "abstract_state \<Rightarrow> publication_history \<Rightarrow> bool" where
  "acknowledged_by_joint_quorum abstract_state publication_history \<longleftrightarrow>
    (\<exists>voters. quorum (previous_config_of_tip_of publication_history) voters
              \<and> quorum (config_of_tip_of publication_history) voters
              \<and> (\<forall>voter\<in>voters. (voter, publication_history) \<in> publish_responses_sent abstract_state))"

text \<open>
  The guard of \<open>publish\<close> that mentions the last committed configuration only restricts configuration
  changes (a \<open>new_config\<close> that differs from the configuration at the tip of the accepted history); a
  publication that keeps the same configuration is not restricted by it.

  The carried configuration is the committed configuration in the publish request.
  A first quorum commit uses that configuration and the publication's new configuration.
  Once a commit is recorded, subsequent commit notifications can replay it.
  Elections and quorum commits are recorded atomically. The join certificate used for
  a proposal may include further votes since election.
\<close>

inductive transition :: "abstract_state \<Rightarrow> abstract_state \<Rightarrow> bool" where
  start_join: "\<lbrakk>
      current_term_of abstract_state voter < new_term
    \<rbrakk> \<Longrightarrow>
    transition 
        abstract_state
        (abstract_state\<lparr>
          current_term_of := (current_term_of abstract_state)(voter := new_term),
          joins_sent      := insert (voter, candidate, new_term, position_of_tip_of (publications_accepted abstract_state voter))
                 (joins_sent abstract_state)
        \<rparr>)"
| win_election: "\<lbrakk>
      0 < current_term_of abstract_state candidate;
      elections_won abstract_state (candidate, current_term_of abstract_state candidate) = None;
      quorum (last_committed_configuration_of abstract_state candidate) voters;
      quorum (config_of_tip_of (publications_accepted abstract_state candidate)) voters;
      fresh_votes
          abstract_state
          candidate
          (current_term_of abstract_state candidate)
          (publications_accepted abstract_state candidate)
          voters
    \<rbrakk> \<Longrightarrow>
    transition abstract_state (abstract_state\<lparr>
      elections_won     := (elections_won abstract_state)((candidate, current_term_of abstract_state candidate) :=
        Some \<lparr>
          election_votes                   = voters,
          election_last_accepted_history   = publications_accepted abstract_state candidate,
          election_committed_configuration = last_committed_configuration_of abstract_state candidate
        \<rparr>)
    \<rparr>)"
| publish: "\<lbrakk>
      active_leader abstract_state leader;
      last_published_history_of abstract_state (leader, current_term_of abstract_state leader) = publications_accepted abstract_state leader;
      position_version (position_of_tip_of (publications_accepted abstract_state leader)) < version;
      new_config \<noteq> config_of_tip_of (publications_accepted abstract_state leader) \<longrightarrow>
        last_committed_configuration_of abstract_state leader = config_of_tip_of (publications_accepted abstract_state leader);
      quorum new_config voters;
      fresh_votes
          abstract_state
          leader
          (current_term_of abstract_state leader)
          (publications_accepted abstract_state leader)
          voters;
      new_publication_history = \<lparr>
        publication_position        = \<lparr>
          position_term    = current_term_of abstract_state leader,
          position_version = version
        \<rparr>,
        publication_owner           = leader,
        publication_config          = new_config,
        publication_previous_config = last_committed_configuration_of abstract_state leader
      \<rparr> # publications_accepted abstract_state leader
    \<rbrakk> \<Longrightarrow>
    transition 
        abstract_state
        (abstract_state\<lparr>
          publications_sent := insert new_publication_history (publications_sent abstract_state)
        \<rparr>)"
| accept: "\<lbrakk>
      publication_history \<in> publications_sent abstract_state;
      term_of_tip_of publication_history = current_term_of abstract_state node;
      position_of_tip_of (publications_accepted abstract_state node) < position_of_tip_of publication_history
    \<rbrakk> \<Longrightarrow>
    transition 
        abstract_state
        (abstract_state\<lparr>
          publications_accepted           := (publications_accepted abstract_state)(node := publication_history),
          last_committed_configuration_of := (last_committed_configuration_of abstract_state)(node := previous_config_of_tip_of publication_history),
          publish_responses_sent          := insert (node, publication_history) (publish_responses_sent abstract_state)
        \<rparr>)"
| commit: "\<lbrakk>
      active_leader abstract_state leader;
      publication_history = last_published_history_of abstract_state (leader, current_term_of abstract_state leader);
      publication_history \<in> publications_sent abstract_state;
      term_of_tip_of publication_history = current_term_of abstract_state leader;
      owner_of_tip_of publication_history = leader;
      acknowledged_by_joint_quorum abstract_state publication_history
    \<rbrakk> \<Longrightarrow>
    transition 
        abstract_state
        (abstract_state\<lparr>publications_committed := insert publication_history (publications_committed abstract_state)\<rparr>)"
| apply_commit: "\<lbrakk>
      publications_accepted abstract_state node \<in> publications_committed abstract_state;
      term_of_tip_of (publications_accepted abstract_state node) = current_term_of abstract_state node
    \<rbrakk> \<Longrightarrow>
    transition 
      abstract_state
      (abstract_state\<lparr>last_committed_configuration_of := (last_committed_configuration_of abstract_state)
        (node := config_of_tip_of (publications_accepted abstract_state node))\<rparr>)"

definition bootstrapped :: "abstract_state" where
  "bootstrapped = \<lparr>
    current_term_of                 = (\<lambda>_. 0),
    joins_sent                      = {},
    elections_won                   = (\<lambda>_. None),
    publications_sent               = {},
    publications_accepted           = (\<lambda>_. []),
    last_committed_configuration_of = (\<lambda>_. initial_configuration),
    publish_responses_sent          = {},
    publications_committed          = {}
  \<rparr>"

text \<open>
  The fields of the bootstrapped state, for proofs about states that are reachable.
\<close>

lemma bootstrapped_current_term_of [simp]: "current_term_of bootstrapped = (\<lambda>_. 0)"
  by (simp add: bootstrapped_def)

lemma bootstrapped_joins_sent [simp]: "joins_sent bootstrapped = {}"
  by (simp add: bootstrapped_def)

lemma bootstrapped_elections_won [simp]: "elections_won bootstrapped = (\<lambda>_. None)"
  by (simp add: bootstrapped_def)

lemma bootstrapped_publications_sent [simp]: "publications_sent bootstrapped = {}"
  by (simp add: bootstrapped_def)

lemma bootstrapped_publications_accepted [simp]: "publications_accepted bootstrapped = (\<lambda>_. [])"
  by (simp add: bootstrapped_def)

lemma bootstrapped_last_committed_configuration_of [simp]:
  "last_committed_configuration_of bootstrapped = (\<lambda>_. initial_configuration)"
  by (simp add: bootstrapped_def)

lemma bootstrapped_publish_responses_sent [simp]: "publish_responses_sent bootstrapped = {}"
  by (simp add: bootstrapped_def)

lemma bootstrapped_publications_committed [simp]: "publications_committed bootstrapped = {}"
  by (simp add: bootstrapped_def)

inductive abstract_reachable :: "abstract_state \<Rightarrow> bool" where
  boot: "initial_configuration \<noteq> {} \<Longrightarrow> abstract_reachable bootstrapped"
| advance: "abstract_reachable abstract_state \<Longrightarrow> transition 
                                                                         abstract_state
                                                                         next_abstract \<Longrightarrow>
    abstract_reachable next_abstract"

lemma abstract_reachable_nonempty: "abstract_reachable abstract_state \<Longrightarrow> initial_configuration \<noteq> {}"
  by (induction rule: abstract_reachable.induct) auto

subsection \<open>Induction over the steps of a reachable state\<close>

text \<open>
  The induction principle for \<open>abstract_reachable\<close> that splits into the base case and one case for each kind of
  transition, so a proof by induction does not have to do a case analysis of \<open>transition\<close> itself. A step case has the
  state before the step (\<open>old_state\<close>), which is reachable and has the property, the guard of the transition, and the
  state after the step (\<open>new_state\<close>), given by the update that the transition makes, which is also reachable. These
  are the premises of the rules of \<open>transition\<close>. The base case likewise has that \<open>bootstrapped\<close> is reachable, so a
  proof about a clause that needs another clause can use that clause of the new state as well as of the old.
\<close>

lemma abstract_reachable_induct_steps
  [consumes 1, case_names boot start_join win_election publish accept commit apply_commit]:
  assumes reachable: "abstract_reachable state"
  assumes on_boot: "\<lbrakk>initial_configuration \<noteq> {}; abstract_reachable bootstrapped\<rbrakk> \<Longrightarrow> P bootstrapped"
  assumes on_start_join: "\<And>old_state new_state node candidate vote_term.
    \<lbrakk>abstract_reachable old_state;
     abstract_reachable new_state;
     P old_state;
     current_term_of old_state node < vote_term;
     new_state = old_state\<lparr>
       current_term_of := (current_term_of old_state)(node := vote_term),
       joins_sent      := insert
                            (node, candidate, vote_term, position_of_tip_of (publications_accepted old_state node))
                            (joins_sent old_state)
     \<rparr>\<rbrakk> \<Longrightarrow> P new_state"
  assumes on_win_election: "\<And>old_state new_state candidate voters.
    \<lbrakk>abstract_reachable old_state;
     abstract_reachable new_state;
     P old_state;
     0 < current_term_of old_state candidate;
     elections_won old_state (candidate, current_term_of old_state candidate) = None;
     quorum (last_committed_configuration_of old_state candidate) voters;
     quorum (config_of_tip_of (publications_accepted old_state candidate)) voters;
     fresh_votes
         old_state
         candidate
         (current_term_of old_state candidate)
         (publications_accepted old_state candidate)
         voters;
     new_state = old_state\<lparr>
       elections_won := (elections_won old_state)((candidate, current_term_of old_state candidate) :=
         Some \<lparr>
           election_votes                   = voters,
           election_last_accepted_history   = publications_accepted old_state candidate,
           election_committed_configuration = last_committed_configuration_of old_state candidate
         \<rparr>)
     \<rparr>\<rbrakk> \<Longrightarrow> P new_state"
  assumes on_publish: "\<And>old_state new_state leader version new_config voters new_publication_history.
    \<lbrakk>abstract_reachable old_state;
     abstract_reachable new_state;
     P old_state;
     active_leader old_state leader;
     last_published_history_of old_state (leader, current_term_of old_state leader) = publications_accepted old_state leader;
     position_version (position_of_tip_of (publications_accepted old_state leader)) < version;
     new_config \<noteq> config_of_tip_of (publications_accepted old_state leader) \<longrightarrow>
       last_committed_configuration_of old_state leader = config_of_tip_of (publications_accepted old_state leader);
     quorum new_config voters;
     fresh_votes
         old_state
         leader
         (current_term_of old_state leader)
         (publications_accepted old_state leader)
         voters;
     new_publication_history = \<lparr>
       publication_position        = \<lparr>
         position_term    = current_term_of old_state leader,
         position_version = version
       \<rparr>,
       publication_owner           = leader,
       publication_config          = new_config,
       publication_previous_config = last_committed_configuration_of old_state leader
     \<rparr> # publications_accepted old_state leader;
     new_state = old_state\<lparr>publications_sent := insert new_publication_history (publications_sent old_state)\<rparr>\<rbrakk>
    \<Longrightarrow> P new_state"
  assumes on_accept: "\<And>old_state new_state node publication_history.
    \<lbrakk>abstract_reachable old_state;
     abstract_reachable new_state;
     P old_state;
     publication_history \<in> publications_sent old_state;
     term_of_tip_of publication_history = current_term_of old_state node;
     position_of_tip_of (publications_accepted old_state node) < position_of_tip_of publication_history;
     new_state = old_state\<lparr>
       publications_accepted           := (publications_accepted old_state)(node := publication_history),
       last_committed_configuration_of := (last_committed_configuration_of old_state)
                                            (node := previous_config_of_tip_of publication_history),
       publish_responses_sent          := insert (node, publication_history) (publish_responses_sent old_state)
     \<rparr>\<rbrakk> \<Longrightarrow> P new_state"
  assumes on_commit: "\<And>old_state new_state leader publication_history.
    \<lbrakk>abstract_reachable old_state;
     abstract_reachable new_state;
     P old_state;
     active_leader old_state leader;
     publication_history = last_published_history_of old_state (leader, current_term_of old_state leader);
     publication_history \<in> publications_sent old_state;
     term_of_tip_of publication_history = current_term_of old_state leader;
     owner_of_tip_of publication_history = leader;
     acknowledged_by_joint_quorum old_state publication_history;
     new_state = old_state\<lparr>publications_committed := insert publication_history (publications_committed old_state)\<rparr>\<rbrakk>
    \<Longrightarrow> P new_state"
  assumes on_apply_commit: "\<And>old_state new_state node.
    \<lbrakk>abstract_reachable old_state;
     abstract_reachable new_state;
     P old_state;
     publications_accepted old_state node \<in> publications_committed old_state;
     term_of_tip_of (publications_accepted old_state node) = current_term_of old_state node;
     new_state = old_state\<lparr>
       last_committed_configuration_of := (last_committed_configuration_of old_state)
         (node := config_of_tip_of (publications_accepted old_state node))
     \<rparr>\<rbrakk> \<Longrightarrow> P new_state"
  shows "P state"
  using reachable
proof (induction rule: abstract_reachable.induct)
  case boot with on_boot abstract_reachable.boot show ?case by blast
next
  case (advance old_state new_state)
  hence new_reachable: "abstract_reachable new_state" by (blast intro: abstract_reachable.advance)
  from `transition old_state new_state` advance new_reachable on_start_join on_win_election on_publish on_accept on_commit on_apply_commit
  show ?case
    by (cases rule: transition.cases) metis+
qed

end

declare abstract_model.last_published_history_of_update_current_term_of [simp]
declare abstract_model.last_published_history_of_update_joins_sent [simp]
declare abstract_model.last_published_history_of_update_publications_accepted [simp]
declare abstract_model.last_published_history_of_update_last_committed_configuration_of [simp]
declare abstract_model.last_published_history_of_update_publish_responses_sent [simp]
declare abstract_model.last_published_history_of_update_publications_committed [simp]

text \<open>
  Most of what follows is about a single abstract state, which this locale fixes as \<open>current_state\<close> so that it need not be
  passed to every definition and lemma.
\<close>

locale single_state = abstract_model +
  fixes current_state :: abstract_state

end
