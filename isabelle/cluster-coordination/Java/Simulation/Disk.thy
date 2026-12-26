theory Disk
  imports "../Link"
begin

section \<open>Catching up an abstract node\<close>

text \<open>
  The abstract node of a node that is not master-eligible is frozen while the node is master-ineligible, whatever
  the node commits or writes to disk, because nobody counts the votes of such a node. The node might recover any
  state in its set of recoverable disk states. When the node restarts as master-eligible, it votes from the state
  that it chose, so the abstract node must catch up: it takes up to three transitions of the abstract
  model, because the term on disk may be ahead of the term of the position on disk. If the node
  accepted a publication and then joined a later term, a disk state can hold the later term together with the
  earlier position. The abstract model cannot accept a publication of an earlier term, so it
  accepts the publication first, in the earlier term, and then joins the later term. Nothing outside
  the node can see the order of those steps.

  \<open>advance_term\<close> is a join that raises the term of the node, if it has to. \<open>accept_publication\<close> is
  the acceptance of a publication that was sent.
\<close>

definition advance_term :: "abstract_state \<Rightarrow> node \<Rightarrow> nat \<Rightarrow> abstract_state" where
  "advance_term abstract_state node new_term =
    (if current_term_of abstract_state node < new_term
     then abstract_state\<lparr>
       current_term_of := (current_term_of abstract_state)(node := new_term),
       joins_sent      := insert (node, node, new_term, position_of_tip_of (publications_accepted abstract_state node))
                                 (joins_sent abstract_state)
     \<rparr>
     else abstract_state)"

definition accept_publication ::
  "config \<Rightarrow> abstract_state \<Rightarrow> node \<Rightarrow> publication_history \<Rightarrow> abstract_state" where
  "accept_publication initial_configuration abstract_state node publication_history =
    abstract_state\<lparr>
      publications_accepted           := (publications_accepted abstract_state)(node := publication_history),
      last_committed_configuration_of := (last_committed_configuration_of abstract_state)
                                           (node := previous_config_of_tip_of initial_configuration publication_history),
      publish_responses_sent          := insert (node, publication_history) (publish_responses_sent abstract_state)
    \<rparr>"

lemma advance_term_steps:
  "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state (advance_term
                                                                     abstract_state
                                                                     node
                                                                     new_term)"
proof (cases "current_term_of abstract_state node < new_term")
  case True
  have step: "abstract_model.transition
                  initial_configuration
                  abstract_state
                  (abstract_state\<lparr>
                    current_term_of := (current_term_of abstract_state)(node := new_term),
                    joins_sent      := insert (node, node, new_term, position_of_tip_of (publications_accepted abstract_state node))
                                              (joins_sent abstract_state)
                  \<rparr>)"
    by (rule abstract_model.transition.start_join[OF True])
  have "silent_transition
            initial_configuration
            abstract_state
            (advance_term abstract_state node new_term)"
    using step True by (simp add: silent_transition_def advance_term_def)
  then show ?thesis by (rule r_into_rtranclp)
next
  case False
  then show ?thesis by (simp add: advance_term_def)
qed

lemma advance_term_fields:
  "current_term_of (advance_term abstract_state node new_term) node = max (current_term_of abstract_state node) new_term"
  "other_node \<noteq> node \<Longrightarrow>
    current_term_of (advance_term abstract_state node new_term) other_node = current_term_of abstract_state other_node"
  "publications_accepted (advance_term abstract_state node new_term) = publications_accepted abstract_state"
  "publications_sent (advance_term abstract_state node new_term) = publications_sent abstract_state"
  "publications_committed (advance_term abstract_state node new_term) = publications_committed abstract_state"
  "last_committed_configuration_of (advance_term abstract_state node new_term) = last_committed_configuration_of abstract_state"
  "elections_won (advance_term abstract_state node new_term) = elections_won abstract_state"
  by (simp_all add: advance_term_def max_def)

lemma accept_publication_step:
  assumes "publication_history \<in> publications_sent abstract_state"
    "term_of_tip_of publication_history = current_term_of abstract_state node"
    "position_of_tip_of (publications_accepted abstract_state node) < position_of_tip_of publication_history"
  shows "silent_transition
             initial_configuration
             abstract_state
             (accept_publication initial_configuration abstract_state node publication_history)"
  unfolding silent_transition_def accept_publication_def
  using abstract_model.transition.accept[OF assms] by simp

lemma accept_publication_fields:
  "publications_accepted (accept_publication
                              initial_configuration
                              abstract_state
                              node
                              publication_history) node
   =
    publication_history"
  "other_node \<noteq> node \<Longrightarrow>
    publications_accepted (accept_publication
                               initial_configuration
                               abstract_state
                               node
                               publication_history) other_node
    =
     publications_accepted abstract_state other_node"
  "other_node \<noteq> node \<Longrightarrow>
    last_committed_configuration_of (accept_publication
                                         initial_configuration
                                         abstract_state
                                         node
                                         publication_history) other_node
    =
     last_committed_configuration_of abstract_state other_node"
  "current_term_of (accept_publication initial_configuration abstract_state node publication_history) = current_term_of abstract_state"
  "publications_sent (accept_publication
                          initial_configuration
                          abstract_state
                          node
                          publication_history)
   =
    publications_sent abstract_state"
  "elections_won (accept_publication initial_configuration abstract_state node publication_history) = elections_won abstract_state"
  by (simp_all add: accept_publication_def)

lemma node_frame_trans:
  "node_frame first second node \<Longrightarrow> node_frame second third node \<Longrightarrow> node_frame first third node"
  unfolding node_frame_def by metis

lemma grows_trans: "grows first second \<Longrightarrow> grows second third \<Longrightarrow> grows first third"
  unfolding grows_def by blast

lemma node_frame_advance_term:
  "other_node \<noteq> node \<Longrightarrow> node_frame
                           abstract_state
                           (advance_term abstract_state node new_term)
                           other_node"
  unfolding node_frame_def advance_term_def abstract_model.active_leader_def by (auto split: if_splits)

lemma node_frame_accept_publication:
  "other_node \<noteq> node \<Longrightarrow>
    node_frame
        abstract_state
        (accept_publication initial_configuration abstract_state node publication_history)
        other_node"
  unfolding node_frame_def accept_publication_def abstract_model.active_leader_def by auto


text \<open>
  A disk that the abstract node is linked to is not ahead of the abstract node in any way that matters for
  catching up: it is trivially caught up with it.
\<close>

lemma disk_catch_up_refl:
  assumes reach: "abstract_model.abstract_reachable initial_configuration abstract_state"
    and persisted: "persisted_link
                        initial_configuration
                        abstract_state
                        node
                        (memory_of_disk role disk_node)"
  shows "disk_catch_up initial_configuration abstract_state node disk_node"
proof -
  have term_eq: "disk_term disk_node = current_term_of abstract_state node"
    and tip: "normalized (disk_position disk_node) = position_of_tip_of (publications_accepted abstract_state node)"
    and configs: "disk_configs_ok initial_configuration abstract_state node disk_node"
    using persisted unfolding persisted_link_disk by simp_all
  have "position_term (disk_position disk_node) \<le> disk_term disk_node"
  proof (cases "publications_accepted abstract_state node = []")
    case True
    then show ?thesis using tip by (auto simp: normalized_def split: if_splits)
  next
    case False
    have "position_term (disk_position disk_node) = term_of_tip_of (publications_accepted abstract_state node)"
      using arg_cong[where f = position_term, OF tip] by simp
    then show ?thesis
      using single_state.accepted_term_current[OF single_state.accepted_term_current_invariant[OF reach], of node] term_eq by simp
  qed
  then show ?thesis using term_eq tip configs unfolding disk_catch_up_def by simp
qed

text \<open>
  The abstract state to which a node catches up, from the state that it describes to the state that is on
  its disk. If the position on disk is the abstract node's, then the node only joins a later term, if the
  term on disk is later. Otherwise the position on disk is that of a publication that was sent, and
  the node joins the term of that publication, accepts it, and then joins the term on disk.
\<close>

definition catch_up ::
  "config \<Rightarrow> abstract_state \<Rightarrow> node \<Rightarrow> node_disk_state \<Rightarrow> abstract_state" where
  "catch_up initial_configuration abstract_state node disk_node =
    (if normalized (disk_position disk_node) = position_of_tip_of (publications_accepted abstract_state node)
     then advance_term abstract_state node (disk_term disk_node)
     else advance_term
              (accept_publication
                   initial_configuration
                   (advance_term abstract_state node (position_term (disk_position disk_node)))
                   node
                   (SOME publication_history. publication_history \<in> publications_sent abstract_state
                    \<and> position_of_tip_of publication_history = disk_position disk_node))
              node
              (disk_term disk_node))"

lemma catch_up_correct:
  assumes catch_up: "disk_catch_up initial_configuration abstract_state node disk_node"
  shows "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state
             (catch_up initial_configuration abstract_state node disk_node)
         \<and> grows abstract_state (catch_up initial_configuration abstract_state node disk_node)
         \<and> (\<forall>other_node. other_node \<noteq> node \<longrightarrow>
              node_frame
                  abstract_state
                  (catch_up initial_configuration abstract_state node disk_node)
                  other_node)
         \<and> publications_sent (catch_up initial_configuration abstract_state node disk_node) = publications_sent abstract_state
         \<and> (\<forall>other_role. persisted_link
                             initial_configuration
                             (catch_up initial_configuration abstract_state node disk_node)
                             node
                             (memory_of_disk other_role disk_node))"
proof -
  have term_le: "current_term_of abstract_state node \<le> disk_term disk_node"
    and position_term_le: "position_term (disk_position disk_node) \<le> disk_term disk_node"
    and position_le: "position_of_tip_of (publications_accepted abstract_state node) \<le> normalized (disk_position disk_node)"
    and position_cases: "normalized (disk_position disk_node) = position_of_tip_of (publications_accepted abstract_state node)
                         \<or> ((\<exists>publication_history\<in>publications_sent abstract_state.
                                position_of_tip_of publication_history = disk_position disk_node)
                            \<and> current_term_of abstract_state node \<le> position_term (disk_position disk_node))"
    and stale_if_moved: "normalized (disk_position disk_node) \<noteq> position_of_tip_of (publications_accepted abstract_state node) \<Longrightarrow>
        disk_accepted_configuration disk_node = stale_config
        \<and> disk_committed_configuration disk_node = stale_config"
    and configs: "disk_configs_ok initial_configuration abstract_state node disk_node"
    using catch_up unfolding disk_catch_up_def by blast+
  show ?thesis
  proof (cases "normalized (disk_position disk_node) = position_of_tip_of (publications_accepted abstract_state node)")
    case True
    have next_def: "catch_up initial_configuration abstract_state node disk_node
                    = advance_term abstract_state node (disk_term disk_node)"
      using True by (simp add: catch_up_def)
    have steps: "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state
                   (catch_up initial_configuration abstract_state node disk_node)"
      unfolding next_def by (rule advance_term_steps)
    have frame: "\<And>other_node. other_node \<noteq> node \<Longrightarrow>
      node_frame
          abstract_state
          (catch_up initial_configuration abstract_state node disk_node)
          other_node"
      unfolding next_def by (rule node_frame_advance_term)
    have sent: "publications_sent (catch_up initial_configuration abstract_state node disk_node) = publications_sent abstract_state"
      unfolding next_def by (rule advance_term_fields)
    have accepted: "publications_accepted (catch_up
                                               initial_configuration
                                               abstract_state
                                               node
                                               disk_node)
                    =
                     publications_accepted abstract_state"
      and committed: "last_committed_configuration_of (catch_up
                                                           initial_configuration
                                                           abstract_state
                                                           node
                                                           disk_node)
                      =
                       last_committed_configuration_of abstract_state"
      unfolding next_def by (simp_all add: advance_term_fields)
    have current: "current_term_of (catch_up initial_configuration abstract_state node disk_node) node = disk_term disk_node"
      unfolding next_def using term_le by (simp add: advance_term_fields max_def)
    have configs_next: "disk_configs_ok
                            initial_configuration
                            (catch_up initial_configuration abstract_state node disk_node)
                            node
                            disk_node"
      using configs unfolding disk_configs_ok_def accepted committed .
    have link: "\<And>other_role. persisted_link
                                 initial_configuration
                                 (catch_up initial_configuration abstract_state node disk_node)
                                 node
                                 (memory_of_disk other_role disk_node)"
      using current True accepted configs_next unfolding persisted_link_disk by simp
    show ?thesis using steps silent_transition_grows[OF steps] frame sent link by blast
  next
    case False
    from position_cases False
    have published: "\<exists>publication_history\<in>publications_sent abstract_state.
        position_of_tip_of publication_history = disk_position disk_node"
      and start_le_position_term: "current_term_of abstract_state node \<le> position_term (disk_position disk_node)" by blast+
    let ?publication = "SOME publication_history. publication_history \<in> publications_sent abstract_state
                        \<and> position_of_tip_of publication_history = disk_position disk_node"
    have publication: "?publication \<in> publications_sent abstract_state"
      "position_of_tip_of ?publication = disk_position disk_node"
      using someI_ex[of "\<lambda>publication_history. publication_history \<in> publications_sent abstract_state
                                               \<and> position_of_tip_of publication_history = disk_position disk_node"] published by blast+
    let ?position_term = "position_term (disk_position disk_node)"
    let ?joined = "advance_term abstract_state node ?position_term"
    let ?accepted = "accept_publication initial_configuration ?joined node ?publication"
    have next_def: "catch_up initial_configuration abstract_state node disk_node
                    = advance_term ?accepted node (disk_term disk_node)"
      using False by (simp add: catch_up_def)
    have position_nonzero: "?position_term \<noteq> 0"
    proof
      assume zero: "?position_term = 0"
      then have "normalized (disk_position disk_node) = position_zero" by (simp add: normalized_def)
      with position_le have "position_of_tip_of (publications_accepted abstract_state node) \<le> position_zero" by simp
      then have "position_of_tip_of (publications_accepted abstract_state node) = position_zero"
        by (rule position_le_zero)
      with \<open>normalized (disk_position disk_node) = position_zero\<close> False
      show False by simp
    qed
    then have normalized_eq: "normalized (disk_position disk_node) = disk_position disk_node" by (simp add: normalized_def)
    have joined_term: "current_term_of ?joined node = ?position_term"
      using start_le_position_term by (simp add: advance_term_fields max_def)
    have lt: "position_of_tip_of (publications_accepted ?joined node) < position_of_tip_of ?publication"
      using position_le False publication(2) normalized_eq by (simp add: advance_term_fields)
    have accept_step: "silent_transition initial_configuration ?joined ?accepted"
      by (rule accept_publication_step) (use publication joined_term lt advance_term_fields(4) in \<open>simp_all\<close>)
    have steps: "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state
                   (catch_up initial_configuration abstract_state node disk_node)"
      unfolding next_def
    proof (rule rtranclp_trans[where y = ?accepted])
      show "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state ?accepted"
        by (rule rtranclp_trans[where y = ?joined]) (rule advance_term_steps, rule r_into_rtranclp[of "silent_transition initial_configuration", OF accept_step])
      show "(silent_transition initial_configuration)\<^sup>*\<^sup>* ?accepted (advance_term ?accepted node (disk_term disk_node))"
        by (rule advance_term_steps)
    qed
    have frame: "\<And>other_node. other_node \<noteq> node \<Longrightarrow>
      node_frame
          abstract_state
          (catch_up initial_configuration abstract_state node disk_node)
          other_node"
      unfolding next_def
      by (intro node_frame_trans[OF node_frame_advance_term node_frame_trans[OF node_frame_accept_publication node_frame_advance_term]])
    have sent: "publications_sent (catch_up initial_configuration abstract_state node disk_node) = publications_sent abstract_state"
      unfolding next_def by (simp add: advance_term_fields accept_publication_fields)
    have current: "current_term_of (catch_up initial_configuration abstract_state node disk_node) node = disk_term disk_node"
      unfolding next_def using position_term_le joined_term by (simp add: advance_term_fields accept_publication_fields max_def)
    have accepted: "publications_accepted (catch_up
                                               initial_configuration
                                               abstract_state
                                               node
                                               disk_node) node
                    =
                     ?publication"
      unfolding next_def by (simp add: advance_term_fields accept_publication_fields)
    have link: "\<And>other_role. persisted_link
                                 initial_configuration
                                 (catch_up initial_configuration abstract_state node disk_node)
                                 node
                                 (memory_of_disk other_role disk_node)"
      using disk_configs_ok_stale[OF conjunct1[OF stale_if_moved[OF False]] conjunct2[OF stale_if_moved[OF False]]] current accepted publication(2) normalized_eq
      unfolding persisted_link_disk by simp
    show ?thesis using steps silent_transition_grows[OF steps] frame sent link by blast
  qed
qed

text \<open>
  A node that has not started has a disk that the abstract node has caught up with, and the disk of its
  first restart is the empty disk. The abstract node of a node that has not started is the abstract node of
  the bootstrapped state, which has no history, as the empty disk says.
\<close>

lemma disk_catch_up_unstarted_empty:
  assumes reach: "abstract_model.abstract_reachable initial_configuration abstract_state"
    and unstarted: "disk_catch_up initial_configuration abstract_state node unstarted_disk"
  shows "disk_catch_up initial_configuration abstract_state node empty_disk"
proof -
  from unstarted have term0: "current_term_of abstract_state node = 0"
    and tip_le: "position_of_tip_of (publications_accepted abstract_state node) \<le> position_zero"
    unfolding disk_catch_up_def unstarted_disk_def by (simp_all add: normalized_def)
  have tip0: "position_of_tip_of (publications_accepted abstract_state node) = position_zero"
    by (rule position_le_zero[OF tip_le])
  have empty: "publications_accepted abstract_state node = []"
  proof (rule ccontr)
    assume "publications_accepted abstract_state node \<noteq> []"
    then have "publications_accepted abstract_state node \<in> publications_sent abstract_state"
      using single_state.accepted_history_published[OF single_state.accepted_history_published_invariant[OF reach], of node] by simp
    from publication_positive[OF single_state.empty_history_unpublished_invariant[OF reach]
        single_state.published_terms_positive_invariant[OF reach] this] tip0
    show False by simp
  qed
  have committed: "last_committed_configuration_of abstract_state node = initial_configuration"
    using single_state.committed_configuration_effective[OF single_state.committed_configuration_effective_invariant[OF reach], of node] empty
    by (auto simp: abstract_model.effective_config_def)
  show ?thesis
    using term0 tip0 empty committed
    unfolding disk_catch_up_def disk_configs_ok_def empty_disk_def by (simp add: normalized_def)
qed

lemma disk_configs_ok_term[simp]:
  "disk_configs_ok initial_configuration abstract_state node (disk_node\<lparr>disk_term := new_term\<rparr>)
   = disk_configs_ok initial_configuration abstract_state node disk_node"
  by (simp add: disk_configs_ok_def)

context simulation
begin

lemma simulate_set_initial_state:
  assumes contract: "caller_contract
                         initial_configuration
                         state
                         (Java_Set_Initial_State
                              node
                              initial_position
                              new_value
                              initial_accepted_config
                              initial_committed_config)"
  shows "\<exists>next_abstract_state. (next_abstract_state = abstract_state
                                \<or> abstract_model.transition
                                      initial_configuration
                                      abstract_state
                                      next_abstract_state)
                               \<and> linked
                                     initial_configuration
                                     (java_call state (Java_Set_Initial_State
                                                           node
                                                           initial_position
                                                           new_value
                                                           initial_accepted_config
                                                           initial_committed_config))
                                     next_abstract_state
                               \<and> publications_sent next_abstract_state = publications_sent abstract_state"
proof (cases "last_accepted_configuration (java_memory state node) = {}")
  case False
  then have "java_call state (Java_Set_Initial_State
                                  node
                                  initial_position
                                  new_value
                                  initial_accepted_config
                                  initial_committed_config)
             =
              state" by (simp add: java_put_def)
  then show ?thesis using link by (intro exI[of _ abstract_state]) simp
next
  case cfg: True
  let ?node_state = "java_memory state node"
  let ?new_node_state = "?node_state\<lparr>
    last_accepted_position       := initial_position,
    last_accepted_value          := new_value,
    last_accepted_configuration  := initial_accepted_config,
    last_committed_configuration := initial_committed_config
  \<rparr>"
  from contract have master: "node_role ?node_state = Master_Eligible" and votes: "publish_votes ?node_state = {}"
    and off: "\<not> election_won ?node_state" and args: "initial_position = last_accepted_position ?node_state" "initial_accepted_config = initial_configuration"
    "initial_committed_config = initial_configuration" "new_value = initial_value"
    by (simp_all add: Let_def)
  have started: "java_started state node" by (rule java_started_of_role) (simp add: master)
  then have alive: "\<not> java_decommissioned state node" by simp
  have call_result: "java_call state (Java_Set_Initial_State
                                          node
                                          initial_position
                                          new_value
                                          initial_accepted_config
                                          initial_committed_config)
                     =
      (java_set state node {disk_of ?new_node_state} ?new_node_state)\<lparr>java_messages := java_messages state\<rparr>"
    using cfg master started by (simp add: java_put_def)
  have node_linked: "node_link initial_configuration abstract_state node ?node_state" by (rule linkedD(1)[OF link alive master])
  have empty: "publications_accepted abstract_state node = []" "last_committed_configuration ?node_state = {}"
    using node_linkD(5)[OF node_linked cfg] by simp_all
  have node_new_link: "node_link initial_configuration abstract_state node ?new_node_state"
  proof -
    have node: "node_link initial_configuration abstract_state node ?node_state" by (rule node_linked)
    have "transient_link initial_configuration abstract_state node ?new_node_state"
      using node off unfolding node_link_def transient_link_def by simp
    moreover have "persisted_link initial_configuration abstract_state node ?new_node_state"
      using node boot cfg empty args unfolding node_link_def persisted_link_def by (simp add: stale_config_def)
    ultimately show ?thesis unfolding node_link_def by blast
  qed
  have "linked
            initial_configuration
            (java_call state (Java_Set_Initial_State
                                  node
                                  initial_position
                                  new_value
                                  initial_accepted_config
                                  initial_committed_config))
            abstract_state"
    unfolding call_result
    by (rule master_node_update[OF grows_refl _ master node_new_link])
       (use master votes linkedD(4)[OF link] in \<open>auto simp: node_frame_def\<close>)
  then show ?thesis by (intro exI[of _ abstract_state]) simp
qed

text \<open>
  The fields of the in-memory state that a restart gives a node, whatever its role. This is a proof aid
  with no Java counterpart.
\<close>

lemma startup_memory_fields[simp]:
  "node_role (startup_memory new_role disk_node) = new_role"
  "current_term (startup_memory new_role disk_node) = disk_term disk_node"
  "last_accepted_position (startup_memory new_role disk_node) = disk_position disk_node"
  "election_won (startup_memory new_role disk_node) = False"
  "join_votes (startup_memory new_role disk_node) = {}"
  "publish_votes (startup_memory new_role disk_node) = {}"
  "startup_persisted (startup_memory new_role disk_node) =
    (if new_role = Coordinating_Only then Some (disk_term disk_node, disk_position disk_node) else None)"
  by (cases new_role; simp add: startup_memory_def)+

text \<open>
  A restart reads a state that the node might recover. Whatever the role of the node, every state that
  it might recover is one that the abstract node could catch up with: the recoverable states of a
  master-eligible node are the singleton of its disk, those of a node that has not started are the empty
  disk, and the others are those of \<open>disk_link\<close>. There is always one.
\<close>

lemma restart_choices_link:
  assumes alive: "\<not> java_decommissioned state node"
  shows "restart_choices state node \<noteq> {}"
    "chosen_disk \<in> restart_choices state node \<Longrightarrow>
      disk_catch_up initial_configuration abstract_state node chosen_disk"
proof -
  have both: "restart_choices state node \<noteq> {}
      \<and> (\<forall>chosen_disk\<in>restart_choices state node. disk_catch_up initial_configuration abstract_state node chosen_disk)"
  proof (cases "java_started state node")
    case started: True
    show ?thesis
    proof (cases "node_role (java_memory state node) = Master_Eligible")
      case master: True
      have "restart_choices state node = {disk_of (java_memory state node)}"
        using linkedD(5)[OF link alive master] started by simp
      then show ?thesis
        using node_link_disk_catch_up[OF reach linkedD(1)[OF link alive master]] by simp
    next
      case not_master: False
      have dl: "disk_link initial_configuration abstract_state node (java_memory state node) (java_disks state node)"
        by (rule linkedD(8)[OF link alive not_master])
      show ?thesis using disk_linkD[OF dl] started by simp
    qed
  next
    case unstarted: False
    then have never: "java_node state node = Never_Started" using alive
      by (cases "java_node state node") (simp_all add: java_started_def java_decommissioned_def)
    have not_master: "node_role (java_memory state node) \<noteq> Master_Eligible"
      using never by (simp add: java_memory_def unstarted_memory_def)
    have "disk_catch_up initial_configuration abstract_state node unstarted_disk"
      using disk_linkD(2)[OF linkedD(8)[OF link alive not_master]] never by (simp add: java_disks_def)
    from disk_catch_up_unstarted_empty[OF reach this] show ?thesis using unstarted by simp
  qed
  then show "restart_choices state node \<noteq> {}"
    "chosen_disk \<in> restart_choices state node \<Longrightarrow> disk_catch_up initial_configuration abstract_state node chosen_disk"
    by blast+
qed

text \<open>
  A restart. The node reads one of the states that it might recover (\<open>restart_choices\<close>), and the
  role that it restarts into decides everything else: the choice of an invalid state, and the restart of a
  node that has been decommissioned, change nothing.

  \<^bold>\<open>A destination that is not master-eligible\<close> leaves the abstract model alone. The abstract node is
  frozen, whether the node was master-eligible before or not: nothing counts its votes, so it does not
  catch up until the node can vote again. The rebuilt memory satisfies the bounds of \<open>memory_link\<close>, as
  \<open>disk_catch_up\<close> of the chosen state says, the recoverable states are those that it might recover
  already, and a coordinating-only node remembers the term and the position of the state that it chose, which
  is one of them.

  \<^bold>\<open>A master-eligible destination\<close> votes from the state that it reads, and rewrites it, so the
  recoverable states become the one that it chose. The abstract node catches up with that state alone
  (\<open>catch_up_correct\<close>), which takes up to three silent transitions. The other candidates are
  gone, so nothing needs the chain to cater for them.
\<close>

lemma restart_ineligible_stutters:
  assumes not_master: "new_role \<noteq> Master_Eligible"
  shows "linked
             initial_configuration
             (java_call state (Java_Restart node new_role chosen_disk))
             abstract_state"
proof (cases "java_decommissioned state node \<or> chosen_disk \<notin> restart_choices state node")
  case True
  then show ?thesis using link by (simp add: restart_invalid)
next
  case False
  then have alive: "\<not> java_decommissioned state node" and chosen: "chosen_disk \<in> restart_choices state node" by simp_all
  let ?new_memory = "(startup_memory new_role chosen_disk)\<lparr>ephemeral_id := Suc (java_ephemeral_id state node)\<rparr>"
  obtain new_state where new_state_def: "new_state = java_call state (Java_Restart node new_role chosen_disk)" by simp
  have new_state_eq: "new_state = java_set state node (restart_choices state node) ?new_memory"
    using restart_valid[OF alive chosen] not_master new_state_def by simp
  have catch_up: "disk_catch_up initial_configuration abstract_state node chosen_disk"
    by (rule restart_choices_link(2)[OF alive chosen])
  have mem_link: "memory_link abstract_state node ?new_memory"
    by (rule disk_catch_up_memory_link[OF reach catch_up]) simp_all
  have dl: "disk_link initial_configuration abstract_state node ?new_memory (restart_choices state node)"
    unfolding disk_link_def
    using restart_choices_link[OF alive] chosen by (auto split: option.splits prod.splits)
  have "linked initial_configuration new_state abstract_state"
  proof (rule link_update[OF link grows_refl, where node = node])
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_memory new_state other_node = java_memory state other_node
                                           \<and> java_disks new_state other_node = java_disks state other_node"
      by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        node_link initial_configuration abstract_state node (java_memory new_state node)"
      using not_master by (simp add: new_state_eq)
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> node_frame abstract_state abstract_state other_node" by simp
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        java_disks new_state node = {disk_of (java_memory new_state node)}"
      using not_master by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        \<forall>voter\<in>publish_votes (java_memory new_state node).
          Response_Msg
              voter
              Master_Eligible
              (address_of new_state node)
              (last_published_position (java_memory new_state node))
            \<in> java_messages new_state"
      using not_master by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
        memory_link abstract_state node (java_memory new_state node)"
      using mem_link by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
        \<not> election_won (java_memory new_state node)
        \<and> join_votes (java_memory new_state node) = {}
        \<and> publish_votes (java_memory new_state node) = {}"
      by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
        disk_link
            initial_configuration
            abstract_state
            node
            (java_memory new_state node)
            (java_disks new_state node)"
      using dl by (simp add: new_state_eq)
    show "java_messages state \<subseteq> java_messages new_state" by (simp add: new_state_eq)
    show "\<And>message. message \<in> java_messages new_state \<Longrightarrow> message \<notin> java_messages state \<Longrightarrow>
        wire_link abstract_state message"
      by (simp add: new_state_eq)
    show "wire_unique (java_messages new_state)"
      using linkedD(4)[OF link] by (simp add: new_state_eq)
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_node new_state other_node = java_node state other_node"
      by (simp add: new_state_eq)
    show "\<not> java_decommissioned new_state node" by (simp add: new_state_eq)
  qed
  then show ?thesis unfolding new_state_def .
qed

lemma restart_master_simulated:
  assumes alive: "\<not> java_decommissioned state node"
    and chosen: "chosen_disk \<in> restart_choices state node"
  shows "\<exists>next_abstract_state. (silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_abstract_state
                               \<and> linked
                                     initial_configuration
                                     (java_call state (Java_Restart node Master_Eligible chosen_disk))
                                     next_abstract_state
                               \<and> publications_sent next_abstract_state = publications_sent abstract_state"
proof -
  let ?new_memory = "(memory_of_disk Master_Eligible chosen_disk)\<lparr>ephemeral_id := Suc (java_ephemeral_id state node)\<rparr>"
  obtain new_state where new_state_def: "new_state = java_call state (Java_Restart node Master_Eligible chosen_disk)" by simp
  have new_state_eq: "new_state = java_set state node {chosen_disk} ?new_memory"
    using restart_valid[OF alive chosen] new_state_def by simp
  have catch_up: "disk_catch_up initial_configuration abstract_state node chosen_disk"
    by (rule restart_choices_link(2)[OF alive chosen])
  obtain next_abstract_state where next_def: "next_abstract_state = catch_up initial_configuration abstract_state node chosen_disk"
    by simp
  have cc: "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_abstract_state
            \<and> grows abstract_state next_abstract_state
            \<and> (\<forall>other_node. other_node \<noteq> node \<longrightarrow> node_frame abstract_state next_abstract_state other_node)
            \<and> publications_sent next_abstract_state = publications_sent abstract_state
            \<and> (\<forall>other_role. persisted_link initial_configuration next_abstract_state node (memory_of_disk other_role chosen_disk))"
    unfolding next_def by (rule catch_up_correct[OF catch_up])
  then have steps: "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_abstract_state"
    and grown: "grows abstract_state next_abstract_state"
    and frame: "\<And>other_node. other_node \<noteq> node \<Longrightarrow> node_frame abstract_state next_abstract_state other_node"
    and sent: "publications_sent next_abstract_state = publications_sent abstract_state"
    and persisted: "persisted_link initial_configuration next_abstract_state node (memory_of_disk Master_Eligible chosen_disk)"
    by blast+
  have master_link: "node_link initial_configuration next_abstract_state node ?new_memory"
    using persisted
    unfolding node_link_ephemeral_id
    by (simp add: node_link_def transient_link_def memory_of_disk_def
        abstract_model.active_leader_def abstract_model.fresh_votes_def)
  have "linked initial_configuration new_state next_abstract_state"
  proof (rule link_update[OF link grown, where node = node])
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_memory new_state other_node = java_memory state other_node
                                           \<and> java_disks new_state other_node = java_disks state other_node"
      by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        node_link initial_configuration next_abstract_state node (java_memory new_state node)"
      using master_link by (simp add: new_state_eq)
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> node_frame abstract_state next_abstract_state other_node" by (rule frame)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        java_disks new_state node = {disk_of (java_memory new_state node)}"
      by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        \<forall>voter\<in>publish_votes (java_memory new_state node).
          Response_Msg
              voter
              Master_Eligible
              (address_of new_state node)
              (last_published_position (java_memory new_state node))
            \<in> java_messages new_state"
      by (simp add: new_state_eq memory_of_disk_def)
    show "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
        memory_link next_abstract_state node (java_memory new_state node)"
      by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
        \<not> election_won (java_memory new_state node)
        \<and> join_votes (java_memory new_state node) = {}
        \<and> publish_votes (java_memory new_state node) = {}"
      by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
        disk_link
            initial_configuration
            next_abstract_state
            node
            (java_memory new_state node)
            (java_disks new_state node)"
      by (simp add: new_state_eq)
    show "java_messages state \<subseteq> java_messages new_state" by (simp add: new_state_eq)
    show "\<And>message. message \<in> java_messages new_state \<Longrightarrow> message \<notin> java_messages state \<Longrightarrow>
        wire_link next_abstract_state message"
      by (simp add: new_state_eq)
    show "wire_unique (java_messages new_state)"
      using linkedD(4)[OF link] by (simp add: new_state_eq)
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_node new_state other_node = java_node state other_node"
      by (simp add: new_state_eq)
    show "\<not> java_decommissioned new_state node" by (simp add: new_state_eq)
  qed
  then show ?thesis unfolding new_state_def using steps sent by (intro exI[of _ next_abstract_state]) simp
qed

text \<open>
  The restart simulation. A restart into a role that is not master-eligible, an invalid choice and a
  decommissioned node leave the abstract state as it is (\<open>restart_ineligible_stutters\<close>,
  \<open>restart_invalid\<close>). A restart into a master-eligible role catches up silently with the chosen
  state (\<open>restart_master_simulated\<close>).
\<close>

lemma simulate_restart_node:
  assumes contract: "caller_contract initial_configuration state (Java_Restart node new_role chosen_disk)"
  shows "\<exists>next_abstract_state. (silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_abstract_state
                               \<and> linked
                                     initial_configuration
                                     (java_call state (Java_Restart node new_role chosen_disk))
                                     next_abstract_state
                               \<and> publications_sent next_abstract_state = publications_sent abstract_state
                               \<and> (new_role \<noteq> Master_Eligible \<or> java_decommissioned state node
                                  \<or> chosen_disk \<notin> restart_choices state node \<longrightarrow>
                                  next_abstract_state = abstract_state)"
proof (cases "java_decommissioned state node \<or> chosen_disk \<notin> restart_choices state node")
  case True
  then show ?thesis using link by (intro exI[of _ abstract_state]) (simp add: restart_invalid)
next
  case False
  then have alive: "\<not> java_decommissioned state node" and chosen: "chosen_disk \<in> restart_choices state node" by simp_all
  show ?thesis
  proof (cases "new_role = Master_Eligible")
    case True
    then show ?thesis using restart_master_simulated[OF alive chosen] False by (simp add: Let_def)
  next
    case False
    then show ?thesis using restart_ineligible_stutters[OF False] by (intro exI[of _ abstract_state]) simp
  qed
qed

end

end
