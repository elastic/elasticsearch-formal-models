theory Disk
  imports "../Link"
begin

section \<open>Catching up an abstract node\<close>

text \<open>
  The abstract node of a node that is not master-eligible is the state that the node read at
  startup. It stays there, however far the worker of the node writes to disk, because nobody counts
  the votes of such a node. When the node restarts, whatever its new role, it votes from what is on
  its disk, so the abstract node must catch up: it takes up to three transitions of the abstract
  model, because the term on disk may be ahead of the term of the position on disk. If the node
  accepted a publication and then joined a later term before its worker ran, then the worker writes
  the later term first. The abstract model cannot accept a publication of an earlier term, so it
  accepts the publication first, in the earlier term, and then joins the later term. Nothing outside
  the node can see the order of those writes.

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

text \<open>
  Only \<open>position_zero\<close> normalizes to a position that is at most \<open>position_zero\<close>. This is a proof
  aid with no Java counterpart.
\<close>

lemma position_le_zero: "position \<le> position_zero \<Longrightarrow> position = position_zero"
  by (cases position) (auto simp: position_le_iff)

lemma normalized_zero_least:
  assumes "normalized position \<le> position_zero"
  shows "normalized position = position_zero"
  using assms by (cases position) (auto simp: normalized_def position_le_iff)

text \<open>
  The fields of the state that a node reads back from its disk.
\<close>

lemma memory_of_disk_fields[simp]:
  "current_term (memory_of_disk role node_disk_state) = disk_term node_disk_state"
  "last_accepted_position (memory_of_disk role node_disk_state) = disk_position node_disk_state"
  "last_accepted_value (memory_of_disk role node_disk_state) = disk_value node_disk_state"
  "last_accepted_configuration (memory_of_disk role node_disk_state) = disk_accepted_configuration node_disk_state"
  "last_committed_configuration (memory_of_disk role node_disk_state) = disk_committed_configuration node_disk_state"
  "node_role (memory_of_disk role node_disk_state) = role"
  "startup_persisted (memory_of_disk role node_disk_state) =
    (if role = Coordinating_Only then Some (disk_term node_disk_state, disk_position node_disk_state) else None)"
  "join_votes (memory_of_disk role node_disk_state) = {}"
  "publish_votes (memory_of_disk role node_disk_state) = {}"
  "election_won (memory_of_disk role node_disk_state) = False"
  "started_join_since_last_reboot (memory_of_disk role node_disk_state) = False"
  "term_queued (memory_of_disk role node_disk_state) = False"
  "state_queued (memory_of_disk role node_disk_state) = False"
  "claimed_term (memory_of_disk role node_disk_state) = None"
  "claimed_state (memory_of_disk role node_disk_state) = None"
  by (simp_all add: memory_of_disk_def)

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
      (java_set state node (disk_of ?new_node_state) ?new_node_state)\<lparr>java_messages := java_messages state\<rparr>"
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
  A node that is restarted, or that reads its state back from disk, has the role that it was
  started with. This is a proof aid with no Java counterpart.
\<close>

lemma memory_of_disk_role[simp]: "node_role (memory_of_disk role node_disk_state) = role"
  by (simp add: memory_of_disk_def)

text \<open>
  \<open>persisted_link\<close> only looks at the fields that are persisted, so it cannot tell apart two
  node states that have the same disk state. This is a proof aid with no Java counterpart.
\<close>

lemma persisted_link_depends_on_disk:
  assumes "disk_of first_state = disk_of second_state"
  shows "persisted_link initial_configuration abstract_state node first_state
         = persisted_link initial_configuration abstract_state node second_state"
proof -
  have "current_term first_state = current_term second_state" "last_accepted_position first_state = last_accepted_position second_state"
    "last_accepted_configuration first_state = last_accepted_configuration second_state"
    "last_committed_configuration first_state = last_committed_configuration second_state"
    using assms unfolding disk_of_def by (simp_all add: fun_eq_iff)
  then show ?thesis unfolding persisted_link_def by simp
qed

text \<open>
  A restart. The node's disk is read back into its in-memory state, whatever its role. A coordinating-only
  node also remembers the term and position that it read (\<open>startup_persisted\<close>), and writes nothing.

  The abstract node of a master-eligible node is its disk. The abstract node of any other node is
  the state that it read at its last startup, so a restart is where it catches up with whatever the
  worker has written since: it takes up to three silent transitions of the abstract model
  (\<open>catch_up_correct\<close>), because \<open>disk_link\<close> says that the disk got to where it is by the writes of a
  worker, which only move forward.

  A coordinating-only node that restarts with a persisted term of zero replaces its disk by an empty
  state. Its abstract node then has no history either, because its term is zero.
\<close>

lemma simulate_restart_node:
  assumes contract: "caller_contract initial_configuration state (Java_Restart node new_role)"
  shows "\<exists>next_abstract_state. (silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_abstract_state
                               \<and> linked
                                     initial_configuration
                                     (java_call state (Java_Restart node new_role))
                                     next_abstract_state
                               \<and> publications_sent next_abstract_state = publications_sent abstract_state"
proof (cases "java_decommissioned state node")
  case True
  then have "java_call state (Java_Restart node new_role) = state" by simp
  then show ?thesis using link by (intro exI[of _ abstract_state]) simp
next
  case alive: False
  let ?old_disk = "if java_started state node then java_disk state node else empty_disk"
  let ?new_memory = "(memory_of_disk new_role ?old_disk)\<lparr>ephemeral_id := Suc (ephemeral_id (java_memory state node))\<rparr>"
  have call_result: "java_call state (Java_Restart node new_role) = java_set state node ?old_disk ?new_memory"
    using alive by (simp add: Let_def)
  obtain new_state where new_state_def: "new_state = java_call state (Java_Restart node new_role)" by simp
  have new_state_eq: "new_state = java_set state node ?old_disk ?new_memory"
    using call_result new_state_def by simp
  have caught_up: "disk_catch_up initial_configuration abstract_state node ?old_disk"
  proof (cases "java_started state node")
    case started: True
    show ?thesis
    proof (cases "node_role (java_memory state node) = Master_Eligible")
      case master: True
      have nl: "node_link initial_configuration abstract_state node (java_memory state node)"
        by (rule linkedD(1)[OF link alive master])
      have disk_eq: "java_disk state node = disk_of (java_memory state node)" by (rule linkedD(5)[OF link alive master])
      have "persisted_link
                initial_configuration
                abstract_state
                node
                (memory_of_disk new_role (java_disk state node))"
        using nl persisted_link_depends_on_disk[of "memory_of_disk new_role (java_disk state node)" "java_memory state node"] disk_eq
        unfolding node_link_def by simp
      from disk_catch_up_refl[OF reach this] show ?thesis using started by simp
    next
      case not_master: False
      then show ?thesis using linkedD(8)[OF link alive] started unfolding disk_link_def by simp
    qed
  next
    case unstarted: False
    then have never: "java_node state node = Never_Started" using alive
      by (cases "java_node state node") (simp_all add: java_started_def java_decommissioned_def)
    have "disk_catch_up initial_configuration abstract_state node unstarted_disk"
      using linkedD(8)[OF link alive] never unfolding disk_link_def
      by (simp add: java_memory_def java_disk_def unstarted_memory_def)
    from disk_catch_up_unstarted_empty[OF reach this]
    show ?thesis using unstarted by simp
  qed
  obtain next_abstract_state where next_def: "next_abstract_state
                                              = catch_up initial_configuration abstract_state node ?old_disk" by simp
  have cc: "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_abstract_state
            \<and> grows abstract_state next_abstract_state
            \<and> (\<forall>other_node. other_node \<noteq> node \<longrightarrow> node_frame
                                                    abstract_state
                                                    next_abstract_state
                                                    other_node)
            \<and> publications_sent next_abstract_state = publications_sent abstract_state
            \<and> (\<forall>other_role. persisted_link
                                initial_configuration
                                next_abstract_state
                                node
                                (memory_of_disk other_role ?old_disk))"
    unfolding next_def by (rule catch_up_correct[OF caught_up])
  then have steps: "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_abstract_state"
    and grown: "grows abstract_state next_abstract_state"
    and frame: "\<And>other_node. other_node \<noteq> node \<Longrightarrow> node_frame
                                                     abstract_state
                                                     next_abstract_state
                                                     other_node"
    and sent: "publications_sent next_abstract_state = publications_sent abstract_state"
    and persisted_next: "\<And>other_role. persisted_link
                                          initial_configuration
                                          next_abstract_state
                                          node
                                          (memory_of_disk other_role ?old_disk)"
    by blast+
  have reach_next: "abstract_model.abstract_reachable initial_configuration next_abstract_state"
    by (rule silent_transitions_reachable[OF reach steps])
  have transient: "transient_link initial_configuration next_abstract_state node ?new_memory"
    by (cases new_role) (simp_all add: transient_link_def memory_of_disk_def
        abstract_model.active_leader_def abstract_model.fresh_votes_def)
  have master_link: "new_role = Master_Eligible \<Longrightarrow> node_link
                                                      initial_configuration
                                                      next_abstract_state
                                                      node ?new_memory"
    using persisted_next[of new_role] transient by (simp add: node_link_def)
  have refl: "disk_catch_up initial_configuration next_abstract_state node ?old_disk"
    by (rule disk_catch_up_refl[OF reach_next persisted_next[of new_role]])
  have memory_link_holds: "new_role = Data_Only \<Longrightarrow> memory_link next_abstract_state node ?new_memory"
  proof -
    assume new_role: "new_role = Data_Only"
    have tip: "normalized (disk_position ?old_disk) = position_of_tip_of (publications_accepted next_abstract_state node)"
      and term_eq: "disk_term ?old_disk = current_term_of next_abstract_state node"
      using persisted_next[of new_role] unfolding persisted_link_disk by simp_all
    have known: "position_term (disk_position ?old_disk) = 0
                 \<or> (\<exists>publication_history\<in>publications_sent next_abstract_state. position_of_tip_of publication_history = disk_position ?old_disk)"
    proof (cases "position_term (disk_position ?old_disk) = 0")
      case True
      then show ?thesis by simp
    next
      case False
      then have "normalized (disk_position ?old_disk) = disk_position ?old_disk" by (simp add: normalized_def)
      with tip have "position_of_tip_of (publications_accepted next_abstract_state node) = disk_position ?old_disk" by simp
      moreover have "publications_accepted next_abstract_state node \<noteq> []"
        using False tip by (auto simp: normalized_def split: if_splits)
      ultimately show ?thesis using single_state.accepted_history_published[OF single_state.accepted_history_published_invariant[OF reach_next], of node] by auto
    qed
    have pos_term: "position_term (disk_position ?old_disk) \<le> disk_term ?old_disk"
      using refl unfolding disk_catch_up_def by simp
    show "memory_link next_abstract_state node ?new_memory"
      using known tip term_eq pos_term unfolding memory_link_def by simp
  qed
  have disk_link_holds: "new_role \<noteq> Master_Eligible \<Longrightarrow>
      disk_link initial_configuration next_abstract_state node ?new_memory ?old_disk"
  proof -
    assume not_master: "new_role \<noteq> Master_Eligible"
    have tip: "normalized (disk_position ?old_disk) = position_of_tip_of (publications_accepted next_abstract_state node)"
      and term_eq: "disk_term ?old_disk = current_term_of next_abstract_state node"
      using persisted_next[of new_role] unfolding persisted_link_disk by simp_all
    have pos_term: "position_term (disk_position ?old_disk) \<le> disk_term ?old_disk"
      using refl unfolding disk_catch_up_def by simp
    show "disk_link initial_configuration next_abstract_state node ?new_memory ?old_disk"
      using refl tip term_eq pos_term not_master
      unfolding disk_link_def claimed_term_link_def claimed_state_link_def
      by (cases new_role) (simp_all add: memory_of_disk_def)
  qed
  have "linked initial_configuration new_state next_abstract_state"
  proof (rule link_update[OF link grown, where node = node])
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_memory new_state other_node = java_memory state other_node
                                           \<and> java_disk new_state other_node = java_disk state other_node" by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        node_link initial_configuration next_abstract_state node (java_memory new_state node)"
      using master_link by (simp add: new_state_eq)
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> node_frame abstract_state next_abstract_state other_node" by (rule frame)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        java_disk new_state node = disk_of (java_memory new_state node)"
      by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        \<forall>voter\<in>publish_votes (java_memory new_state node).
          Response_Msg
              voter
              Master_Eligible
              (address_of new_state node)
              (last_published_position (java_memory new_state node))
            \<in> java_messages new_state"
      by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) = Data_Only \<Longrightarrow>
        memory_link next_abstract_state node (java_memory new_state node)"
      using memory_link_holds by (simp add: new_state_eq)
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
            (java_disk new_state node)"
      using disk_link_holds by (simp add: new_state_eq)
    show "java_messages state \<subseteq> java_messages new_state" by (simp add: new_state_eq)
    show "\<And>message. message \<in> java_messages new_state \<Longrightarrow> message \<notin> java_messages state \<Longrightarrow> wire_link next_abstract_state message"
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
  The steps of one run of the worker of a data node that is not master-eligible. The abstract node of
  such a node is the state that it read at startup, so none of them changes the abstract state: they
  only move the disk along the path that \<open>disk_link\<close> allows, and the next restart catches the
  abstract node up (see \<open>simulate_restart_node\<close>). The votes and acceptances of this node were never
  counted, so nothing else needs to know about them.

  The claim snapshots the term and the state in memory, and \<open>disk_link\<close> relates the snapshots to the disk
  and to the memory, as the later writes need. The write of the term needs the claimed term not to be
  behind the term on disk. The write of the state needs the term of the claimed position not to be
  ahead of the term on disk, which holds because a task writes the term first, and, if the claimed
  position is not the one at startup, a publication that was sent from a term that is not before the
  term at startup.
\<close>

lemma simulate_claim_persist:
  assumes contract: "caller_contract initial_configuration state (Java_Claim_Persist node)"
  shows "\<exists>next_abstract_state. (next_abstract_state = abstract_state
                                \<or> abstract_model.transition
                                      initial_configuration
                                      abstract_state
                                      next_abstract_state)
                               \<and> linked
                                     initial_configuration
                                     (java_call state (Java_Claim_Persist node))
                                     next_abstract_state
                               \<and> publications_sent next_abstract_state = publications_sent abstract_state"
proof (cases "node_role (java_memory state node) = Data_Only
              \<and> claimed_term (java_memory state node) = None
              \<and> claimed_state (java_memory state node) = None
              \<and> (term_queued (java_memory state node) \<or> state_queued (java_memory state node))")
  case False
  have "java_call state (Java_Claim_Persist node) = state"
    unfolding java_call.simps Let_def by (rule java_put_rejected) (use False in simp)
  then show ?thesis using link by (intro exI[of _ abstract_state]) simp
next
  case True
  let ?memory_state = "java_memory state node"
  let ?new_memory_state = "?memory_state\<lparr>
    term_queued   := False,
    state_queued  := False,
    claimed_term  := (if term_queued ?memory_state then Some (current_term ?memory_state) else None),
    claimed_state := (if state_queued ?memory_state
                      then Some (last_accepted_position ?memory_state, last_accepted_value ?memory_state)
                      else None)
  \<rparr>"
  from True have data: "node_role ?memory_state = Data_Only"
    and no_term: "claimed_term ?memory_state = None" and no_state: "claimed_state ?memory_state = None" by simp_all
  have not_master: "node_role ?memory_state \<noteq> Master_Eligible" using data by simp
  have started: "java_started state node" by (rule java_started_of_role) (simp add: data)
  then have alive: "\<not> java_decommissioned state node" by simp
  obtain new_state where new_state_def: "new_state = java_call state (Java_Claim_Persist node)" by simp
  have new_state_eq: "new_state = java_set state node (java_disk state node) (?new_memory_state)"
    using True started new_state_def by (simp add: java_put_def Let_def)
  have memory_link_old: "memory_link abstract_state node ?memory_state" by (rule linkedD(6)[OF link alive data])
  have disk_link_old: "disk_link initial_configuration abstract_state node ?memory_state (java_disk state node)"
    by (rule linkedD(8)[OF link alive not_master])
  from memory_link_old have ml:
    "(position_term (last_accepted_position ?memory_state) = 0
      \<or> (\<exists>publication_history\<in>publications_sent abstract_state.
            position_of_tip_of publication_history = last_accepted_position ?memory_state))"
    "position_term (last_accepted_position ?memory_state) \<le> current_term ?memory_state"
    "normalized (last_accepted_position ?memory_state) = position_of_tip_of (publications_accepted abstract_state node)
     \<or> current_term_of abstract_state node \<le> position_term (last_accepted_position ?memory_state)"
    unfolding memory_link_def by auto
  from disk_link_old data have old:
    "disk_term (java_disk state node) \<le> current_term ?memory_state"
    "normalized (disk_position (java_disk state node)) \<le> normalized (last_accepted_position ?memory_state)"
    "claimed_term_link ?memory_state (java_disk state node)"
    "disk_catch_up initial_configuration abstract_state node (java_disk state node)"
    unfolding disk_link_def by simp_all
  have unclaimed: "\<not> term_queued ?memory_state \<Longrightarrow> current_term ?memory_state \<le> disk_term (java_disk state node)"
    using old(3) no_term unfolding claimed_term_link_def by simp
  have new_term_link: "claimed_term_link ?new_memory_state (java_disk state node)"
    unfolding claimed_term_link_def using old(1) unclaimed by simp
  have new_state_link: "claimed_state_link abstract_state node ?new_memory_state (java_disk state node)"
  proof (cases "state_queued ?memory_state")
    case False
    then show ?thesis unfolding claimed_state_link_def by simp
  next
    case True
    have bound: "position_term (last_accepted_position ?memory_state)
        \<le> (case (if term_queued ?memory_state then Some (current_term ?memory_state) else None) of
              None \<Rightarrow> disk_term (java_disk state node) | Some claimed \<Rightarrow> claimed)"
      using ml(2) unclaimed by (cases "term_queued ?memory_state") (auto intro: order_trans)
    show ?thesis unfolding claimed_state_link_def using True bound old(2) ml(1,3) by (auto simp: normalized_def)
  qed
  have "linked initial_configuration new_state abstract_state"
  proof (rule link_update[OF link grows_refl, where node = node])
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_memory new_state other_node = java_memory state other_node
                                           \<and> java_disk new_state other_node = java_disk state other_node"
      by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        node_link initial_configuration abstract_state node (java_memory new_state node)"
      by (simp add: new_state_eq data)
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> node_frame abstract_state abstract_state other_node" by simp
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow> java_disk new_state node = disk_of (java_memory new_state node)"
      by (simp add: new_state_eq data)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        \<forall>voter\<in>publish_votes (java_memory new_state node).
          Response_Msg
              voter
              Master_Eligible
              (address_of new_state node)
              (last_published_position (java_memory new_state node)) \<in> java_messages new_state"
      by (simp add: new_state_eq data)
    show "node_role (java_memory new_state node) = Data_Only \<Longrightarrow> memory_link
                                                                   abstract_state
                                                                   node
                                                                   (java_memory new_state node)"
      using memory_link_old unfolding memory_link_def by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
        \<not> election_won (java_memory new_state node)
        \<and> join_votes (java_memory new_state node) = {}
        \<and> publish_votes (java_memory new_state node) = {}"
      using linkedD(7)[OF link alive not_master] linkedD(9)[OF link alive not_master] linkedD(10)[OF link alive not_master]
      by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
        disk_link
            initial_configuration
            abstract_state
            node
            (java_memory new_state node)
            (java_disk new_state node)"
      using old new_term_link new_state_link data unfolding disk_link_def by (simp add: new_state_eq)
    show "java_messages state \<subseteq> java_messages new_state" by (simp add: new_state_eq)
    show "\<And>message. message \<in> java_messages new_state \<Longrightarrow> message \<notin> java_messages state \<Longrightarrow> wire_link abstract_state message"
      by (simp add: new_state_eq)
    show "wire_unique (java_messages new_state)" using linkedD(4)[OF link] by (simp add: new_state_eq)
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_node new_state other_node = java_node state other_node"
      by (simp add: new_state_eq)
    show "\<not> java_decommissioned new_state node" by (simp add: new_state_eq)
  qed
  then show ?thesis unfolding new_state_def by (intro exI[of _ abstract_state]) simp
qed

lemma simulate_persist_term:
  assumes contract: "caller_contract initial_configuration state (Java_Persist_Term node)"
  shows "\<exists>next_abstract_state. (next_abstract_state = abstract_state
                                \<or> abstract_model.transition
                                      initial_configuration
                                      abstract_state
                                      next_abstract_state)
                               \<and> linked
                                     initial_configuration
                                     (java_call state (Java_Persist_Term node))
                                     next_abstract_state
                               \<and> publications_sent next_abstract_state = publications_sent abstract_state"
proof (cases "node_role (java_memory state node) = Data_Only
              \<and> claimed_term (java_memory state node) \<noteq> None")
  case False
  then have "java_call state (Java_Persist_Term node) = state" using False by (auto simp: java_persist_def Let_def)
  then show ?thesis using link by (intro exI[of _ abstract_state]) simp
next
  case True
  let ?memory_state = "java_memory state node"
  obtain claimed where claimed: "claimed_term ?memory_state = Some claimed" using True by auto
  let ?new_memory_state = "?memory_state\<lparr>claimed_term := None\<rparr>"
  let ?new_disk = "(java_disk state node)\<lparr>disk_term := claimed\<rparr>"
  from True have data: "node_role ?memory_state = Data_Only" by simp
  have not_master: "node_role ?memory_state \<noteq> Master_Eligible" using data by simp
  have started: "java_started state node" by (rule java_started_of_role) (simp add: data)
  then have alive: "\<not> java_decommissioned state node" by simp
  obtain new_state where new_state_def: "new_state = java_call state (Java_Persist_Term node)" by simp
  have new_state_eq: "new_state = java_set state node ?new_disk ?new_memory_state"
    using True claimed started new_state_def by (simp add: java_persist_def Let_def)
  have memory_link_old: "memory_link abstract_state node ?memory_state" by (rule linkedD(6)[OF link alive data])
  have disk_link_old: "disk_link initial_configuration abstract_state node ?memory_state (java_disk state node)"
    by (rule linkedD(8)[OF link alive not_master])
  from disk_link_old data have old:
    "disk_catch_up initial_configuration abstract_state node (java_disk state node)"
    "disk_term (java_disk state node) \<le> current_term ?memory_state"
    "normalized (disk_position (java_disk state node)) \<le> normalized (last_accepted_position ?memory_state)"
    "claimed_term_link ?memory_state (java_disk state node)"
    "claimed_state_link abstract_state node ?memory_state (java_disk state node)"
    unfolding disk_link_def by simp_all
  from old(4) claimed have c: "disk_term (java_disk state node) \<le> claimed" "claimed \<le> current_term ?memory_state"
    "\<not> term_queued ?memory_state \<longrightarrow> current_term ?memory_state \<le> claimed"
    unfolding claimed_term_link_def by simp_all
  from old(1) have cu: "current_term_of abstract_state node \<le> disk_term (java_disk state node)"
    "position_term (disk_position (java_disk state node)) \<le> disk_term (java_disk state node)"
    "position_of_tip_of (publications_accepted abstract_state node) \<le> normalized (disk_position (java_disk state node))"
    "normalized (disk_position (java_disk state node)) = position_of_tip_of (publications_accepted abstract_state node)
     \<or> ((\<exists>publication_history\<in>publications_sent abstract_state.
            position_of_tip_of publication_history = disk_position (java_disk state node))
        \<and> current_term_of abstract_state node \<le> position_term (disk_position (java_disk state node)))"
    "normalized (disk_position (java_disk state node)) \<noteq> position_of_tip_of (publications_accepted abstract_state node) \<Longrightarrow>
      disk_accepted_configuration (java_disk state node) = stale_config
      \<and> disk_committed_configuration (java_disk state node) = stale_config"
    "disk_configs_ok initial_configuration abstract_state node (java_disk state node)"
    unfolding disk_catch_up_def by blast+
  have ok_new: "disk_configs_ok initial_configuration abstract_state node ?new_disk"
    using cu(6) by simp
  have new_catch_up: "disk_catch_up initial_configuration abstract_state node ?new_disk"
    unfolding disk_catch_up_def using cu(1-5) c(1) ok_new by (auto intro: order_trans)
  have new_term_link: "claimed_term_link ?new_memory_state ?new_disk"
    unfolding claimed_term_link_def using c(3) by simp
  have new_state_link: "claimed_state_link abstract_state node ?new_memory_state ?new_disk"
    using old(5) claimed unfolding claimed_state_link_def by (cases "claimed_state ?memory_state") (auto split: prod.splits)
  have "linked initial_configuration new_state abstract_state"
  proof (rule link_update[OF link grows_refl, where node = node])
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_memory new_state other_node = java_memory state other_node
                                           \<and> java_disk new_state other_node = java_disk state other_node"
      by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        node_link initial_configuration abstract_state node (java_memory new_state node)"
      by (simp add: new_state_eq data)
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> node_frame abstract_state abstract_state other_node" by simp
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow> java_disk new_state node = disk_of (java_memory new_state node)"
      by (simp add: new_state_eq data)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        \<forall>voter\<in>publish_votes (java_memory new_state node).
          Response_Msg
              voter
              Master_Eligible
              (address_of new_state node)
              (last_published_position (java_memory new_state node)) \<in> java_messages new_state"
      by (simp add: new_state_eq data)
    show "node_role (java_memory new_state node) = Data_Only \<Longrightarrow> memory_link
                                                                   abstract_state
                                                                   node
                                                                   (java_memory new_state node)"
      using memory_link_old unfolding memory_link_def by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
        \<not> election_won (java_memory new_state node)
        \<and> join_votes (java_memory new_state node) = {}
        \<and> publish_votes (java_memory new_state node) = {}"
      using linkedD(7)[OF link alive not_master] linkedD(9)[OF link alive not_master] linkedD(10)[OF link alive not_master]
      by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
        disk_link
            initial_configuration
            abstract_state
            node
            (java_memory new_state node)
            (java_disk new_state node)"
      using new_catch_up c(2) old(3) new_term_link new_state_link data unfolding disk_link_def by (simp add: new_state_eq)
    show "java_messages state \<subseteq> java_messages new_state" by (simp add: new_state_eq)
    show "\<And>message. message \<in> java_messages new_state \<Longrightarrow> message \<notin> java_messages state \<Longrightarrow> wire_link abstract_state message"
      by (simp add: new_state_eq)
    show "wire_unique (java_messages new_state)" using linkedD(4)[OF link] by (simp add: new_state_eq)
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_node new_state other_node = java_node state other_node"
      by (simp add: new_state_eq)
    show "\<not> java_decommissioned new_state node" by (simp add: new_state_eq)
  qed
  then show ?thesis unfolding new_state_def by (intro exI[of _ abstract_state]) simp
qed

lemma simulate_persist_state:
  assumes contract: "caller_contract initial_configuration state (Java_Persist_State node)"
  shows "\<exists>next_abstract_state. (next_abstract_state = abstract_state
                                \<or> abstract_model.transition
                                      initial_configuration
                                      abstract_state
                                      next_abstract_state)
                               \<and> linked
                                     initial_configuration
                                     (java_call state (Java_Persist_State node))
                                     next_abstract_state
                               \<and> publications_sent next_abstract_state = publications_sent abstract_state"
proof (cases "node_role (java_memory state node) = Data_Only
              \<and> claimed_term (java_memory state node) = None
              \<and> claimed_state (java_memory state node) \<noteq> None")
  case False
  then have "java_call state (Java_Persist_State node) = state" using False by (auto simp: java_persist_def Let_def)
  then show ?thesis using link by (intro exI[of _ abstract_state]) simp
next
  case True
  let ?memory_state = "java_memory state node"
  obtain claimed_position claimed_value where claimed: "claimed_state ?memory_state = Some (claimed_position, claimed_value)"
    using True by auto
  let ?new_memory_state = "?memory_state\<lparr>claimed_state := None\<rparr>"
  let ?new_disk = "(java_disk state node)\<lparr>
    disk_position                := claimed_position,
    disk_value                   := claimed_value,
    disk_accepted_configuration  := stale_config,
    disk_committed_configuration := stale_config
  \<rparr>"
  from True have data: "node_role ?memory_state = Data_Only" and no_term: "claimed_term ?memory_state = None" by simp_all
  have not_master: "node_role ?memory_state \<noteq> Master_Eligible" using data by simp
  have started: "java_started state node" by (rule java_started_of_role) (simp add: data)
  then have alive: "\<not> java_decommissioned state node" by simp
  obtain new_state where new_state_def: "new_state = java_call state (Java_Persist_State node)" by simp
  have new_state_eq: "new_state = java_set state node ?new_disk ?new_memory_state"
    using True claimed started new_state_def by (simp add: java_persist_def Let_def)
  have memory_link_old: "memory_link abstract_state node ?memory_state" by (rule linkedD(6)[OF link alive data])
  have disk_link_old: "disk_link initial_configuration abstract_state node ?memory_state (java_disk state node)"
    by (rule linkedD(8)[OF link alive not_master])
  from disk_link_old data have old:
    "disk_catch_up initial_configuration abstract_state node (java_disk state node)"
    "disk_term (java_disk state node) \<le> current_term ?memory_state"
    "normalized (disk_position (java_disk state node)) \<le> normalized (last_accepted_position ?memory_state)"
    "claimed_term_link ?memory_state (java_disk state node)"
    "claimed_state_link abstract_state node ?memory_state (java_disk state node)"
    unfolding disk_link_def by simp_all
  from old(5) claimed no_term have c:
    "normalized (disk_position (java_disk state node)) \<le> normalized claimed_position"
    "normalized claimed_position \<le> normalized (last_accepted_position ?memory_state)"
    "position_term claimed_position \<le> disk_term (java_disk state node)"
    "position_term claimed_position = 0
     \<or> (\<exists>publication_history\<in>publications_sent abstract_state. position_of_tip_of publication_history = claimed_position)"
    "normalized claimed_position = position_of_tip_of (publications_accepted abstract_state node)
     \<or> current_term_of abstract_state node \<le> position_term claimed_position"
    unfolding claimed_state_link_def by simp_all
  have cu: "current_term_of abstract_state node \<le> disk_term (java_disk state node)"
    "position_of_tip_of (publications_accepted abstract_state node) \<le> normalized (disk_position (java_disk state node))"
    using old(1) unfolding disk_catch_up_def by simp_all
  have new_catch_up: "disk_catch_up initial_configuration abstract_state node ?new_disk"
  proof (cases "normalized claimed_position = position_of_tip_of (publications_accepted abstract_state node)")
    case True
    then show ?thesis using cu c(3) disk_configs_ok_stale unfolding disk_catch_up_def by (auto simp: stale_config_def)
  next
    case False
    with c(5) have start_le: "current_term_of abstract_state node \<le> position_term claimed_position" by simp
    have published: "\<exists>publication_history\<in>publications_sent abstract_state. position_of_tip_of publication_history = claimed_position"
    proof (cases "position_term claimed_position = 0")
      case True
      then have "normalized claimed_position = position_zero" by (simp add: normalized_def)
      with cu(2) c(1) have "position_of_tip_of (publications_accepted abstract_state node) \<le> position_zero" by simp
      then have "position_of_tip_of (publications_accepted abstract_state node) = position_zero" by (rule position_le_zero)
      with \<open>normalized claimed_position = position_zero\<close> False
      show ?thesis by simp
    next
      case False
      then show ?thesis using c(4) by simp
    qed
    have start_le_pos: "position_of_tip_of (publications_accepted abstract_state node) \<le> normalized claimed_position"
      using cu(2) c(1) by order
    show ?thesis using cu(1) c(3) start_le published False start_le_pos
      unfolding disk_catch_up_def disk_configs_ok_def by (auto simp: stale_config_def)
  qed
  have new_term_link: "claimed_term_link ?new_memory_state ?new_disk"
    using old(4) no_term unfolding claimed_term_link_def by simp
  have new_state_link: "claimed_state_link abstract_state node ?new_memory_state ?new_disk"
    unfolding claimed_state_link_def by simp
  have "linked initial_configuration new_state abstract_state"
  proof (rule link_update[OF link grows_refl, where node = node])
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_memory new_state other_node = java_memory state other_node
                                           \<and> java_disk new_state other_node = java_disk state other_node"
      by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        node_link initial_configuration abstract_state node (java_memory new_state node)"
      by (simp add: new_state_eq data)
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> node_frame abstract_state abstract_state other_node" by simp
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow> java_disk new_state node = disk_of (java_memory new_state node)"
      by (simp add: new_state_eq data)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        \<forall>voter\<in>publish_votes (java_memory new_state node).
          Response_Msg
              voter
              Master_Eligible
              (address_of new_state node)
              (last_published_position (java_memory new_state node)) \<in> java_messages new_state"
      by (simp add: new_state_eq data)
    show "node_role (java_memory new_state node) = Data_Only \<Longrightarrow> memory_link
                                                                   abstract_state
                                                                   node
                                                                   (java_memory new_state node)"
      using memory_link_old unfolding memory_link_def by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
        \<not> election_won (java_memory new_state node)
        \<and> join_votes (java_memory new_state node) = {}
        \<and> publish_votes (java_memory new_state node) = {}"
      using linkedD(7)[OF link alive not_master] linkedD(9)[OF link alive not_master] linkedD(10)[OF link alive not_master]
      by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
        disk_link
            initial_configuration
            abstract_state
            node
            (java_memory new_state node)
            (java_disk new_state node)"
      using new_catch_up old(2) c(2) new_term_link new_state_link data unfolding disk_link_def by (simp add: new_state_eq)
    show "java_messages state \<subseteq> java_messages new_state" by (simp add: new_state_eq)
    show "\<And>message. message \<in> java_messages new_state \<Longrightarrow> message \<notin> java_messages state \<Longrightarrow> wire_link abstract_state message"
      by (simp add: new_state_eq)
    show "wire_unique (java_messages new_state)" using linkedD(4)[OF link] by (simp add: new_state_eq)
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_node new_state other_node = java_node state other_node"
      by (simp add: new_state_eq)
    show "\<not> java_decommissioned new_state node" by (simp add: new_state_eq)
  qed
  then show ?thesis unfolding new_state_def by (intro exI[of _ abstract_state]) simp
qed

end

end
