theory Service
  imports "../Java/Refinement" Values Linearizability
begin

section \<open>The service that the Java model offers to its clients\<close>

text \<open>
  A client of the cluster submits updates (tasks) that the master applies to the cluster state. The master takes
  a queued task, computes the new value from the value that it has accepted, and publishes it
  (\<open>handleClientValue\<close>). It reports success to a task once the publication is committed and the master has applied it.

  This theory runs the Java model together with such clients, and shows that the result is a linearizable register of
  atomic read-modify-write updates (\<open>service_linearizable\<close>), whose values are what the updates, applied in the order of
  the linearization, produce (\<open>service_published_value\<close> and \<open>service_node_value\<close>). Every call of the Java model that
  respects the contract is a step of the service (\<open>service_call_other_possible\<close>, \<open>service_call_publish_possible\<close>), so
  the result is not vacuous. The clients and the tasks that they submit are a
  proof aid with no counterpart in the Java model, and so is everything below: the state of a service is the
  Java state together with
  \<^item> the abstract state that it is linked to, and the events of the client layer of \<open>Linearizability\<close> (invocations,
    publications, commits and responses) and the relation of which happened before which,
  \<^item> the task that each publication carries, keyed by the position of the publication (term and version),
  \<^item> for each position, the value that was published at it and the value that the update was applied to.

  The caller of the Java model is the one that its contract describes, with one more obligation on a call to
  \<open>handleClientValue\<close> that changes the state. It takes one task that was invoked and has not been executed
  in any publication, and the new value is that task applied to the value that the leader has accepted. A publication
  carries a single task: the model does not batch updates.
  The update path of \<open>MasterService\<close> that sees no change and reports success without publishing is not modelled, because it
  is unsafe: the master may have been superseded.
\<close>

record 'task service_state =
  service_java :: "java_state"
  service_abstract :: abstract_state
  service_events :: "'task client_event set"
  service_before :: "('task client_event \<times> 'task client_event) set"
  service_task_at :: "position \<Rightarrow> 'task"
  service_value_at :: "position \<Rightarrow> cluster_state"
  service_base_at :: "position \<Rightarrow> cluster_state"
  service_depends_on :: "'task \<Rightarrow> 'task set"

definition apply_updates :: "('task \<Rightarrow> cluster_state \<Rightarrow> cluster_state) \<Rightarrow> 'task list \<Rightarrow> cluster_state \<Rightarrow> cluster_state" where
  "apply_updates update tasks value = foldl (\<lambda>current task. update task current) value tasks"

lemma apply_updates_Nil[simp]: "apply_updates update [] value = value"
  by (simp add: apply_updates_def)

lemma apply_updates_single[simp]: "apply_updates update [task] value = update task value"
  by (simp add: apply_updates_def)

lemma apply_updates_append: "apply_updates update (first @ second) value
                             = apply_updates update second (apply_updates update first value)"
  by (simp add: apply_updates_def)

locale service = abstract_model +
  fixes update :: "'task \<Rightarrow> cluster_state \<Rightarrow> cluster_state"
begin

text \<open>
  The view of the client layer. The task of a history that has not been published is irrelevant.
\<close>

definition client_of :: "'task service_state \<Rightarrow> 'task client_state" where
  "client_of service =
    \<lparr>
      system     = service_abstract service,
      events     = service_events service,
      before     = service_before service,
      task_of    = (\<lambda>history. if history \<in> publications_sent (service_abstract service)
                             then service_task_at service (position_of_tip_of history)
                             else undefined),
      depends_on = service_depends_on service
    \<rparr>"

text \<open>
  A call that moves the Java state and the abstract state that it is linked to. The histories that this publishes and
  commits are new events. A new publication is placed after the invocation of the task that it carries and the publication
  of its parent, and a new commit after the publication that it commits.
\<close>

definition service_move ::
  "'task service_state \<Rightarrow> java_state \<Rightarrow> abstract_state \<Rightarrow> 'task service_state" where
  "service_move service next_java next_abstract =
    service\<lparr>
      service_java     := next_java,
      service_abstract := next_abstract,
      service_events   := service_events service
        \<union> {Publish history | history.
            history \<in> publications_sent next_abstract - publications_sent (service_abstract service)}
        \<union> {Commit history | history.
            history \<in> publications_committed next_abstract - publications_committed (service_abstract service)},
      service_before   := service_before service
        \<union> {(Invoke (service_task_at service (position_of_tip_of history)), Publish history) | history.
            history \<in> publications_sent next_abstract - publications_sent (service_abstract service)}
        \<union> {(Publish (tl history), Publish history) | history.
            history \<in> publications_sent next_abstract - publications_sent (service_abstract service)
                                                     \<and> tl history \<noteq> []}
        \<union> {(Publish history, Commit history) | history.
            history \<in> publications_committed next_abstract - publications_committed (service_abstract service)}
    \<rparr>"

definition publish_position :: "nat \<Rightarrow> nat \<Rightarrow> position" where
  "publish_position new_term version = \<lparr>position_term = new_term, position_version = version\<rparr>"

text \<open>
  A call that publishes: the task, the value and the value that the task was applied to are recorded at the position of
  the new publication.
\<close>

definition service_publish ::
  "'task service_state \<Rightarrow> java_state \<Rightarrow> abstract_state \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> cluster_state \<Rightarrow> cluster_state \<Rightarrow> 'task \<Rightarrow>
    'task service_state" where
  "service_publish service next_java next_abstract new_term version new_value base task =
    service_move
        (service\<lparr>
          service_task_at  := (service_task_at service)(publish_position new_term version := task),
          service_value_at := (service_value_at service)(publish_position new_term version := new_value),
          service_base_at  := (service_base_at service)(publish_position new_term version := base)
        \<rparr>)
        next_java
        next_abstract"

inductive service_reachable :: "'task service_state \<Rightarrow> bool" where
  boot: "\<lbrakk>initial_configuration \<subseteq> range ConfigNode; initial_configuration \<noteq> {}\<rbrakk> \<Longrightarrow>
    service_reachable \<lparr>
      service_java       = java_initial,
      service_abstract   = bootstrapped,
      service_events     = {},
      service_before     = {},
      service_task_at    = (\<lambda>_. undefined),
      service_value_at   = (\<lambda>_. initial_value),
      service_base_at    = (\<lambda>_. initial_value),
      service_depends_on = (\<lambda>_. {})
    \<rparr>"
| invoke: "\<lbrakk>
      service_reachable service;
      task \<notin> invoked (client_of service);
      after \<subseteq> responded (client_of service)
    \<rbrakk> \<Longrightarrow>
    service_reachable (service\<lparr>
      service_events     := insert (Invoke task) (service_events service),
      service_before     := service_before service \<union> {(Respond earlier, Invoke task) | earlier. earlier \<in> after},
      service_depends_on := (service_depends_on service)(task := after)
    \<rparr>)"
| respond: "\<lbrakk>
      service_reachable service;
      history \<in> publications_committed (service_abstract service);
      task = task_of (client_of service) history;
      task \<notin> responded (client_of service)
    \<rbrakk> \<Longrightarrow>
    service_reachable (service\<lparr>
      service_events := insert (Respond task) (service_events service),
      service_before := insert (Commit history, Respond task) (service_before service)
    \<rparr>)"
| call_other: "\<lbrakk>
      service_reachable service;
      \<And>leader new_term version new_value new_config previous_config.
        action
        = Java_Handle_Client_Value leader new_term version new_value new_config previous_config \<Longrightarrow>
        java_call (service_java service) action = service_java service;
      java_call (service_java service) action \<noteq> service_java service \<longrightarrow>
        caller_contract initial_configuration (service_java service) action;
      linked initial_configuration (java_call (service_java service) action) next_abstract;
      abstract_moves initial_configuration (service_abstract service) next_abstract;
      publications_sent next_abstract = publications_sent (service_abstract service)
    \<rbrakk> \<Longrightarrow>
    service_reachable (service_move service (java_call (service_java service) action) next_abstract)"
| call_publish: "\<lbrakk>
      service_reachable service;
      action = Java_Handle_Client_Value leader new_term version new_value new_config previous_config;
      java_call (service_java service) action \<noteq> service_java service;
      caller_contract initial_configuration (service_java service) action;
      linked initial_configuration (java_call (service_java service) action) next_abstract;
      transition (service_abstract service) next_abstract;
      new_history \<notin> publications_sent (service_abstract service);
      publications_sent next_abstract = insert new_history (publications_sent (service_abstract service));
      position_of_tip_of new_history = publish_position new_term version;
      task \<in> invoked (client_of service) - executed (client_of service);
      new_value = update task (last_accepted_value (java_memory (service_java service) leader));
      tl new_history = publications_accepted (service_abstract service) leader
    \<rbrakk> \<Longrightarrow>
    service_reachable (service_publish
                           service
                           (java_call (service_java service) action)
                           next_abstract
                           new_term
                           version
                           new_value
                           (last_accepted_value (java_memory (service_java service) leader))
                           task)"

lemma unique_by_position:
  assumes "abstract_reachable abstract_state"
  assumes "first_history \<in> publications_sent abstract_state" "second_history \<in> publications_sent abstract_state"
  assumes "position_of_tip_of first_history = position_of_tip_of second_history"
  shows "first_history = second_history"
  using single_state.unique_publication[OF assms(1)] assms(2-4) by blast

text \<open>
  What holds of every reachable service. The Java state is linked to the abstract state, which is reachable. The
  events and tasks form a client in the sense of \<open>Linearizability\<close>.
\<close>

definition service_invariant :: "'task service_state \<Rightarrow> bool" where
  "service_invariant service \<longleftrightarrow>
    linked initial_configuration (service_java service) (service_abstract service)
    \<and> abstract_reachable (service_abstract service)
    \<and> client_reachable (client_of service)"

lemma move_task_at[simp]: "service_task_at (service_move service next_java next_abstract) position = service_task_at service position"
  by (simp add: service_move_def)

lemma move_abstract[simp]: "service_abstract (service_move service next_java next_abstract) = next_abstract"
  by (simp add: service_move_def)

lemma move_java[simp]: "service_java (service_move service next_java next_abstract) = next_java"
  by (simp add: service_move_def)

lemma move_value_at[simp]: "service_value_at (service_move service next_java next_abstract) position = service_value_at service position"
  by (simp add: service_move_def)

lemma move_base_at[simp]: "service_base_at (service_move service next_java next_abstract) position = service_base_at service position"
  by (simp add: service_move_def)

lemma move_depends_on[simp]: "service_depends_on (service_move service next_java next_abstract) = service_depends_on service"
  by (simp add: service_move_def)

lemma move_events[simp]: "service_events (service_move service next_java next_abstract) =
    service_events service
        \<union> {Publish history | history.
            history \<in> publications_sent next_abstract - publications_sent (service_abstract service)}
        \<union> {Commit history | history.
            history \<in> publications_committed next_abstract - publications_committed (service_abstract service)}"
  by (simp add: service_move_def)

lemma move_before[simp]: "service_before (service_move service next_java next_abstract) =
    service_before service
        \<union> {(Invoke (service_task_at service (position_of_tip_of history)), Publish history) | history.
            history \<in> publications_sent next_abstract - publications_sent (service_abstract service)}
        \<union> {(Publish (tl history), Publish history) | history.
            history \<in> publications_sent next_abstract - publications_sent (service_abstract service)
                                                     \<and> tl history \<noteq> []}
        \<union> {(Publish history, Commit history) | history.
            history \<in> publications_committed next_abstract - publications_committed (service_abstract service)}"
  by (simp add: service_move_def)

lemma client_of_move:
  "client_of (service_move service next_java next_abstract) =
    \<lparr>
      system     = next_abstract,
      events     = service_events service
          \<union> {Publish history | history.
              history \<in> publications_sent next_abstract - publications_sent (service_abstract service)}
          \<union> {Commit history | history.
              history \<in> publications_committed next_abstract - publications_committed (service_abstract service)},
      before     = service_before service
          \<union> {(Invoke (service_task_at service (position_of_tip_of history)), Publish history) | history.
              history \<in> publications_sent next_abstract - publications_sent (service_abstract service)}
          \<union> {(Publish (tl history), Publish history) | history.
              history \<in> publications_sent next_abstract - publications_sent (service_abstract service)
                                                       \<and> tl history \<noteq> []}
          \<union> {(Publish history, Commit history) | history.
              history \<in> publications_committed next_abstract - publications_committed (service_abstract service)},
      task_of    = (\<lambda>history. if history \<in> publications_sent next_abstract
                             then service_task_at service (position_of_tip_of history) else undefined),
      depends_on = service_depends_on service
    \<rparr>"
  by (simp add: client_of_def fun_eq_iff move_task_at)

lemma service_invariant_boot:
  assumes "initial_configuration \<noteq> {}"
  shows "service_invariant \<lparr>
    service_java       = java_initial,
    service_abstract   = bootstrapped,
    service_events     = {},
    service_before     = {},
    service_task_at    = (\<lambda>_. undefined),
    service_value_at   = (\<lambda>_. initial_value),
    service_base_at    = (\<lambda>_. initial_value),
    service_depends_on = (\<lambda>_. {})
  \<rparr>"
proof -
  have "client_of \<lparr>
    service_java       = java_initial,
    service_abstract   = bootstrapped,
    service_events     = {},
    service_before     = {},
    service_task_at    = (\<lambda>_. undefined),
    service_value_at   = (\<lambda>_. initial_value),
    service_base_at    = (\<lambda>_. initial_value),
    service_depends_on = (\<lambda>_. {})
  \<rparr> = \<lparr>
    system     = bootstrapped,
    events     = {},
    before     = {},
    task_of    = (\<lambda>_. undefined),
    depends_on = (\<lambda>_. {})
  \<rparr>"
    by (simp add: client_of_def bootstrapped_def)
  note client = this
  show ?thesis unfolding service_invariant_def service_state.select_convs
  proof (intro conjI)
    show "linked initial_configuration (java_initial) bootstrapped" by (rule linked_initial)
    show "abstract_reachable bootstrapped" by (rule abstract_reachable.boot[OF assms])
    show "client_reachable (client_of \<lparr>
      service_java       = java_initial,
      service_abstract   = bootstrapped,
      service_events     = {},
      service_before     = {},
      service_task_at    = (\<lambda>_. undefined),
      service_value_at   = (\<lambda>_. initial_value),
      service_base_at    = (\<lambda>_. initial_value),
      service_depends_on = (\<lambda>_. {})
    \<rparr>)" unfolding client by (rule client_reachable.boot[OF assms])
  qed
qed

lemma service_invariant_invoke:
  assumes inv: "service_invariant service"
  assumes fresh: "task \<notin> invoked (client_of service)"
  assumes seen: "after \<subseteq> responded (client_of service)"
  shows "service_invariant (service\<lparr>
    service_events     := insert (Invoke task) (service_events service),
    service_before     := service_before service \<union> {(Respond earlier, Invoke task) | earlier. earlier \<in> after},
    service_depends_on := (service_depends_on service)(task := after)
  \<rparr>)"
proof -
  have client: "client_of (service\<lparr>
    service_events     := insert (Invoke task) (service_events service),
    service_before     := service_before service \<union> {(Respond earlier, Invoke task) | earlier. earlier \<in> after},
    service_depends_on := (service_depends_on service)(task := after)
  \<rparr>) =
    (client_of service)\<lparr>
      events     := insert (Invoke task) (events (client_of service)),
      before     := before (client_of service) \<union> {(Respond earlier, Invoke task) | earlier. earlier \<in> after},
      depends_on := (depends_on (client_of service))(task := after)
    \<rparr>"
    by (simp add: client_of_def fun_eq_iff)
  from inv have "client_reachable (client_of service)" unfolding service_invariant_def by blast
  from client_reachable.advance[OF this client_step.invoke[OF fresh seen client]]
  show ?thesis using inv unfolding service_invariant_def by simp
qed

lemma service_invariant_respond:
  assumes inv: "service_invariant service"
  assumes committed: "history \<in> publications_committed (service_abstract service)"
  assumes in_task: "task = task_of (client_of service) history"
  assumes fresh: "task \<notin> responded (client_of service)"
  shows "service_invariant (service\<lparr>
    service_events := insert (Respond task) (service_events service),
    service_before := insert (Commit history, Respond task) (service_before service)
  \<rparr>)"
proof -
  have client: "client_of (service\<lparr>
    service_events := insert (Respond task) (service_events service),
    service_before := insert (Commit history, Respond task) (service_before service)
  \<rparr>) =
    (client_of service)\<lparr>
      events := insert (Respond task) (events (client_of service)),
      before := insert (Commit history, Respond task) (before (client_of service))
    \<rparr>"
    by (simp add: client_of_def fun_eq_iff)
  from inv have "client_reachable (client_of service)" unfolding service_invariant_def by blast
  moreover have "history \<in> publications_committed (system (client_of service))"
    using committed by (simp add: client_of_def)
  ultimately show ?thesis using inv client_reachable.advance[OF _ client_step.respond[OF _ in_task fresh client]]
    unfolding service_invariant_def by simp
qed

text \<open>
  A chain of silent transitions publishes and commits nothing, so each is a step of the client, which sees no
  new events. This is how a restart looks to the client: the abstract node of a node that is not master-eligible
  catches up with its disk.
\<close>

lemma client_reachable_silent_chain:
  assumes client_ok: "client_reachable (client_of service)"
  assumes chain: "(silent_transition initial_configuration)\<^sup>*\<^sup>* (service_abstract service) next_abstract"
  shows "client_reachable (client_of (service_move service next_java next_abstract))"
  using chain
proof (induction rule: rtranclp_induct)
  case base
  have "client_of (service_move service next_java (service_abstract service)) = client_of service"
    by (simp add: client_of_def service_move_def fun_eq_iff)
  then show ?case using client_ok by simp
next
  case (step middle_state next_state)
  from silent_transitions_unchanged[OF step.hyps(1)]
  have sent_middle: "publications_sent middle_state = publications_sent (service_abstract service)"
    and committed_middle: "publications_committed middle_state = publications_committed (service_abstract service)" by blast+
  from step.hyps(2) have transition_step: "transition middle_state next_state"
    and sent_next: "publications_sent next_state = publications_sent middle_state"
    and committed_next: "publications_committed next_state = publications_committed middle_state"
    unfolding silent_transition_def by blast+
  have "client_step (client_of (service_move service next_java middle_state)) (client_of (service_move
                                                                                              service
                                                                                              next_java
                                                                                              next_state))"
  proof (rule client_step.step_system)
    show "transition (system (client_of (service_move service next_java middle_state)))
                     (system (client_of (service_move service next_java next_state)))"
      using transition_step by (simp add: client_of_def service_move_def)
    show "depends_on (client_of (service_move service next_java next_state))
          = depends_on (client_of (service_move service next_java middle_state))"
      by (simp add: client_of_def service_move_def)
    show "events (client_of (service_move service next_java next_state))
          = events (client_of (service_move service next_java middle_state))
            \<union> {Publish history | history.
                history \<in> publications_sent (system (client_of (service_move
                                                                    service
                                                                    next_java
                                                                    next_state)))
                          - publications_sent (system (client_of (service_move
                                                                      service
                                                                      next_java
                                                                      middle_state)))}
            \<union> {Commit history | history.
                history \<in> publications_committed (system (client_of (service_move
                                                                         service
                                                                         next_java
                                                                         next_state)))
                          - publications_committed (system (client_of (service_move
                                                                           service
                                                                           next_java
                                                                           middle_state)))}"
      using sent_middle sent_next committed_middle committed_next by (simp add: client_of_def service_move_def)
    show "before (client_of (service_move service next_java next_state))
          = before (client_of (service_move service next_java middle_state))
            \<union> {(Invoke (task_of (client_of (service_move service next_java next_state)) history), Publish history) | history.
                history \<in> publications_sent (system (client_of (service_move
                                                                    service
                                                                    next_java
                                                                    next_state)))
                          - publications_sent (system (client_of (service_move
                                                                      service
                                                                      next_java
                                                                      middle_state)))}
            \<union> {(Publish (tl history), Publish history) | history.
                history \<in> publications_sent (system (client_of (service_move
                                                                    service
                                                                    next_java
                                                                    next_state)))
                          - publications_sent (system (client_of (service_move
                                                                      service
                                                                      next_java
                                                                      middle_state)))
                                                         \<and> tl history \<noteq> []}
            \<union> {(Publish history, Commit history) | history.
                history \<in> publications_committed (system (client_of (service_move
                                                                         service
                                                                         next_java
                                                                         next_state)))
                          - publications_committed (system (client_of (service_move
                                                                           service
                                                                           next_java
                                                                           middle_state)))}"
      using sent_middle sent_next committed_middle committed_next by (simp add: client_of_def service_move_def)
    fix history
    assume "history \<in> publications_sent (system (client_of (service_move
                                                                service
                                                                next_java
                                                                next_state)))
                         - publications_sent (system (client_of (service_move
                                                                     service
                                                                     next_java
                                                                     middle_state)))"
    with sent_middle sent_next show "task_of (client_of (service_move service next_java next_state)) history
        \<in> invoked (client_of (service_move service next_java middle_state))
           - executed (client_of (service_move service next_java middle_state))"
      by (simp add: client_of_def service_move_def)
  next
    fix history
    assume "history \<notin> publications_sent (system (client_of (service_move
                                                                service
                                                                next_java
                                                                next_state)))
                          - publications_sent (system (client_of (service_move
                                                                      service
                                                                      next_java
                                                                      middle_state)))"
    show "task_of (client_of (service_move service next_java next_state)) history
        = task_of (client_of (service_move service next_java middle_state)) history"
      using sent_middle sent_next by (simp add: client_of_def service_move_def fun_eq_iff)
  qed
  from client_reachable.advance[OF step.IH this] show ?case .
qed

text \<open>
  A step of the Java model that does not publish. The abstract model publishes nothing either, so the tasks of the
  published histories are unchanged. The step is a stutter, one transition, or a chain of silent transitions.
\<close>

lemma service_invariant_move:
  assumes inv: "service_invariant service"
  assumes link: "linked initial_configuration next_java next_abstract"
  assumes step: "abstract_moves initial_configuration (service_abstract service) next_abstract"
  assumes same_sent: "publications_sent next_abstract = publications_sent (service_abstract service)"
  shows "service_invariant (service_move service next_java next_abstract)"
proof (cases "next_abstract = service_abstract service")
  case True
  have client: "client_of (service_move service next_java next_abstract) = client_of service"
    using True by (simp add: client_of_def fun_eq_iff)
  show ?thesis using inv link True client unfolding service_invariant_def by simp
next
  case False
  from inv have reach: "abstract_reachable (service_abstract service)"
    and client_ok: "client_reachable (client_of service)"
    unfolding service_invariant_def by blast+
  have next_reach: "abstract_reachable next_abstract" by (rule abstract_moves_reachable[OF reach step])
  from step False have moves: "transition (service_abstract service) next_abstract
                               \<or> (silent_transition initial_configuration)\<^sup>*\<^sup>* (service_abstract service) next_abstract"
    unfolding abstract_moves_def by simp
  show ?thesis
  proof (cases "transition (service_abstract service) next_abstract")
    case chain: False
    with moves have "(silent_transition initial_configuration)\<^sup>*\<^sup>* (service_abstract service) next_abstract" by simp
    from client_reachable_silent_chain[OF client_ok this]
    show ?thesis unfolding service_invariant_def using link next_reach by simp
  next
    case step: True
  have "client_step (client_of service) (client_of (service_move service next_java next_abstract))"
  proof (rule client_step.step_system)
    show "transition (system (client_of service)) (system (client_of (service_move
                                                                          service
                                                                          next_java
                                                                          next_abstract)))"
      using step by (simp add: client_of_def fun_eq_iff)
    show "depends_on (client_of (service_move service next_java next_abstract)) = depends_on (client_of service)"
      by (simp add: client_of_def)
    show "events (client_of (service_move service next_java next_abstract)) =
      events (client_of service)
        \<union> {Publish history | history.
            history \<in> publications_sent (system (client_of (service_move
                                                                service
                                                                next_java
                                                                next_abstract)))
                      - publications_sent (system (client_of service))}
        \<union> {Commit history | history.
            history \<in> publications_committed (system (client_of (service_move
                                                                     service
                                                                     next_java
                                                                     next_abstract)))
                      - publications_committed (system (client_of service))}"
      by (simp add: client_of_def fun_eq_iff)
    show "before (client_of (service_move service next_java next_abstract)) =
      before (client_of service)
        \<union> {(Invoke (task_of (client_of (service_move service next_java next_abstract)) history), Publish history) | history.
            history \<in> publications_sent (system (client_of (service_move
                                                                service
                                                                next_java
                                                                next_abstract)))
                      - publications_sent (system (client_of service))}
        \<union> {(Publish (tl history), Publish history) | history.
            history \<in> publications_sent (system (client_of (service_move
                                                                service
                                                                next_java
                                                                next_abstract)))
                      - publications_sent (system (client_of service))
                                                     \<and> tl history \<noteq> []}
        \<union> {(Publish history, Commit history) | history.
            history \<in> publications_committed (system (client_of (service_move
                                                                     service
                                                                     next_java
                                                                     next_abstract)))
                      - publications_committed (system (client_of service))}"
      using same_sent by (simp add: client_of_def)
    fix history
    assume new: "history \<in> publications_sent (system (client_of (service_move
                                                                     service
                                                                     next_java
                                                                     next_abstract)))
                         - publications_sent (system (client_of service))"
    with same_sent show "task_of (client_of (service_move service next_java next_abstract)) history
        \<in> invoked (client_of service) - executed (client_of service)"
      by (simp add: client_of_def)
  next
    fix history
    assume "history \<notin> publications_sent (system (client_of (service_move
                                                                service
                                                                next_java
                                                                next_abstract)))
                          - publications_sent (system (client_of service))"
    show "task_of (client_of (service_move service next_java next_abstract)) history
        = task_of (client_of service) history"
      using same_sent by (simp add: client_of_def fun_eq_iff)
  qed
  from client_reachable.advance[OF client_ok this]
  show ?thesis unfolding service_invariant_def using link next_reach by simp
  qed
qed

lemma publish_abstract[simp]: "service_abstract (service_publish
                                                     service
                                                     next_java
                                                     next_abstract
                                                     new_term
                                                     version
                                                     new_value
                                                     base
                                                     task)
                               =
                                next_abstract"
  by (simp add: service_publish_def)

lemma publish_java[simp]: "service_java (service_publish
                                             service
                                             next_java
                                             next_abstract
                                             new_term
                                             version
                                             new_value
                                             base
                                             task)
                           =
                            next_java"
  by (simp add: service_publish_def)

lemma publish_task_at[simp]:
  "service_task_at (service_publish
                        service
                        next_java
                        next_abstract
                        new_term
                        version
                        new_value
                        base
                        task) position
   =
    (if position = publish_position new_term version then task else service_task_at service position)"
  by (simp add: service_publish_def)

lemma publish_value_at[simp]:
  "service_value_at (service_publish
                         service
                         next_java
                         next_abstract
                         new_term
                         version
                         new_value
                         base
                         task) position
   =
    (if position = publish_position new_term version then new_value else service_value_at service position)"
  by (simp add: service_publish_def)

lemma publish_base_at[simp]:
  "service_base_at (service_publish
                        service
                        next_java
                        next_abstract
                        new_term
                        version
                        new_value
                        base
                        task) position
   =
    (if position = publish_position new_term version then base else service_base_at service position)"
  by (simp add: service_publish_def)

lemma publish_depends_on[simp]:
  "service_depends_on (service_publish
                           service
                           next_java
                           next_abstract
                           new_term
                           version
                           new_value
                           base
                           task)
   =
    service_depends_on service"
  by (simp add: service_publish_def)

lemma publish_events[simp]:
  "service_events (service_publish
                       service
                       next_java
                       next_abstract
                       new_term
                       version
                       new_value
                       base
                       task)
   =
    service_events (service_move service next_java next_abstract)"
  by (simp add: service_publish_def service_move_def)

lemma publish_before[simp]:
  "service_before (service_publish
                       service
                       next_java
                       next_abstract
                       new_term
                       version
                       new_value
                       base
                       task)
   =
    service_before service
        \<union> {(Invoke (if position_of_tip_of history = publish_position new_term version
                      then task else service_task_at service (position_of_tip_of history)), Publish history) | history.
            history \<in> publications_sent next_abstract - publications_sent (service_abstract service)}
        \<union> {(Publish (tl history), Publish history) | history.
            history \<in> publications_sent next_abstract - publications_sent (service_abstract service)
                                                     \<and> tl history \<noteq> []}
        \<union> {(Publish history, Commit history) | history.
            history \<in> publications_committed next_abstract - publications_committed (service_abstract service)}"
  by (simp add: service_publish_def service_move_def)

lemma service_invariant_publish:
  assumes inv: "service_invariant service"
  assumes link: "linked initial_configuration next_java next_abstract"
  assumes step: "transition (service_abstract service) next_abstract"
  assumes new: "new_history \<notin> publications_sent (service_abstract service)"
  assumes sent: "publications_sent next_abstract = insert new_history (publications_sent (service_abstract service))"
  assumes position: "position_of_tip_of new_history = publish_position new_term version"
  assumes fresh: "task \<in> invoked (client_of service) - executed (client_of service)"
  shows "service_invariant (service_publish
                                service
                                next_java
                                next_abstract
                                new_term
                                version
                                new_value
                                base
                                task)"
proof -
  from inv have reach: "abstract_reachable (service_abstract service)"
    and client_ok: "client_reachable (client_of service)"
    unfolding service_invariant_def by blast+
  have changed: "next_abstract \<noteq> service_abstract service" using new sent by auto
  have next_reach: "abstract_reachable next_abstract" by (rule abstract_reachable.advance[OF reach step])
  let ?next = "service_publish service next_java next_abstract new_term version new_value base task"
  have sent_new: "publications_sent next_abstract - publications_sent (service_abstract service) = {new_history}"
    using new sent by auto
  have other_position: "position_of_tip_of history \<noteq> publish_position new_term version"
    if "history \<in> publications_sent (service_abstract service)" for history
  proof
    assume "position_of_tip_of history = publish_position new_term version"
    with that sent position have "history = new_history"
      by (intro unique_by_position[OF next_reach]) auto
    with that new show False by blast
  qed
  have "client_step (client_of service) (client_of ?next)"
  proof (rule client_step.step_system)
    show "transition (system (client_of service)) (system (client_of ?next))"
      using step by (simp add: client_of_def)
    show "depends_on (client_of ?next) = depends_on (client_of service)" by (simp add: client_of_def)
    show "events (client_of ?next) =
      events (client_of service)
        \<union> {Publish history | history.
            history \<in> publications_sent (system (client_of ?next)) - publications_sent (system (client_of service))}
        \<union> {Commit history | history.
            history \<in> publications_committed (system (client_of ?next))
                      - publications_committed (system (client_of service))}"
      by (simp add: client_of_def)
    show "before (client_of ?next) =
      before (client_of service)
        \<union> {(Invoke (task_of (client_of ?next) history), Publish history) | history.
            history \<in> publications_sent (system (client_of ?next)) - publications_sent (system (client_of service))}
        \<union> {(Publish (tl history), Publish history) | history.
            history \<in> publications_sent (system (client_of ?next)) - publications_sent (system (client_of service))
                                                     \<and> tl history \<noteq> []}
        \<union> {(Publish history, Commit history) | history.
            history \<in> publications_committed (system (client_of ?next))
                      - publications_committed (system (client_of service))}"
      using sent_new sent position by (auto simp: client_of_def)
    fix history
    assume "history \<in> publications_sent (system (client_of ?next)) - publications_sent (system (client_of service))"
    then have "history = new_history" using sent_new by (simp add: client_of_def)
    then have "task_of (client_of ?next) history = task"
      using sent position by (simp add: client_of_def)
    then show "task_of (client_of ?next) history \<in> invoked (client_of service) - executed (client_of service)"
      using fresh by simp
  next
    fix history
    assume old: "history \<notin> publications_sent (system (client_of ?next)) - publications_sent (system (client_of service))"
    show "task_of (client_of ?next) history = task_of (client_of service) history"
    proof (cases "history \<in> publications_sent (service_abstract service)")
      case True
      with other_position have "position_of_tip_of history \<noteq> publish_position new_term version" by blast
      with True sent show ?thesis by (simp add: client_of_def)
    next
      case False
      with old sent show ?thesis by (simp add: client_of_def)
    qed
  qed
  from client_reachable.advance[OF client_ok this]
  show ?thesis unfolding service_invariant_def using link next_reach by simp
qed

theorem service_reachable_invariant:
  assumes "service_reachable service"
  shows "service_invariant service"
  using assms
proof induction
  case boot
  then show ?case by (intro service_invariant_boot) simp
next
  case (invoke service task)
  show ?case by (rule service_invariant_invoke[OF invoke.IH invoke.hyps(2,3)])
next
  case (respond service history task)
  show ?case by (rule service_invariant_respond[OF respond.IH respond.hyps(2,3,4)])
next
  case (call_other service action next_abstract)
  show ?case by (rule service_invariant_move[OF call_other.IH call_other.hyps(4,5,6)])
next
  case (call_publish service action leader new_term version new_value new_config previous_config next_abstract new_history task)
  show ?case
    by (rule service_invariant_publish[OF call_publish.IH call_publish.hyps(5,6,7,8,9,10)])
qed

section \<open>Every service is linearizable\<close>

text \<open>
  The client layer of every reachable service is reachable in the sense of \<open>Linearizability\<close>, so each execution has a
  linearization: the updates are totally ordered, every update that succeeded is in the order, the order respects the
  dependencies that clients declared (an update that a client had seen succeed comes before the one that it then submits),
  and for every history that the service has published and that is followed by a committed one, the order begins with the
  updates of that history.
\<close>

theorem service_linearizable:
  assumes "service_reachable service"
  shows "\<exists>order. distinct order
                 \<and> (\<forall>task. Respond task \<in> service_events service \<longrightarrow> task \<in> set order)
                 \<and> (\<forall>task\<in>set order. task \<in> invoked (client_of service))
                 \<and> (\<forall>first second. first \<in> service_depends_on service second
                                   \<and> second \<in> set order \<longrightarrow>
                     before_in order first second)
                 \<and> (\<forall>history. effectively_committed (service_abstract service) history \<longrightarrow>
                     (\<exists>rest. order = tasks_of (client_of service) history @ rest))"
proof -
  have "client_reachable (client_of service)"
    using service_reachable_invariant[OF assms] unfolding service_invariant_def by blast
  from linearizable[OF this] show ?thesis by (simp add: client_of_def)
qed

text \<open>
  The Java state of every reachable service is a reachable state of the Java model, so its safety properties
  (\<open>Safety\<close>) hold of it.
\<close>

theorem service_java_reachable:
  assumes "service_reachable service"
  shows "java_reachable initial_configuration (service_java service)"
  using assms
proof induction
  case boot
  then show ?case by (simp add: java_reachable.init)
next
  case (invoke service task)
  then show ?case by simp
next
  case (respond service history task)
  then show ?case by simp
next
  case (call_other service action next_abstract)
  show ?case unfolding move_java by (rule java_reachable.advance[OF call_other.IH call_other.hyps(3)])
next
  case (call_publish service action leader new_term version new_value new_config previous_config next_abstract new_history task)
  show ?case unfolding publish_java
    by (rule java_reachable.advance[OF call_publish.IH]) (simp add: call_publish.hyps(4))
qed

section \<open>Every call of the Java model can be taken by the service\<close>

text \<open>
  The service does not restrict the Java model beyond the obligation on the task of a publishing call: every call
  that respects the caller contract, other than a call to \<open>handleClientValue\<close> that changes the state, is taken by
  some step of the service, and so is a call to \<open>handleClientValue\<close> whose task and value satisfy the obligation.
\<close>

theorem service_call_other_possible:
  assumes running: "service_reachable service"
  assumes not_publish: "\<And>leader new_term version new_value new_config previous_config.
    action = Java_Handle_Client_Value leader new_term version new_value new_config previous_config \<Longrightarrow>
    java_call (service_java service) action = service_java service"
  assumes contract: "java_call (service_java service) action \<noteq> service_java service \<longrightarrow>
    caller_contract initial_configuration (service_java service) action"
  shows "\<exists>next_service. service_reachable next_service
                        \<and> service_java next_service = java_call (service_java service) action"
proof (cases "java_call (service_java service) action = service_java service")
  case True
  then show ?thesis using running by auto
next
  case False
  from service_reachable_invariant[OF running] have inv: "service_invariant service" .
  then have reach_abstract: "abstract_reachable (service_abstract service)"
    and link: "linked initial_configuration (service_java service) (service_abstract service)"
    unfolding service_invariant_def by blast+
  interpret simulation initial_configuration "service_java service" "service_abstract service"
    by (unfold_locales) (use abstract_reachable_nonempty[OF reach_abstract] reach_abstract link in auto)
  from simulate_call[OF contract[rule_format, OF False]]
  obtain next_abstract where
    all: "abstract_moves initial_configuration (service_abstract service) next_abstract
          \<and> linked initial_configuration (java_call (service_java service) action) next_abstract
          \<and> ((\<forall>leader new_term version new_value new_config previous_config.
                action = Java_Handle_Client_Value
                             leader
                             new_term
                             version
                             new_value
                             new_config
                             previous_config \<longrightarrow>
                java_call (service_java service) action = service_java service) \<longrightarrow>
              publications_sent next_abstract = publications_sent (service_abstract service))"
    by (rule exE)
  from all have step: "abstract_moves initial_configuration (service_abstract service) next_abstract"
    and next_link: "linked
                        initial_configuration
                        (java_call (service_java service) action)
                        next_abstract"
    and same_sent': "(\<forall>leader new_term version new_value new_config previous_config.
          action
          = Java_Handle_Client_Value leader new_term version new_value new_config previous_config \<longrightarrow>
          java_call (service_java service) action = service_java service) \<longrightarrow>
        publications_sent next_abstract = publications_sent (service_abstract service)"
    by (rule conjunct1, rule conjunct1[OF conjunct2], rule conjunct2[OF conjunct2])
  have same_sent: "publications_sent next_abstract = publications_sent (service_abstract service)"
  proof (rule mp[OF same_sent'])
    show "\<forall>leader new_term version new_value new_config previous_config.
        action
        = Java_Handle_Client_Value leader new_term version new_value new_config previous_config \<longrightarrow>
        java_call (service_java service) action = service_java service"
      by (intro allI impI) (rule not_publish, assumption)
  qed
  from service_reachable.call_other[OF running not_publish contract next_link step same_sent]
  show ?thesis by (intro exI[of _ "service_move
                                       service
                                       (java_call (service_java service) action)
                                       next_abstract"]) simp
qed

theorem service_call_publish_possible:
  assumes running: "service_reachable service"
  assumes action: "action = Java_Handle_Client_Value
                                leader
                                new_term
                                version
                                new_value
                                new_config
                                previous_config"
  assumes changed: "java_call (service_java service) action \<noteq> service_java service"
  assumes contract: "caller_contract initial_configuration (service_java service) action"
  assumes fresh: "task \<in> invoked (client_of service) - executed (client_of service)"
  assumes applied: "new_value = update task (last_accepted_value (java_memory (service_java service) leader))"
  shows "\<exists>next_service. service_reachable next_service
                        \<and> service_java next_service = java_call (service_java service) action"
proof -
  from service_reachable_invariant[OF running] have inv: "service_invariant service" .
  then have reach_abstract: "abstract_reachable (service_abstract service)"
    and link: "linked initial_configuration (service_java service) (service_abstract service)"
    unfolding service_invariant_def by blast+
  interpret simulation initial_configuration "service_java service" "service_abstract service"
    by (unfold_locales) (use abstract_reachable_nonempty[OF reach_abstract] reach_abstract link in auto)
  from simulate_handle_client_value[OF contract[unfolded action]] changed action
  obtain next_abstract new_history where
    step: "next_abstract = service_abstract service
           \<or> transition (service_abstract service) next_abstract"
    and next_link: "linked
                        initial_configuration
                        (java_call (service_java service) action)
                        next_abstract"
    and new: "new_history \<notin> publications_sent (service_abstract service)"
    and sent: "publications_sent next_abstract = insert new_history (publications_sent (service_abstract service))"
    and position: "position_of_tip_of new_history = publish_position new_term version"
    and parent: "tl new_history = publications_accepted (service_abstract service) leader"
    by (auto simp: publish_position_def)
  from step new sent have "transition (service_abstract service) next_abstract" by auto
  from service_reachable.call_publish[OF running action changed contract next_link this new sent position fresh applied parent]
  show ?thesis by auto
qed

section \<open>The values of the register\<close>

text \<open>
  A published history has a positive term, and a node that has accepted a history has accepted a published one.
\<close>

lemma sent_positive:
  assumes reach: "abstract_reachable abstract_state"
  assumes sent: "history \<in> publications_sent abstract_state"
  shows "0 < term_of_tip_of history"
proof -
  show ?thesis
    by (rule publication_positive[OF single_state.empty_history_unpublished_invariant[OF reach]
          single_state.published_terms_positive_invariant[OF reach] sent])
qed

lemma accepted_sent:
  assumes reach: "abstract_reachable abstract_state"
  assumes accepted: "publications_accepted abstract_state node \<noteq> []"
  shows "publications_accepted abstract_state node \<in> publications_sent abstract_state"
proof -
  show ?thesis
    using single_state.accepted_history_published[OF single_state.accepted_history_published_invariant[OF reach],
        of node] accepted by simp
qed

text \<open>
  The value of a master-eligible node whose accepted configuration is not the stale marker is the value of the history
  that the abstract model says it has accepted, and that history is the empty one or has a publish request in the
  messages. (A node that is restarted from the disk that a coordinating-only node replaced holds a placeholder
  value, together with the stale marker. Such a node can neither win an election nor lead.)
  This is where the value that a leader
  computes an update from is tied to the history that its publication extends. The published values are those of
  \<open>service_value_at\<close>.
\<close>

lemma node_value:
  assumes link: "linked initial_configuration java abstract_state"
  assumes reach: "abstract_reachable abstract_state"
  assumes published: "values_published java"
  assumes zero: "value_at position_zero = initial_value"
  assumes messages: "\<forall>destination sender request published_value.
    Publish_Msg sender destination request published_value \<in> java_messages java \<longrightarrow>
    value_at (publication_position request) = published_value
    \<and> (\<exists>parent. request # parent \<in> publications_sent abstract_state)"
  assumes master: "node_role (java_memory java node) = Master_Eligible"
  assumes real: "last_accepted_configuration (java_memory java node) \<noteq> stale_config"
  shows "last_accepted_value (java_memory java node) = value_at (position_of_tip_of (publications_accepted abstract_state node))"
    "publications_accepted abstract_state node = []
     \<or> (\<exists>destination sender value. Publish_Msg
                                       sender
                                       destination
                                       (hd (publications_accepted abstract_state node))
                                       value
                               \<in> java_messages java)"
proof -
  let ?memory = "java_memory java node"
  let ?accepted = "publications_accepted abstract_state node"
  have started: "java_started java node" by (rule java_started_of_role) (simp add: master)
  then have alive: "\<not> java_decommissioned java node" by simp
  have node_link: "node_link initial_configuration abstract_state node ?memory"
    by (rule linkedD(1)[OF link alive master])
  have tip: "normalized (last_accepted_position ?memory) = position_of_tip_of ?accepted"
    by (rule node_linkD(4)[OF node_link])
  from published have pair: "published_pair
                                 (java_messages java)
                                 (last_accepted_position ?memory)
                                 (last_accepted_value ?memory)"
    using published started held_pair_published[OF _ real] unfolding values_published_def by blast
  have both: "last_accepted_value ?memory = value_at (position_of_tip_of ?accepted)
              \<and> (?accepted = []
                 \<or> (\<exists>destination sender value. Publish_Msg sender destination (hd ?accepted) value \<in> java_messages java))"
  proof (cases "position_term (last_accepted_position ?memory) = 0
                \<and> last_accepted_value ?memory = initial_value")
    case True
    then have "position_of_tip_of ?accepted = position_zero" using tip by (simp add: normalized_def)
    then have empty: "?accepted = []"
    proof (cases "?accepted = []")
      case False
      from sent_positive[OF reach accepted_sent[OF reach False]] \<open>position_of_tip_of ?accepted = position_zero\<close> False
      show ?thesis by (cases ?accepted) auto
    qed simp
    with True zero show ?thesis by simp
  next
    case False
    with pair obtain destination sender request where
      message: "Publish_Msg sender destination request (last_accepted_value ?memory) \<in> java_messages java"
      and position: "publication_position request = last_accepted_position ?memory"
      unfolding published_pair_def by blast
    from messages[rule_format, OF message] obtain parent where
      valued: "value_at (publication_position request) = last_accepted_value ?memory"
      and request_sent: "request # parent \<in> publications_sent abstract_state" by blast
    have positive: "0 < position_term (last_accepted_position ?memory)"
      using sent_positive[OF reach request_sent] position by simp
    then have normal: "normalized (last_accepted_position ?memory) = last_accepted_position ?memory"
      by (simp add: normalized_def)
    with tip have tip_position: "position_of_tip_of ?accepted = last_accepted_position ?memory" by simp
    have nonempty: "?accepted \<noteq> []"
    proof
      assume "?accepted = []"
      with tip_position have "last_accepted_position ?memory = position_zero" by simp
      with positive show False by simp
    qed
    have "?accepted = request # parent"
      by (rule unique_by_position[OF reach accepted_sent[OF reach nonempty] request_sent])
         (simp add: tip_position position)
    with valued message tip_position position nonempty
    show ?thesis by auto
  qed
  from both show "last_accepted_value ?memory = value_at (position_of_tip_of ?accepted)"
    "?accepted = []
     \<or> (\<exists>destination sender value. Publish_Msg sender destination (hd ?accepted) value \<in> java_messages java)"
    by simp_all
qed

text \<open>
  The values of the register. Every publish request in the messages carries the value that its task gives when applied
  to the value that the leader computed it from, and that value is the value of the history that the request extends.
\<close>

definition message_values :: "'task service_state \<Rightarrow> bool" where
  "message_values service \<longleftrightarrow>
    (\<forall>destination sender request value.
      Publish_Msg sender destination request value \<in> java_messages (service_java service) \<longrightarrow>
        service_value_at service (publication_position request) = value
        \<and> value = update (service_task_at service (publication_position request))
                      (service_base_at service (publication_position request))
        \<and> (\<exists>parent. request # parent \<in> publications_sent (service_abstract service)
                    \<and> service_base_at service (publication_position request)
                        = service_value_at service (position_of_tip_of parent)
                    \<and> (parent = []
                       \<or> (\<exists>other_destination other_sender other_value.
              Publish_Msg other_sender other_destination (hd parent) other_value \<in> java_messages (service_java service)))))"

definition value_invariant :: "'task service_state \<Rightarrow> bool" where
  "value_invariant service \<longleftrightarrow>
    values_published (service_java service)
    \<and> service_value_at service position_zero = initial_value
    \<and> message_values service"

lemma value_invariant_boot:
  "value_invariant \<lparr>
    service_java       = java_initial,
    service_abstract   = bootstrapped,
    service_events     = {},
    service_before     = {},
    service_task_at    = (\<lambda>_. undefined),
    service_value_at   = (\<lambda>_. initial_value),
    service_base_at    = (\<lambda>_. initial_value),
    service_depends_on = (\<lambda>_. {})
  \<rparr>"
  unfolding value_invariant_def message_values_def
  using values_published_initial by (simp add: java_initial_def)

lemma value_invariant_invoke:
  assumes "value_invariant service"
  shows "value_invariant (service\<lparr>
    service_events     := insert (Invoke task) (service_events service),
    service_before     := service_before service \<union> {(Respond earlier, Invoke task) | earlier. earlier \<in> after},
    service_depends_on := (service_depends_on service)(task := after)
  \<rparr>)"
  using assms unfolding value_invariant_def message_values_def by simp

lemma value_invariant_respond:
  assumes "value_invariant service"
  shows "value_invariant (service\<lparr>
    service_events := insert (Respond task) (service_events service),
    service_before := insert (Commit history, Respond task) (service_before service)
  \<rparr>)"
  using assms unfolding value_invariant_def message_values_def by simp

lemma value_invariant_move:
  assumes inv: "service_invariant service"
  assumes value_inv: "value_invariant service"
  assumes not_publish: "\<And>leader new_term version new_value new_config previous_config.
    action = Java_Handle_Client_Value leader new_term version new_value new_config previous_config \<Longrightarrow>
    java_call (service_java service) action = service_java service"
  assumes contract: "java_call (service_java service) action \<noteq> service_java service \<longrightarrow>
    caller_contract initial_configuration (service_java service) action"
  assumes step: "abstract_moves initial_configuration (service_abstract service) next_abstract"
  shows "value_invariant (service_move
                              service
                              (java_call (service_java service) action)
                              next_abstract)"
proof -
  have grows: "publications_sent (service_abstract service) \<subseteq> publications_sent next_abstract"
    using abstract_moves_grows[OF step] unfolding grows_def by blast
  have mono: "java_messages (service_java service) \<subseteq> java_messages (java_call (service_java service) action)"
    by (rule call_messages_mono)
  from value_inv have published: "values_published (service_java service)"
    and zero: "service_value_at service position_zero = initial_value"
    and messages: "message_values service" unfolding value_invariant_def by blast+
  show ?thesis unfolding value_invariant_def
  proof (intro conjI)
    show "values_published (service_java (service_move
                                              service
                                              (java_call (service_java service) action)
                                              next_abstract))"
      using values_published_call[OF published contract] by simp
    show "service_value_at (service_move
                                service
                                (java_call (service_java service) action)
                                next_abstract) position_zero
          =
           initial_value"
      using zero by simp
    show "message_values (service_move
                              service
                              (java_call (service_java service) action)
                              next_abstract)"
      unfolding message_values_def
    proof (intro allI impI)
      fix destination sender request published_value
      assume "Publish_Msg sender destination request published_value
        \<in> java_messages (service_java (service_move
                                           service
                                           (java_call (service_java service) action)
                                           next_abstract))"
      then have old: "Publish_Msg sender destination request published_value \<in> java_messages (service_java service)"
        using call_no_publish_messages[OF not_publish] by simp
      from messages old obtain parent where facts:
        "service_value_at service (publication_position request) = published_value"
        "published_value = update (service_task_at service (publication_position request))
                               (service_base_at service (publication_position request))"
        "request # parent \<in> publications_sent (service_abstract service)"
        "service_base_at service (publication_position request) = service_value_at service (position_of_tip_of parent)"
        "parent = []
         \<or> (\<exists>other_destination other_sender other_value.
Publish_Msg other_sender other_destination (hd parent) other_value \<in> java_messages (service_java service))"unfolding message_values_def by blast
      then show "service_value_at (service_move
                                       service
                                       (java_call (service_java service) action)
                                       next_abstract)
            (publication_position request)
                 =
                  published_value
                 \<and> published_value = update (service_task_at (service_move
                                                                service
                                                                (java_call (service_java service) action)
                                                                next_abstract)
                                           (publication_position request))
                                         (service_base_at (service_move
                                                               service
                                                               (java_call (service_java service) action)
                                                               next_abstract)
                                           (publication_position request))
                 \<and> (\<exists>parent. request # parent \<in> publications_sent
                       (service_abstract (service_move
                                              service
                                              (java_call (service_java service) action)
                                              next_abstract))
                             \<and> service_base_at (service_move
                                                    service
                                                    (java_call (service_java service) action)
                                                    next_abstract)
                                 (publication_position request)
                               =
                                service_value_at (service_move
                                                      service
                                                      (java_call (service_java service) action)
                                                      next_abstract)
                                   (position_of_tip_of parent)
                             \<and> (parent = []
                                \<or> (\<exists>other_destination other_sender other_value.
                     Publish_Msg other_sender other_destination (hd parent) other_value
                       \<in> java_messages (service_java
                           (service_move
                                service
                                (java_call (service_java service) action)
                                next_abstract)))))"
        using grows mono by (auto 4 4)
    qed
  qed
qed

lemma value_invariant_publish:
  assumes inv: "service_invariant service"
  assumes value_inv: "value_invariant service"
  assumes action: "action = Java_Handle_Client_Value
                                leader
                                new_term
                                version
                                new_value
                                new_config
                                previous_config"
  assumes changed: "java_call (service_java service) action \<noteq> service_java service"
  assumes contract: "caller_contract initial_configuration (service_java service) action"
  assumes link: "linked
                     initial_configuration
                     (java_call (service_java service) action)
                     next_abstract"
  assumes step: "transition (service_abstract service) next_abstract"
  assumes new: "new_history \<notin> publications_sent (service_abstract service)"
  assumes sent: "publications_sent next_abstract = insert new_history (publications_sent (service_abstract service))"
  assumes position: "position_of_tip_of new_history = publish_position new_term version"
  assumes applied: "new_value = update task
                                    (last_accepted_value (java_memory (service_java service) leader))"
  assumes parent: "tl new_history = publications_accepted (service_abstract service) leader"
  shows "value_invariant (service_publish
                              service
                              (java_call (service_java service) action)
                              next_abstract
                              new_term
                              version
                              new_value
                              (last_accepted_value (java_memory (service_java service) leader))
                              task)"
proof -
  let ?java = "service_java service"
  let ?abstract = "service_abstract service"
  let ?leader_memory = "java_memory ?java leader"
  let ?position = "publish_position new_term version"
  let ?accepted = "publications_accepted ?abstract leader"
  let ?next = "service_publish
                   service
                   (java_call ?java action)
                   next_abstract
                   new_term
                   version
                   new_value
                   (last_accepted_value ?leader_memory)
                   task"
  from inv have old_link: "linked initial_configuration ?java ?abstract"
    and old_reach: "abstract_reachable ?abstract"
    unfolding service_invariant_def by blast+
  have next_reach: "abstract_reachable next_abstract" by (rule abstract_reachable.advance[OF old_reach step])
  from value_inv have published: "values_published ?java"
    and zero: "service_value_at service position_zero = initial_value"
    and messages: "message_values service" unfolding value_invariant_def by blast+
  have master: "node_role ?leader_memory = Master_Eligible" using contract action by (simp add: Let_def)
  have won: "election_won ?leader_memory"
  proof (rule ccontr)
    assume "\<not> election_won ?leader_memory"
    then have "java_call ?java action = ?java"
      unfolding action java_call.simps Let_def java_put_def by simp
    with changed show False by blast
  qed
  have real: "last_accepted_configuration ?leader_memory \<noteq> stale_config"
  proof -
    have alive: "\<not> java_decommissioned ?java leader" using won java_started_of_won by simp
    show ?thesis by (rule node_link_won_configurations(1)[OF linkedD(1)[OF old_link alive master] won])
  qed
  have new_sent: "new_history \<in> publications_sent next_abstract" using sent by simp
  have positive: "0 < new_term"
    using sent_positive[OF next_reach new_sent] position by (simp add: publish_position_def)
  then have not_zero: "?position \<noteq> position_zero" by (simp add: publish_position_def)
  have others_differ: "position_of_tip_of history \<noteq> ?position"
    if "history \<in> insert [] (publications_sent ?abstract)" for history
  proof
    assume same: "position_of_tip_of history = ?position"
    show False
    proof (cases "history = []")
      case True
      with same not_zero show False by simp
    next
      case False
      with that have "history \<in> publications_sent ?abstract" by simp
      with same position sent have "history = new_history"
        by (intro unique_by_position[OF next_reach]) auto
      with \<open>history \<in> publications_sent ?abstract\<close> new
      show False by blast
    qed
  qed
  have old_messages: "\<forall>destination sender request published_value.
      Publish_Msg sender destination request published_value \<in> java_messages ?java \<longrightarrow>
      service_value_at service (publication_position request) = published_value
      \<and> (\<exists>parent. request # parent \<in> publications_sent ?abstract)"
    using messages unfolding message_values_def by blast
  have leader_value: "last_accepted_value ?leader_memory = service_value_at service (position_of_tip_of ?accepted)"
    and leader_message: "?accepted = []
                         \<or> (\<exists>destination sender published_value. Publish_Msg
                                                                     sender
                                                                     destination
                                                                     (hd ?accepted)
                                                                     published_value \<in> java_messages ?java)"
    using node_value[where value_at = "service_value_at service", OF old_link old_reach published zero old_messages master real] by blast+
  have accepted_member: "?accepted \<in> insert [] (publications_sent ?abstract)"
    using accepted_sent[OF old_reach] by auto
  have mono: "java_messages ?java \<subseteq> java_messages (java_call ?java action)" by (rule call_messages_mono)
  show ?thesis unfolding value_invariant_def
  proof (intro conjI)
    show "values_published (service_java ?next)"
      using values_published_call[OF published, of action initial_configuration] contract by simp
    show "service_value_at ?next position_zero = initial_value" using zero not_zero by simp
    show "message_values ?next" unfolding message_values_def
    proof (intro allI impI)
      fix destination sender request published_value
      assume message: "Publish_Msg sender destination request published_value \<in> java_messages (service_java ?next)"
      then have message': "Publish_Msg sender destination request published_value \<in> java_messages (java_call ?java action)"
        by simp
      from call_client_value_messages[OF changed[unfolded action] message'[unfolded action]]
      show "service_value_at ?next (publication_position request) = published_value
            \<and> published_value = update (service_task_at ?next (publication_position request))
                                    (service_base_at ?next (publication_position request))
            \<and> (\<exists>parent. request # parent \<in> publications_sent (service_abstract ?next)
                        \<and> service_base_at ?next (publication_position request) = service_value_at ?next (position_of_tip_of parent)
                        \<and> (parent = []
                           \<or> (\<exists>other_destination other_sender other_value.
                  Publish_Msg other_sender other_destination (hd parent) other_value \<in> java_messages (service_java ?next))))"
      proof (rule disjE)
        assume old: "Publish_Msg sender destination request published_value \<in> java_messages ?java"
        from messages old obtain parent where facts:
          "service_value_at service (publication_position request) = published_value"
          "published_value = update (service_task_at service (publication_position request))
                                 (service_base_at service (publication_position request))"
          "request # parent \<in> publications_sent ?abstract"
          "service_base_at service (publication_position request) = service_value_at service (position_of_tip_of parent)"
          "parent = []
           \<or> (\<exists>other_destination other_sender other_value.
  Publish_Msg other_sender other_destination (hd parent) other_value \<in> java_messages ?java)"
          unfolding message_values_def by blast
        have request_differs: "publication_position request \<noteq> ?position"
          using others_differ[of "request # parent"] facts(3) by simp
        have closed: "parent_closed (publications_sent ?abstract)"
          by (rule single_state.publications_parent_closed[OF single_state.publications_parent_closed_invariant[OF old_reach]])
        have parent_member: "parent \<in> insert [] (publications_sent ?abstract)"
          using closed facts(3) unfolding parent_closed_def by blast
        have parent_differs: "position_of_tip_of parent \<noteq> ?position" by (rule others_differ[OF parent_member])
        have first: "service_value_at ?next (publication_position request) = published_value"
          using facts(1) request_differs by simp
        have second: "published_value = update (service_task_at ?next (publication_position request))
                                            (service_base_at ?next (publication_position request))"
          using facts(2) request_differs by simp
        have third: "\<exists>parent. request # parent \<in> publications_sent (service_abstract ?next)
                              \<and> service_base_at ?next (publication_position request) = service_value_at ?next (position_of_tip_of parent)
                              \<and> (parent = []
                                 \<or> (\<exists>other_destination other_sender other_value.
                        Publish_Msg other_sender other_destination (hd parent) other_value \<in> java_messages (service_java ?next)))"
          proof (intro exI[of _ parent] conjI)
            show "request # parent \<in> publications_sent (service_abstract ?next)" using facts(3) sent by simp
            show "service_base_at ?next (publication_position request) = service_value_at ?next (position_of_tip_of parent)"
              using facts(4) request_differs parent_differs by simp
            show "parent = []
                  \<or> (\<exists>other_destination other_sender other_value.
        Publish_Msg other_sender other_destination (hd parent) other_value \<in> java_messages (service_java ?next))"
              using facts(5) mono by auto
          qed
        show ?thesis using first second third by blast
      next
        assume "\<exists>other_destination other_sender. Publish_Msg
                                                     sender
                                                     destination
                                                     request
                                                     published_value
                                                 =
          Publish_Msg
              other_sender
              other_destination
              \<lparr>
                publication_position        = \<lparr>position_term = new_term, position_version = version\<rparr>,
                publication_owner           = leader,
                publication_config          = new_config,
                publication_previous_config = previous_config
              \<rparr>
              new_value"
        then have request: "request = \<lparr>
          publication_position        = \<lparr>position_term = new_term, position_version = version\<rparr>,
          publication_owner           = leader,
          publication_config          = new_config,
          publication_previous_config = previous_config
        \<rparr>" and same_value: "published_value = new_value" by auto
        have request_position: "publication_position request = ?position"
          using request by (simp add: publish_position_def)
        have wire: "wire_link next_abstract (Publish_Msg sender destination request published_value)"
          by (rule linkedD(3)[OF link message'])
        then obtain parent where request_sent: "request # parent \<in> publications_sent next_abstract"
          by (simp only: wire_link.simps) blast
        have "request # parent = new_history"
          by (rule unique_by_position[OF next_reach request_sent new_sent])
             (simp add: position request_position)
        with parent have parent_is: "parent = ?accepted" by (cases new_history) auto
        have accepted_differs: "position_of_tip_of ?accepted \<noteq> ?position" by (rule others_differ[OF accepted_member])
        have first: "service_value_at ?next (publication_position request) = published_value"
          using request_position same_value by simp
        have second: "published_value = update (service_task_at ?next (publication_position request))
                                            (service_base_at ?next (publication_position request))"
          using request_position same_value applied by simp
        have third: "\<exists>parent. request # parent \<in> publications_sent (service_abstract ?next)
                              \<and> service_base_at ?next (publication_position request) = service_value_at ?next (position_of_tip_of parent)
                              \<and> (parent = []
                                 \<or> (\<exists>other_destination other_sender other_value.
                        Publish_Msg other_sender other_destination (hd parent) other_value \<in> java_messages (service_java ?next)))"
          proof (intro exI[of _ ?accepted] conjI)
            show "request # ?accepted \<in> publications_sent (service_abstract ?next)"
              using request_sent parent_is by simp
            show "service_base_at ?next (publication_position request) = service_value_at ?next (position_of_tip_of ?accepted)"
              using request_position leader_value accepted_differs by simp
            show "?accepted = []
                  \<or> (\<exists>other_destination other_sender other_value.
     Publish_Msg other_sender other_destination (hd ?accepted) other_value \<in> java_messages (service_java ?next))"
              using leader_message mono by auto
          qed
        show ?thesis using first second third by blast
      qed
    qed
  qed
qed

theorem service_reachable_value_invariant:
  assumes "service_reachable service"
  shows "value_invariant service"
  using assms
proof induction
  case boot
  show ?case by (rule value_invariant_boot)
next
  case (invoke service task)
  show ?case by (rule value_invariant_invoke[OF invoke.IH])
next
  case (respond service history task)
  show ?case by (rule value_invariant_respond[OF respond.IH])
next
  case (call_other service action next_abstract)
  show ?case
    by (rule value_invariant_move[OF service_reachable_invariant[OF call_other.hyps(1)] call_other.IH
          call_other.hyps(2) call_other.hyps(3) call_other.hyps(5)])
next
  case (call_publish service action leader new_term version new_value new_config previous_config next_abstract new_history task)
  show ?case
    by (rule value_invariant_publish[OF service_reachable_invariant[OF call_publish.hyps(1)] call_publish.IH
          call_publish.hyps(2,3,4,5,6,7,8,9)])
       (use call_publish.hyps(11,12) in simp_all)
qed

text \<open>
  The value of every publish request is the result of applying, in the order of the linearization, the updates of all
  the publications up to and including it, starting from the initial value. A leader that applies a task to the value that
  it has accepted therefore computes the value that the sequence of updates before it determines.
\<close>

theorem service_published_value:
  assumes running: "service_reachable service"
  assumes message: "Publish_Msg sender destination request published_value \<in> java_messages (service_java service)"
  assumes sent: "request # parent \<in> publications_sent (service_abstract service)"
  shows "published_value
         = apply_updates update (tasks_of (client_of service) (request # parent)) initial_value"
proof -
  from service_reachable_invariant[OF running] have inv: "service_invariant service" .
  then have reach: "abstract_reachable (service_abstract service)" unfolding service_invariant_def by blast
  from service_reachable_value_invariant[OF running]
  have zero: "service_value_at service position_zero = initial_value"
    and messages: "message_values service" unfolding value_invariant_def by blast+
  have "\<forall>destination sender request published_value parent.
      Publish_Msg sender destination request published_value \<in> java_messages (service_java service)
      \<longrightarrow> request # parent \<in> publications_sent (service_abstract service)
      \<longrightarrow> published_value
        = apply_updates update (tasks_of (client_of service) (request # parent)) initial_value"
  proof (intro allI)
    fix destination sender request published_value parent
    show "Publish_Msg sender destination request published_value \<in> java_messages (service_java service)
      \<longrightarrow> request # parent \<in> publications_sent (service_abstract service)
      \<longrightarrow> published_value
        = apply_updates update (tasks_of (client_of service) (request # parent)) initial_value"
    proof (induction "length parent" arbitrary: sender destination request published_value parent rule: less_induct)
      case less
      show ?case
      proof (intro impI)
        assume message: "Publish_Msg sender destination request published_value \<in> java_messages (service_java service)"
        assume sent: "request # parent \<in> publications_sent (service_abstract service)"
        from messages message obtain parent0 where facts:
          "service_value_at service (publication_position request) = published_value"
          "published_value = update (service_task_at service (publication_position request))
                                 (service_base_at service (publication_position request))"
          "request # parent0 \<in> publications_sent (service_abstract service)"
          "service_base_at service (publication_position request) = service_value_at service (position_of_tip_of parent0)"
          "parent0 = []
           \<or> (\<exists>other_destination other_sender other_value.
 Publish_Msg other_sender other_destination (hd parent0) other_value \<in> java_messages (service_java service))"
          unfolding message_values_def by blast
        have same: "request # parent0 = request # parent"
          by (rule unique_by_position[OF reach facts(3) sent]) simp
        then have parent_is: "parent0 = parent" by simp
        have carried: "task_of (client_of service) (request # parent) = service_task_at service (publication_position request)"
          using sent by (simp add: client_of_def)
        have tasks: "tasks_of (client_of service) (request # parent) =
            tasks_of (client_of service) parent @ [service_task_at service (publication_position request)]"
          using carried by simp
        show "published_value
              = apply_updates update (tasks_of (client_of service) (request # parent)) initial_value"
        proof (cases "parent = []")
          case True
          with facts(2,4) parent_is zero tasks show ?thesis by simp
        next
          case nonempty: False
          from nonempty facts(5) parent_is obtain other_sender other_destination other_value where
            parent_message: "Publish_Msg other_sender other_destination (hd parent) other_value \<in> java_messages (service_java service)"
            by auto
          obtain parent_request grandparent where parent_form: "parent = parent_request # grandparent"
            using nonempty by (cases parent) auto
          have parent_sent: "parent \<in> publications_sent (service_abstract service)"
          proof -
            have closed: "parent_closed (publications_sent (service_abstract service))"
              by (rule single_state.publications_parent_closed[OF single_state.publications_parent_closed_invariant[OF reach]])
            from closed sent have "parent \<in> insert [] (publications_sent (service_abstract service))"
              unfolding parent_closed_def by blast
            with nonempty show ?thesis by simp
          qed
          from parent_message parent_form have parent_message':
            "Publish_Msg other_sender other_destination parent_request other_value \<in> java_messages (service_java service)" by simp
          from less[of grandparent other_sender other_destination parent_request other_value] parent_form parent_message' parent_sent
          have previous: "other_value
                          = apply_updates update (tasks_of (client_of service) parent) initial_value" by simp
          from messages parent_message' obtain grandparent0 where
            "service_value_at service (publication_position parent_request) = other_value"
            unfolding message_values_def by blast
          then have "service_base_at service (publication_position request) = other_value"
            using facts(4) parent_is parent_form by simp
          with facts(2) previous tasks show ?thesis by (simp add: apply_updates_append)
        qed
      qed
    qed
  qed
  then show ?thesis using message sent by blast
qed

text \<open>
  The value that a master-eligible node holds, when its accepted configuration is not the stale marker, is the result of
  applying the updates of the history that it has accepted, in the order of the linearization, to the initial value.
\<close>

theorem service_node_value:
  assumes running: "service_reachable service"
  assumes master: "node_role (java_memory (service_java service) node) = Master_Eligible"
  assumes real: "last_accepted_configuration (java_memory (service_java service) node) \<noteq> stale_config"
  shows "last_accepted_value (java_memory (service_java service) node) =
    apply_updates
        update
        (tasks_of (client_of service) (publications_accepted (service_abstract service) node))
        initial_value"
proof -
  from service_reachable_invariant[OF running] have inv: "service_invariant service" .
  then have reach: "abstract_reachable (service_abstract service)"
    and link: "linked initial_configuration (service_java service) (service_abstract service)"
    unfolding service_invariant_def by blast+
  from service_reachable_value_invariant[OF running]
  have published: "values_published (service_java service)"
    and zero: "service_value_at service position_zero = initial_value"
    and messages: "message_values service" unfolding value_invariant_def by blast+
  have old_messages: "\<forall>destination sender request published_value.
      Publish_Msg sender destination request published_value \<in> java_messages (service_java service) \<longrightarrow>
      service_value_at service (publication_position request) = published_value
      \<and> (\<exists>parent. request # parent \<in> publications_sent (service_abstract service))"
    using messages unfolding message_values_def by blast
  let ?accepted = "publications_accepted (service_abstract service) node"
  have accepted_value: "last_accepted_value (java_memory (service_java service) node)
      = service_value_at service (position_of_tip_of ?accepted)"
    and message: "?accepted = []
                  \<or> (\<exists>destination sender published_value. Publish_Msg
                                                              sender
                                                              destination
                                                              (hd ?accepted)
                                                              published_value
                        \<in> java_messages (service_java service))"
    using node_value[where value_at = "service_value_at service", OF link reach published zero old_messages master real] by blast+
  show ?thesis
  proof (cases "?accepted = []")
    case True
    then show ?thesis using accepted_value zero by simp
  next
    case False
    with message obtain destination sender published_value where
      published_message: "Publish_Msg sender destination (hd ?accepted) published_value \<in> java_messages (service_java service)"
      by blast
    obtain request parent where form: "?accepted = request # parent" using False by (cases ?accepted) auto
    have sent: "?accepted \<in> publications_sent (service_abstract service)" by (rule accepted_sent[OF reach False])
    from service_published_value[OF running _ sent[unfolded form]] published_message form
    have "published_value
          = apply_updates update (tasks_of (client_of service) ?accepted) initial_value" by simp
    moreover from old_messages published_message have "service_value_at service (publication_position (hd ?accepted)) = published_value"
      by blast
    ultimately show ?thesis using accepted_value form by simp
  qed
qed

end

end
