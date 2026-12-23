theory Correctness
  imports Service
begin

section \<open>Correctness of the service\<close>

text \<open>
  The Java model offers a register that clients update atomically. A client submits an update, a function from the
  current value to the new value. The master takes a queued update, applies it to the value that it has accepted,
  publishes the result, and reports success to the update once the publication is committed. Each publication carries
  one update.
  \<open>Service\<close> runs the Java model together with such clients (\<open>service_reachable\<close>); everything about it that matters is
  stated below. The caller of the Java model respects the caller contract, and on a publishing call also
  \<^item> takes an update that has been invoked and not yet executed in any publication, and
  \<^item> publishes the value that the update gives when applied to the value that the leader has accepted.

  A success response is allowed once the abstract model has committed the publication that carries the update. The
  update path of \<open>MasterService\<close> that sees no change and reports success without publishing is not modelled, because it is
  unsafe.

  The sequential specification is a register holding a value, where an update replaces it by \<open>update task value\<close>.
  The value after a sequence of updates is \<open>apply_updates update tasks initial_value\<close>.

  This theory is meant to be read on its own. It first restates what a run of the service is and what the words in
  the theorems mean (the lemmas restate definitions and constructors, and are proved from them), then states the
  correctness theorems. Nothing in it needs the proofs of the other theories in this folder.
\<close>

context service
begin

subsection \<open>Vocabulary\<close>

text \<open>
  A \<^emph>\<open>run\<close> is a state of the service (\<open>service_reachable run\<close>). It consists of
  \<^item> the Java state (\<open>service_java run\<close>) and the abstract state that it is linked to (\<open>service_abstract run\<close>),
    which records, among other things, the histories that have been published and committed,
  \<^item> the events that have happened (\<open>service_events run\<close>): updates invoked and responded to, and histories published and
    committed, and which happened before which (\<open>service_before run\<close>), and
  \<^item> the update carried by each publication (\<open>service_task_at run\<close>) and the dependencies that each update
    declared (\<open>service_depends_on run\<close>).

  The \<^emph>\<open>client view\<close> \<open>client_of run\<close> collects the parts that clients can observe. The events and the relation \<open>service_before\<close>
  exist only to state the proofs, and they are only a partial order of causes: an invocation comes after the responses that it
  declares, a publication after the invocation of its task and the publication of its parent, a commit after its
  publication, and a response after the commit of the publication that carries its task. No theorem below mentions a
  time or a count of steps.

  An update is \<^emph>\<open>invoked\<close> if the client has submitted it, and \<^emph>\<open>responded\<close> if it has been told that it succeeded.
\<close>

lemma invoked_iff: "task \<in> invoked (client_of run) \<longleftrightarrow> Invoke task \<in> service_events run"
  by (simp add: invoked_def client_of_def)

lemma responded_iff: "task \<in> responded (client_of run) \<longleftrightarrow> Respond task \<in> service_events run"
  by (simp add: responded_def client_of_def)

text \<open>
  A history is the list of the publications that led to a state, newest first, and a history is an \<^emph>\<open>ancestor\<close> of another
  if it is a tail of it, that is, if the other is it with more publications on top.
\<close>

lemma ancestor_of_iff: "ancestor_of earlier later \<longleftrightarrow> (\<exists>newer. later = newer @ earlier)"
  by (simp add: suffix_def)

text \<open>
  Every published history carries exactly one update, the one recorded at its position (\<open>task_of\<close>). The updates
  that a history reflects (\<open>tasks_of\<close>) are those carried by its publications, oldest first. An update is \<^emph>\<open>executed\<close> if
  some published history carries it.
\<close>

lemma task_of_published:
  "history \<in> publications_sent (service_abstract run) \<Longrightarrow>
    task_of (client_of run) history = service_task_at run (position_of_tip_of history)"
  by (simp add: client_of_def)

lemma tasks_of_empty: "tasks_of (client_of run) [] = []"
  by simp

lemma tasks_of_publication:
  "tasks_of (client_of run) (request # parent) =
    tasks_of (client_of run) parent @ [task_of (client_of run) (request # parent)]"
  by simp

lemma executed_iff:
  "task \<in> executed (client_of run) \<longleftrightarrow>
    (\<exists>history\<in>publications_sent (service_abstract run). task = task_of (client_of run) history)"
  by (simp add: executed_def client_of_def)

text \<open>
  The value that a sequence of updates gives is found by applying them in turn, starting from the initial value.
\<close>

lemma apply_updates_empty: "apply_updates update [] value = value"
  by simp

lemma apply_updates_step: "apply_updates update (task # tasks) value
                           = apply_updates update tasks (update task value)"
  by (simp add: apply_updates_def)

text \<open>
  A history is \<^emph>\<open>effectively committed\<close> if it is empty or an ancestor of a committed history. Such a history is a state that
  the register went through, even if only a later history was committed, because the committed one was built from it.
\<close>

lemma effectively_committed_iff:
  "effectively_committed (service_abstract run) history \<longleftrightarrow>
    history = []
    \<or> (\<exists>committed\<in>publications_committed (service_abstract run). ancestor_of history committed)"
  by (simp add: effectively_committed_def)

subsection \<open>The steps of a run\<close>

text \<open>
  A run starts from the initial state of the Java model, with nothing published, and takes any number of the steps
  below. These are the introduction rules of \<open>service_reachable\<close>.
\<close>

text \<open>
  \<^bold>\<open>Submitting an update.\<close> A client submits a task that has not been invoked before, and declares the updates that it has
  seen succeed. They must all have been responded to already.
\<close>

lemma register_submit:
  assumes "service_reachable run"
  assumes "task \<notin> invoked (client_of run)"
  assumes "after \<subseteq> responded (client_of run)"
  shows "service_reachable (run\<lparr>
    service_events     := insert (Invoke task) (service_events run),
    service_before     := service_before run \<union> {(Respond earlier, Invoke task) | earlier. earlier \<in> after},
    service_depends_on := (service_depends_on run)(task := after)
  \<rparr>)"
  by (rule service_reachable.invoke[OF assms])

text \<open>
  \<^bold>\<open>Reporting success.\<close> The client is told, once, that a task succeeded once a history that carries it has been committed.
\<close>

lemma register_respond:
  assumes "service_reachable run"
  assumes "history \<in> publications_committed (service_abstract run)"
  assumes "task = task_of (client_of run) history"
  assumes "task \<notin> responded (client_of run)"
  shows "service_reachable (run\<lparr>
    service_events := insert (Respond task) (service_events run),
    service_before := insert (Commit history, Respond task) (service_before run)
  \<rparr>)"
  by (rule service_reachable.respond[OF assms])

text \<open>
  \<^bold>\<open>A call of the Java model.\<close> Any call that respects the caller contract, other than a call to \<open>handleClientValue\<close> that
  changes the state, takes a Java step. The abstract state that the new Java state is linked to is the old one or
  follows from it by one transition of the abstract model, and the run records it.
  Such a call publishes nothing, so every published history keeps the update that it carries.
\<close>

lemma register_call:
  assumes "service_reachable run"
  assumes "\<And>leader new_term version new_value new_config previous_config.
    action = Java_Handle_Client_Value leader new_term version new_value new_config previous_config \<Longrightarrow>
    java_call (service_java run) action = service_java run"
  assumes "java_call (service_java run) action \<noteq> service_java run \<longrightarrow>
    caller_contract initial_configuration (service_java run) action"
  assumes "linked initial_configuration (java_call (service_java run) action) next_abstract"
  assumes "abstract_moves initial_configuration (service_abstract run) next_abstract"
  assumes "publications_sent next_abstract = publications_sent (service_abstract run)"
  obtains next_run where
    "service_reachable next_run"
    "service_java next_run = java_call (service_java run) action"
    "service_abstract next_run = next_abstract"
proof
  show "service_reachable (service_move run (java_call (service_java run) action) next_abstract)"
    by (rule service_reachable.call_other[OF assms])
qed simp_all

text \<open>
  \<^bold>\<open>A call that publishes.\<close> A call to \<open>handleClientValue\<close> that changes the state publishes a new history. The caller
  chooses one \<^emph>\<open>task\<close> that was invoked and is not in any published history. The new value is the task applied to the
  value that the leader has accepted, so each update is computed from the value that it extends. The abstract model gains exactly one new history on top of the history that the leader has accepted.
\<close>

lemma register_publish:
  assumes "service_reachable run"
  assumes "action
           = Java_Handle_Client_Value leader new_term version new_value new_config previous_config"
  assumes "java_call (service_java run) action \<noteq> service_java run"
  assumes "caller_contract initial_configuration (service_java run) action"
  assumes "linked initial_configuration (java_call (service_java run) action) next_abstract"
  assumes "transition (service_abstract run) next_abstract"
  assumes "new_history \<notin> publications_sent (service_abstract run)"
  assumes "publications_sent next_abstract = insert new_history (publications_sent (service_abstract run))"
  assumes "position_of_tip_of new_history = publish_position new_term version"
  assumes "task \<in> invoked (client_of run) - executed (client_of run)"
  assumes "new_value = update task (last_accepted_value (java_memory (service_java run) leader))"
  assumes "tl new_history = publications_accepted (service_abstract run) leader"
  obtains next_run where
    "service_reachable next_run"
    "service_java next_run = java_call (service_java run) action"
    "service_abstract next_run = next_abstract"
proof
  show "service_reachable (service_publish
                               run
                               (java_call (service_java run) action)
                               next_abstract
                               new_term
                               version
                               new_value
                               (last_accepted_value (java_memory (service_java run) leader))
                               task)"
    by (rule service_reachable.call_publish[OF assms])
qed simp_all

subsection \<open>Causality\<close>

text \<open>
  The relation \<open>service_before\<close> never loops, so there is no event that is its own cause. A dependency that a client
  declared is always an edge: the response happened before the invocation.
\<close>

lemma causality_acyclic:
  assumes "service_reachable run"
  shows "(event, event) \<notin> (service_before run)\<^sup>+"
proof -
  have "client_reachable (client_of run)"
    using service_reachable_invariant[OF assms] unfolding service_invariant_def by blast
  from client_reachable_invariant[OF this] show ?thesis
    unfolding client_invariant_def causality_acyclic_def by (simp add: client_of_def)
qed

lemma dependency_happened_before:
  assumes "service_reachable run"
  assumes "earlier \<in> service_depends_on run task"
  shows "(Respond earlier, Invoke task) \<in> service_before run"
proof -
  have "client_reachable (client_of run)"
    using service_reachable_invariant[OF assms(1)] unfolding service_invariant_def by blast
  from client_reachable_dependencies[OF this] assms(2)
  show ?thesis
    unfolding dependencies_ok_def by (simp add: client_of_def)
qed

subsection \<open>The theorems\<close>

text \<open>
  \<^bold>\<open>Linearizability.\<close> Every reachable run has a single order of its updates in which
  \<^item> no update appears twice, and every update in it was invoked,
  \<^item> every update that got a success response appears,
  \<^item> an update comes before every update whose submitter declared it as a dependency (\<open>service_depends_on\<close>), and
  \<^item> every history that is committed, or is the ancestor of one, contributes its updates as a prefix.
  A submitter declares as dependencies the updates that it has seen succeed before it submits; the service accepts any
  such declaration, so the causality is whatever the clients observed, and nothing in the statement numbers the steps. Updates
  that failed may or may not appear, but only after the updates of every committed history.
\<close>

theorem register_linearizable:
  assumes "service_reachable run"
  obtains order where
    "distinct order"
    and "\<And>task. Respond task \<in> service_events run \<Longrightarrow> task \<in> set order"
    and "\<And>task. task \<in> set order \<Longrightarrow> task \<in> invoked (client_of run)"
    and "\<And>first second. first \<in> service_depends_on run second \<Longrightarrow> second \<in> set order \<Longrightarrow>
      before_in order first second"
    and "\<And>history. effectively_committed (service_abstract run) history \<Longrightarrow>
      \<exists>rest. order = tasks_of (client_of run) history @ rest"
  using service_linearizable[OF assms] by blast

text \<open>
  \<^bold>\<open>Values.\<close> The value in every publish request, and the value of every master-eligible node, is what the sequential
  specification gives for the updates of the corresponding history, in the order of the linearization.
\<close>

theorem register_published_values:
  assumes "service_reachable run"
  assumes "Publish_Msg sender destination request published_value \<in> java_messages (service_java run)"
  assumes "request # parent \<in> publications_sent (service_abstract run)"
  shows "published_value
         = apply_updates update (tasks_of (client_of run) (request # parent)) initial_value"
  by (rule service_published_value[OF assms])

theorem register_node_values:
  assumes "service_reachable run"
  assumes "node_role (java_memory (service_java run) node) = Master_Eligible"
  assumes "last_accepted_configuration (java_memory (service_java run) node) \<noteq> stale_config"
  shows "last_accepted_value (java_memory (service_java run) node) =
    apply_updates
        update
        (tasks_of (client_of run) (publications_accepted (service_abstract run) node))
        initial_value"
  by (rule service_node_value[OF assms])

text \<open>
  \<^bold>\<open>Faithfulness.\<close> The runs are those of the Java model: the Java state of every run is reachable
  (\<open>service_java_reachable\<close>), and every call that respects the contract is a step of the service
  (\<open>service_call_other_possible\<close>, \<open>service_call_publish_possible\<close>).
\<close>

end

end
