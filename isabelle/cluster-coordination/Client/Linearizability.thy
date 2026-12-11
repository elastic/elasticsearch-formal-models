theory Linearizability
  imports Committed_Chain
begin

section \<open>Linearizable updates\<close>

text \<open>
  The service offers atomic read-modify-write updates of a replicated value. A client submits an update (a task),
  the master computes the new value from the value that it has accepted, publishes it, and reports success once the
  publication is committed and the master has applied it. Every update goes through a publication, so there is no
  path on which an update succeeds without being committed. An update whose publication fails may or may not
  take effect, and the client then gets no success response.

  This theory adds the client's view to the abstract model, and proves that every execution is linearizable:
  there is a total order of the updates that took effect which respects the causality that clients saw, and in which
  each update is applied to the result of the one before. A client that submits an update declares the earlier updates
  that it has seen succeed (\<open>depends_on\<close>), and each of them comes before the new one in the order.

  The client's view is a ghost layer over the abstract model. Its state records
  \<^item> the abstract state of the system,
  \<^item> the events that have happened: a client invokes an update, the master publishes a history, a history is committed,
    and the master reports success of an update,
  \<^item> which events happened before which, as an explicit relation (\<open>before\<close>). A new event is only ever placed after events that
    have already happened, so the relation has no cycles. Nothing numbers the events or the time that they took: all the
    proofs reason about causes. An invocation comes after the responses that it declares. A publication comes after the
    invocation of the task that it carries and the publication of its parent. A commit comes after its publication, and a
    response after the commit of the publication that carries the task.
  \<^item> the update that each published history carries. The master applies one update to the state of a publication's
    parent to give the state of the publication. The function \<open>task_of\<close> is total; its value on a history that has
    not been published is irrelevant.

  A task is executed in at most one publication, which is a property of how the master service takes tasks from its
  queue. It is part of the definition of the layer. A client that retries submits a new task.
\<close>

datatype 'task client_event =
    Invoke 'task
  | Publish publication_history
  | Commit publication_history
  | Respond 'task

record 'task client_state =
  system :: abstract_state
  events :: "'task client_event set"
  before :: "('task client_event \<times> 'task client_event) set"
  task_of :: "publication_history \<Rightarrow> 'task"
  depends_on :: "'task \<Rightarrow> 'task set"

text \<open>
  Adding events that are placed after events that already exist cannot create a cycle in the \<open>before\<close> relation. Let
  \<open>R\<close> be the edges so far, among the existing events \<open>O\<close>, and \<open>N\<close> the new edges, from existing events to new ones \<open>F\<close>.
  A new event has no outgoing edge, so it cannot be on a cycle.
\<close>

lemma acyclic_extension:
  assumes old_edges: "old_edges_rel \<subseteq> old_events \<times> old_events"
  assumes old_acyclic: "\<forall>event. (event, event) \<notin> old_edges_rel\<^sup>+"
  assumes new_edges: "new_edges_rel \<subseteq> old_events \<times> fresh_events"
  assumes fresh: "old_events \<inter> fresh_events = {}"
  shows "\<forall>event. (event, event) \<notin> (old_edges_rel \<union> new_edges_rel)\<^sup>+"
proof -
  have path: "x \<in> old_events \<and> ((x, y) \<in> old_edges_rel\<^sup>+ \<or> y \<in> fresh_events)" if "(x, y) \<in> (old_edges_rel \<union> new_edges_rel)\<^sup>+" for x y
    using that
  proof (induction rule: trancl_induct)
    case (base y)
    then show ?case using old_edges new_edges by blast
  next
    case (step y z)
    from step.IH have source: "x \<in> old_events" and cases: "(x, y) \<in> old_edges_rel\<^sup>+
                                                           \<or> y \<in> fresh_events" by simp_all
    from cases show ?case
    proof
      assume "(x, y) \<in> old_edges_rel\<^sup>+"
      from step.hyps(2) show ?thesis
      proof
        assume "(y, z) \<in> old_edges_rel"
        with \<open>(x, y) \<in> old_edges_rel\<^sup>+\<close> source show ?thesis by (blast intro: trancl_into_trancl)
      next
        assume "(y, z) \<in> new_edges_rel"
        with new_edges source show ?thesis by blast
      qed
    next
      assume "y \<in> fresh_events"
      from step.hyps(2) have "y \<in> old_events" using old_edges new_edges by blast
      with \<open>y \<in> fresh_events\<close> fresh show ?thesis by blast
    qed
  qed
  show ?thesis
  proof (intro allI notI)
    fix event
    assume cycle: "(event, event) \<in> (old_edges_rel \<union> new_edges_rel)\<^sup>+"
    from path[OF cycle] have "event \<in> old_events" "(event, event) \<in> old_edges_rel\<^sup>+
                                                   \<or> event \<in> fresh_events" by simp_all
    with old_acyclic fresh show False by blast
  qed
qed

context abstract_model
begin

definition invoked :: "'task client_state \<Rightarrow> 'task set" where
  "invoked client = {task. Invoke task \<in> events client}"

definition responded :: "'task client_state \<Rightarrow> 'task set" where
  "responded client = {task. Respond task \<in> events client}"

definition executed :: "'task client_state \<Rightarrow> 'task set" where
  "executed client = {task. \<exists>history\<in>publications_sent (system client). task = task_of client history}"

text \<open>
  The tasks that the register state of a history reflects, oldest first: the updates carried by the publications on the
  way to it from the empty history.
\<close>

fun tasks_of :: "'task client_state \<Rightarrow> publication_history \<Rightarrow> 'task list" where
  "tasks_of client [] = []"
| "tasks_of client (request # parent) = tasks_of client parent @ [task_of client (request # parent)]"

inductive client_step :: "'task client_state \<Rightarrow> 'task client_state \<Rightarrow> bool" where
  invoke: "\<lbrakk>
      task \<notin> invoked client;
      after \<subseteq> responded client;
      client' = client\<lparr>
        events     := insert (Invoke task) (events client),
        before     := before client \<union> {(Respond earlier, Invoke task) | earlier. earlier \<in> after},
        depends_on := (depends_on client)(task := after)
      \<rparr>
    \<rbrakk> \<Longrightarrow> client_step client client'"
| respond: "\<lbrakk>
      history \<in> publications_committed (system client);
      task = task_of client history;
      task \<notin> responded client;
      client' = client\<lparr>
        events := insert (Respond task) (events client),
        before := insert (Commit history, Respond task) (before client)
      \<rparr>
    \<rbrakk> \<Longrightarrow> client_step client client'"
| step_system: "\<lbrakk>
      transition (system client) (system client');
      depends_on client' = depends_on client;
      events client' = events client
        \<union> {Publish history | history.
            history \<in> publications_sent (system client') - publications_sent (system client)}
        \<union> {Commit history | history.
            history \<in> publications_committed (system client') - publications_committed (system client)};
      before client' = before client
        \<union> {(Invoke (task_of client' history), Publish history) | history.
            history \<in> publications_sent (system client') - publications_sent (system client)}
        \<union> {(Publish (tl history), Publish history) | history.
            history \<in> publications_sent (system client') - publications_sent (system client)
                                                     \<and> tl history \<noteq> []}
        \<union> {(Publish history, Commit history) | history.
            history \<in> publications_committed (system client') - publications_committed (system client)};
      \<And>history. history \<in> publications_sent (system client') - publications_sent (system client) \<Longrightarrow>
        task_of client' history \<in> invoked client - executed client;
      \<And>history. history \<notin> publications_sent (system client') - publications_sent (system client) \<Longrightarrow>
        task_of client' history = task_of client history
    \<rbrakk> \<Longrightarrow> client_step client client'"

inductive client_reachable :: "'task client_state \<Rightarrow> bool" where
  boot: "initial_configuration \<noteq> {} \<Longrightarrow>
    client_reachable \<lparr>
      system     = bootstrapped,
      events     = {},
      before     = {},
      task_of    = (\<lambda>_. undefined),
      depends_on = (\<lambda>_. {})
    \<rparr>"
| advance: "\<lbrakk>client_reachable client; client_step client client'\<rbrakk> \<Longrightarrow> client_reachable client'"

lemma transition_grows_sent:
  assumes "transition abstract_state next_abstract_state"
  shows "publications_sent abstract_state \<subseteq> publications_sent next_abstract_state"
  using assms by (cases rule: transition.cases) auto


text \<open>
  A transition adds at most one history to the sent publications, and the parent of that history is a history that has
  already been sent, or the empty history.
\<close>

lemma transition_new_sent_unique:
  assumes "transition abstract_state next_abstract_state"
  assumes "first_history \<in> publications_sent next_abstract_state - publications_sent abstract_state"
  assumes "second_history \<in> publications_sent next_abstract_state - publications_sent abstract_state"
  shows "first_history = second_history"
  using assms by (cases rule: transition.cases) auto

lemma transition_new_committed_sent:
  assumes "transition abstract_state next_abstract_state"
  assumes "history \<in> publications_committed next_abstract_state - publications_committed abstract_state"
  shows "history \<in> publications_sent abstract_state"
  using assms by (cases rule: transition.cases) auto

lemma transition_new_sent_parent:
  assumes reach: "abstract_reachable abstract_state"
  assumes step: "transition abstract_state next_abstract_state"
  assumes new: "history \<in> publications_sent next_abstract_state - publications_sent abstract_state"
  shows "history \<noteq> [] \<and> tl history \<in> insert [] (publications_sent abstract_state)"
proof -
  interpret now: single_state initial_configuration abstract_state .
  from step new show ?thesis
  proof (cases rule: transition.cases)
    case (publish leader version new_config voters new_publication_history)
    with new have history: "history = new_publication_history" by auto
    have "publications_accepted abstract_state leader \<in> insert [] (publications_sent abstract_state)"
      using now.accepted_history_published[OF now.accepted_history_published_invariant[OF reach], of leader] .
    with publish(8) history show ?thesis by simp
  qed auto
qed


text \<open>
  The invariant of the client layer. The clauses are the following.
  \<^item> \<open>system_reachable\<close>: the abstract state is reachable.
  \<^item> \<open>edges_in_events\<close>: only events that have happened are related by \<open>before\<close>.
  \<^item> \<open>causality_acyclic\<close>: no event happened before itself.
  \<^item> \<open>events_match\<close>: a history has been published exactly when it has been sent, and committed exactly when
    it has been committed, by one event each.
  \<^item> \<open>tasks_invoked\<close>: the task that a published history carries was invoked before the history was published.
  \<^item> \<open>tasks_distinct\<close>: different published histories carry different tasks.
  \<^item> \<open>parents_first\<close>: the parent of a published history was published before it, or is empty.
  \<^item> \<open>responses_after_commits\<close>: every success response is for the task carried by a history that was committed,
    before the response.
  \<^item> \<open>commits_after_publications\<close>: every history that was committed was published before.
\<close>

definition edges_in_events :: "'task client_state \<Rightarrow> bool" where
  "edges_in_events client \<longleftrightarrow>
    (\<forall>earlier later. (earlier, later) \<in> before client \<longrightarrow> earlier \<in> events client
                                                        \<and> later \<in> events client)"

definition causality_acyclic :: "'task client_state \<Rightarrow> bool" where
  "causality_acyclic client \<longleftrightarrow> (\<forall>event. (event, event) \<notin> (before client)\<^sup>+)"

definition events_match :: "'task client_state \<Rightarrow> bool" where
  "events_match client \<longleftrightarrow>
    (\<forall>history. Publish history \<in> events client \<longleftrightarrow> history \<in> publications_sent (system client))
    \<and> (\<forall>history. Commit history \<in> events client \<longleftrightarrow> history \<in> publications_committed (system client))"

definition tasks_invoked :: "'task client_state \<Rightarrow> bool" where
  "tasks_invoked client \<longleftrightarrow>
    (\<forall>history\<in>publications_sent (system client).
      (Invoke (task_of client history), Publish history) \<in> before client)"

definition tasks_distinct :: "'task client_state \<Rightarrow> bool" where
  "tasks_distinct client \<longleftrightarrow>
    (\<forall>history\<in>publications_sent (system client). \<forall>other\<in>publications_sent (system client).
      other \<noteq> history \<longrightarrow> task_of client history \<noteq> task_of client other)"

definition parents_first :: "'task client_state \<Rightarrow> bool" where
  "parents_first client \<longleftrightarrow>
    (\<forall>history\<in>publications_sent (system client). tl history \<in> insert [] (publications_sent (system client))
                                                 \<and> (tl history \<noteq> [] \<longrightarrow> (Publish (tl history), Publish history) \<in> before client))"

definition responses_after_commits :: "'task client_state \<Rightarrow> bool" where
  "responses_after_commits client \<longleftrightarrow>
    (\<forall>task. Respond task \<in> events client \<longrightarrow>
      (\<exists>history\<in>publications_committed (system client). task = task_of client history
                                                        \<and> (Commit history, Respond task) \<in> before client))"

definition commits_after_publications :: "'task client_state \<Rightarrow> bool" where
  "commits_after_publications client \<longleftrightarrow>
    (\<forall>history. Commit history \<in> events client \<longrightarrow> (Publish history, Commit history) \<in> before client)"

definition client_invariant :: "'task client_state \<Rightarrow> bool" where
  "client_invariant client \<longleftrightarrow>
    abstract_reachable (system client)
    \<and> edges_in_events client
    \<and> causality_acyclic client
    \<and> events_match client
    \<and> tasks_invoked client
    \<and> tasks_distinct client
    \<and> parents_first client
    \<and> responses_after_commits client
    \<and> commits_after_publications client"

lemma client_invariantI:
  assumes "abstract_reachable (system client)"
  assumes "edges_in_events client"
  assumes "causality_acyclic client"
  assumes "events_match client"
  assumes "tasks_invoked client"
  assumes "tasks_distinct client"
  assumes "parents_first client"
  assumes "responses_after_commits client"
  assumes "commits_after_publications client"
  shows "client_invariant client"
  using assms unfolding client_invariant_def by blast

lemma client_invariant_clauses:
  assumes "client_invariant client"
  shows invariant_reach: "abstract_reachable (system client)"
    and invariant_edges: "edges_in_events client"
    and invariant_acyclic: "causality_acyclic client"
    and invariant_match: "events_match client"
    and invariant_tasks_invoked: "tasks_invoked client"
    and invariant_tasks_distinct: "tasks_distinct client"
    and invariant_parents: "parents_first client"
    and invariant_responses: "responses_after_commits client"
    and invariant_commits_published: "commits_after_publications client"
  using assms unfolding client_invariant_def by blast+

lemma client_invariant_boot:
  assumes "initial_configuration \<noteq> {}"
  shows "client_invariant \<lparr>
    system     = bootstrapped,
    events     = {},
    before     = {},
    task_of    = (\<lambda>_. undefined),
    depends_on = (\<lambda>_. {})
  \<rparr>"
  using assms abstract_reachable.boot unfolding client_invariant_def edges_in_events_def causality_acyclic_def
    events_match_def tasks_invoked_def tasks_distinct_def parents_first_def responses_after_commits_def
    commits_after_publications_def
  by (auto simp: bootstrapped_def)

text \<open>
  An invocation or a response adds one event, placed after events that have already happened, and leaves the system
  alone. A response is also placed after the commit of the history that carries its task.
\<close>

lemma client_invariant_extend:
  fixes client client' :: "'task client_state"
  assumes inv: "client_invariant client"
  assumes system: "system client' = system client"
  assumes tasks: "task_of client' = task_of client"
  assumes events: "events client' = insert new_event (events client)"
  assumes edges: "before client' = before client \<union> new_edges"
  assumes fresh: "new_event \<notin> events client"
  assumes placed: "new_edges \<subseteq> events client \<times> {new_event}"
  assumes not_publish: "\<And>history. new_event \<noteq> Publish history"
  assumes not_commit: "\<And>history. new_event \<noteq> Commit history"
  assumes response: "\<And>task. new_event = Respond task \<Longrightarrow>
    \<exists>history\<in>publications_committed (system client). task = task_of client history
                                                     \<and> (Commit history, Respond task) \<in> new_edges"
  shows "client_invariant client'"
proof (rule client_invariantI)
  show "abstract_reachable (system client')" using invariant_reach[OF inv] system by simp
  show "edges_in_events client'"
    using invariant_edges[OF inv] placed events edges unfolding edges_in_events_def by blast
  show "causality_acyclic client'"
  proof -
    have "\<forall>event. (event, event) \<notin> (before client \<union> new_edges)\<^sup>+"
      by (rule acyclic_extension[where old_events = "events client" and fresh_events = "{new_event}"])
         (use invariant_edges[OF inv] invariant_acyclic[OF inv] placed fresh
          in \<open>auto simp: edges_in_events_def causality_acyclic_def\<close>)
    then show ?thesis unfolding causality_acyclic_def using edges by simp
  qed
  have np: "\<And>history. Publish history \<noteq> new_event" using not_publish by metis
  have nc: "\<And>history. Commit history \<noteq> new_event" using not_commit by metis
  show "events_match client'"
    using invariant_match[OF inv] system events np nc unfolding events_match_def by simp
  show "tasks_invoked client'"
    using invariant_tasks_invoked[OF inv] system tasks edges unfolding tasks_invoked_def by auto
  show "tasks_distinct client'"
    using invariant_tasks_distinct[OF inv] system tasks unfolding tasks_distinct_def by simp
  show "parents_first client'"
    using invariant_parents[OF inv] system edges unfolding parents_first_def by auto
  show "responses_after_commits client'"
    unfolding responses_after_commits_def
  proof (intro allI impI)
    fix task
    assume "Respond task \<in> events client'"
    then have "Respond task \<in> events client \<or> new_event = Respond task" using events by auto
    then show "\<exists>history\<in>publications_committed (system client'). task = task_of client' history
                                                                 \<and> (Commit history, Respond task) \<in> before client'"
    proof
      assume "Respond task \<in> events client"
      from invariant_responses[OF inv, unfolded responses_after_commits_def, rule_format, OF this]
      show ?thesis using system tasks edges by auto
    next
      assume "new_event = Respond task"
      from response[OF this] show ?thesis using system tasks edges by auto
    qed
  qed
  show "commits_after_publications client'"
    using invariant_commits_published[OF inv] events nc edges unfolding commits_after_publications_def
    by auto
qed

lemma client_invariant_invoke:
  assumes inv: "client_invariant client"
  assumes fresh: "task \<notin> invoked client"
  assumes seen: "after \<subseteq> responded client"
  assumes step_eq: "client' = client\<lparr>
    events     := insert (Invoke task) (events client),
    before     := before client \<union> {(Respond earlier, Invoke task) | earlier. earlier \<in> after},
    depends_on := (depends_on client)(task := after)
  \<rparr>"
  shows "client_invariant client'"
proof (rule client_invariant_extend[where new_event = "Invoke task"
      and new_edges = "{(Respond earlier, Invoke task) | earlier. earlier \<in> after}"])
  show "client_invariant client" by fact
  show "system client' = system client" using step_eq by simp
  show "task_of client' = task_of client" using step_eq by simp
  show "events client' = insert (Invoke task) (events client)" using step_eq by simp
  show "before client' = before client \<union> {(Respond earlier, Invoke task) | earlier. earlier \<in> after}"
    using step_eq by simp
  show "Invoke task \<notin> events client" using fresh unfolding invoked_def by simp
  show "{(Respond earlier, Invoke task) | earlier. earlier \<in> after} \<subseteq> events client \<times> {Invoke task}"
    using seen unfolding responded_def by auto
  show "\<And>history. Invoke task \<noteq> Publish history" by simp
  show "\<And>history. Invoke task \<noteq> Commit history" by simp
  show "\<And>other. Invoke task = Respond other \<Longrightarrow>
    \<exists>history\<in>publications_committed (system client). other = task_of client history
                                                     \<and> (Commit history, Respond other) \<in> {(Respond earlier, Invoke task) | earlier. earlier \<in> after}" by simp
qed

lemma client_invariant_respond:
  assumes inv: "client_invariant client"
  assumes committed: "history \<in> publications_committed (system client)"
  assumes carried: "task = task_of client history"
  assumes fresh: "task \<notin> responded client"
  assumes step_eq: "client' = client\<lparr>
    events := insert (Respond task) (events client),
    before := insert (Commit history, Respond task) (before client)
  \<rparr>"
  shows "client_invariant client'"
proof (rule client_invariant_extend[where new_event = "Respond task" and new_edges = "{(Commit history, Respond task)}"])
  show "client_invariant client" by fact
  show "system client' = system client" using step_eq by simp
  show "task_of client' = task_of client" using step_eq by simp
  show "events client' = insert (Respond task) (events client)" using step_eq by simp
  show "before client' = before client \<union> {(Commit history, Respond task)}" using step_eq by simp
  show "Respond task \<notin> events client" using fresh unfolding responded_def by simp
  show "{(Commit history, Respond task)} \<subseteq> events client \<times> {Respond task}"
    using invariant_match[OF inv] committed unfolding events_match_def by simp
  show "\<And>other. Respond task \<noteq> Publish other" by simp
  show "\<And>other. Respond task \<noteq> Commit other" by simp
  have response_fact: "\<forall>other. Respond task = Respond other \<longrightarrow>
    (\<exists>owner\<in>publications_committed (system client). other = task_of client owner
                                                    \<and> (Commit owner, Respond other) \<in> {(Commit history, Respond task)})"
  proof (intro allI impI)
    fix other
    assume "Respond task = Respond other"
    then have same: "task = other" by simp
    show "\<exists>owner\<in>publications_committed (system client). other = task_of client owner
                                                         \<and> (Commit owner, Respond other) \<in> {(Commit history, Respond task)}"
      using committed carried same by auto
  qed
  show "\<And>other. Respond task = Respond other \<Longrightarrow>
    \<exists>owner\<in>publications_committed (system client). other = task_of client owner
                                                   \<and> (Commit owner, Respond other) \<in> {(Commit history, Respond task)}"
    by (rule response_fact[rule_format])
qed

text \<open>
  A transition of the abstract model publishes at most one history, which is placed after the invocation of the task that
  it carries and the publication of its parent, and commits histories, each placed after its publication.
\<close>

lemma client_invariant_system:
  fixes client client' :: "'task client_state"
  assumes inv: "client_invariant client"
  assumes tr: "transition (system client) (system client')"
  assumes events: "events client' = events client
        \<union> {Publish history | history.
            history \<in> publications_sent (system client') - publications_sent (system client)}
        \<union> {Commit history | history.
            history \<in> publications_committed (system client') - publications_committed (system client)}"
  assumes edges: "before client' = before client
        \<union> {(Invoke (task_of client' history), Publish history) | history.
            history \<in> publications_sent (system client') - publications_sent (system client)}
        \<union> {(Publish (tl history), Publish history) | history.
            history \<in> publications_sent (system client') - publications_sent (system client)
                                                     \<and> tl history \<noteq> []}
        \<union> {(Publish history, Commit history) | history.
            history \<in> publications_committed (system client') - publications_committed (system client)}"
  assumes new_task: "\<And>history. history \<in> publications_sent (system client') - publications_sent (system client) \<Longrightarrow>
        task_of client' history \<in> invoked client - executed client"
  assumes old_task: "\<And>history. history \<notin> publications_sent (system client') - publications_sent (system client) \<Longrightarrow>
        task_of client' history = task_of client history"
  shows "client_invariant client'"
proof -
  have reach: "abstract_reachable (system client)" using invariant_reach[OF inv] .
  interpret now: single_state initial_configuration "system client" .
  have sent_grows: "publications_sent (system client) \<subseteq> publications_sent (system client')"
    using transition_grows_sent[OF tr] .
  have committed_grows: "publications_committed (system client) \<subseteq> publications_committed (system client')"
    using transition_grows_committed[OF tr] .
  have committed_sent: "\<And>history. history \<in> publications_committed (system client) \<Longrightarrow>
      history \<in> publications_sent (system client)"
    using now.committed_published[OF now.committed_published_invariant[OF reach]] by blast
  from invariant_match[OF inv] have
    published_events: "\<And>history. Publish history \<in> events client \<longleftrightarrow> history \<in> publications_sent (system client)"
    and committed_events: "\<And>history. Commit history \<in> events client \<longleftrightarrow> history \<in> publications_committed (system client)"
    unfolding events_match_def by blast+
  let ?publish_edges = "{(Invoke (task_of client' history), Publish history :: 'task client_event) | history.
            history \<in> publications_sent (system client') - publications_sent (system client)}"
  let ?parent_edges = "{(Publish (tl history) :: 'task client_event, Publish history) | history.
            history \<in> publications_sent (system client') - publications_sent (system client)
                                                                                        \<and> tl history \<noteq> []}"
  let ?commit_edges = "{(Publish history :: 'task client_event, Commit history) | history.
            history \<in> publications_committed (system client') - publications_committed (system client)}"
  let ?new_edges = "?publish_edges \<union> ?parent_edges \<union> ?commit_edges"
  have edges': "before client' = before client \<union> ?new_edges" using edges by (simp add: Un_assoc)
  have old_event: "\<And>event. event \<in> events client \<Longrightarrow> event \<in> events client'" using events by auto
  have old_edge: "\<And>edge. edge \<in> before client \<Longrightarrow> edge \<in> before client'" using edges by auto
  have publish_event: "\<And>history. history \<in> publications_sent (system client') - publications_sent (system client) \<Longrightarrow>
      Publish history \<in> events client' \<and> Publish history \<notin> events client"
    using events published_events by auto
  have commit_event: "\<And>history. history \<in> publications_committed (system client') - publications_committed (system client) \<Longrightarrow>
      Commit history \<in> events client' \<and> Commit history \<notin> events client"
    using events committed_events by auto
  have new_parent: "\<And>history. history \<in> publications_sent (system client') - publications_sent (system client) \<Longrightarrow>
      tl history \<in> insert [] (publications_sent (system client))"
    using transition_new_sent_parent[OF reach tr] by blast
  have new_edges_placed: "?new_edges \<subseteq> events client \<times> (events client' - events client)"
  proof
    fix edge
    assume "edge \<in> ?new_edges"
    then consider
      history where "edge = (Invoke (task_of client' history), Publish history)"
        "history \<in> publications_sent (system client') - publications_sent (system client)"
    | history where "edge = (Publish (tl history), Publish history)"
        "history \<in> publications_sent (system client') - publications_sent (system client)" "tl history \<noteq> []"
    | history where "edge = (Publish history, Commit history)"
        "history \<in> publications_committed (system client') - publications_committed (system client)"
      by blast
    then show "edge \<in> events client \<times> (events client' - events client)"
    proof cases
      case 1
      from new_task[OF 1(2)] have "Invoke (task_of client' history) \<in> events client" unfolding invoked_def by simp
      with publish_event[OF 1(2)] 1(1) show ?thesis by simp
    next
      case 2
      from new_parent[OF 2(2)] 2(3) have "tl history \<in> publications_sent (system client)" by simp
      with published_events publish_event[OF 2(2)] 2(1)
      show ?thesis by simp
    next
      case 3
      from 3(2) have "history \<in> publications_sent (system client)"
        using transition_new_committed_sent[OF tr] by blast
      with published_events commit_event[OF 3(2)] 3(1)
      show ?thesis by simp
    qed
  qed
  show ?thesis
  proof (rule client_invariantI)
    show "abstract_reachable (system client')" using abstract_reachable.advance[OF reach tr] .
    show "edges_in_events client'"
      unfolding edges_in_events_def
    proof (intro allI impI)
      fix earlier later
      assume "(earlier, later) \<in> before client'"
      then have "(earlier, later) \<in> before client \<or> (earlier, later) \<in> ?new_edges" using edges' by simp
      then show "earlier \<in> events client' \<and> later \<in> events client'"
      proof
        assume "(earlier, later) \<in> before client"
        from invariant_edges[OF inv, unfolded edges_in_events_def, rule_format, OF this]
        show ?thesis
          using old_event by blast
      next
        assume "(earlier, later) \<in> ?new_edges"
        from subsetD[OF new_edges_placed this] show ?thesis using old_event by blast
      qed
    qed
    show "causality_acyclic client'"
    proof -
      have "\<forall>event. (event, event) \<notin> (before client \<union> ?new_edges)\<^sup>+"
        by (rule acyclic_extension[where old_events = "events client" and fresh_events = "events client' - events client"])
           (use invariant_edges[OF inv] invariant_acyclic[OF inv] new_edges_placed
            in \<open>auto simp: edges_in_events_def causality_acyclic_def\<close>)
      then show ?thesis unfolding causality_acyclic_def using edges' by simp
    qed
    show "events_match client'"
      unfolding events_match_def
    proof (intro conjI allI)
      fix history
      show "Publish history \<in> events client' \<longleftrightarrow> history \<in> publications_sent (system client')"
        using events published_events sent_grows by auto
      show "Commit history \<in> events client' \<longleftrightarrow> history \<in> publications_committed (system client')"
        using events committed_events committed_grows by auto
    qed
    show "tasks_invoked client'"
      unfolding tasks_invoked_def
    proof (intro ballI)
      fix history
      assume sent: "history \<in> publications_sent (system client')"
      show "(Invoke (task_of client' history), Publish history) \<in> before client'"
      proof (cases "history \<in> publications_sent (system client)")
        case True
        from old_task[of history] True have "task_of client' history = task_of client history" by simp
        with bspec[OF invariant_tasks_invoked[OF inv, unfolded tasks_invoked_def] True] old_edge
        show ?thesis by simp
      next
        case False
        with sent have "history \<in> publications_sent (system client') - publications_sent (system client)" by simp
        then show ?thesis using edges by auto
      qed
    qed
    show "tasks_distinct client'"
      unfolding tasks_distinct_def
    proof (intro ballI impI)
      fix history other
      assume sent: "history \<in> publications_sent (system client')"
        and other_sent: "other \<in> publications_sent (system client')" and different: "other \<noteq> history"
      show "task_of client' history \<noteq> task_of client' other"
      proof (cases "history \<in> publications_sent (system client)")
        case old_history: True
        with old_task have history_task: "task_of client' history = task_of client history" by simp
        show ?thesis
        proof (cases "other \<in> publications_sent (system client)")
          case old_other: True
          with old_task have "task_of client' other = task_of client other" by simp
          with history_task bspec[OF bspec[OF invariant_tasks_distinct[OF inv, unfolded tasks_distinct_def] old_history] old_other]
            different
          show ?thesis by simp
        next
          case new_other: False
          with other_sent have new: "other \<in> publications_sent (system client') - publications_sent (system client)" by simp
          from new_task[OF new] have "task_of client' other \<notin> executed client" by simp
          moreover have "task_of client history \<in> executed client" using old_history unfolding executed_def by blast
          ultimately show ?thesis using history_task by auto
        qed
      next
        case new_history: False
        with sent have new_history': "history \<in> publications_sent (system client') - publications_sent (system client)" by simp
        show ?thesis
        proof (cases "other \<in> publications_sent (system client)")
          case old_other: True
          with old_task have other_task: "task_of client' other = task_of client other" by simp
          from new_task[OF new_history'] have "task_of client' history \<notin> executed client" by simp
          moreover have "task_of client other \<in> executed client" using old_other unfolding executed_def by blast
          ultimately show ?thesis using other_task by auto
        next
          case new_other: False
          with other_sent have "other \<in> publications_sent (system client') - publications_sent (system client)" by simp
          from transition_new_sent_unique[OF tr new_history' this] different
          show ?thesis by simp
        qed
      qed
    qed
    show "parents_first client'"
      unfolding parents_first_def
    proof (intro ballI)
      fix history
      assume sent: "history \<in> publications_sent (system client')"
      show "tl history \<in> insert [] (publications_sent (system client'))
            \<and> (tl history \<noteq> [] \<longrightarrow> (Publish (tl history), Publish history) \<in> before client')"
      proof (cases "history \<in> publications_sent (system client)")
        case True
        from bspec[OF invariant_parents[OF inv, unfolded parents_first_def] True]
        have
          "tl history \<in> insert [] (publications_sent (system client))"
          "tl history \<noteq> [] \<longrightarrow> (Publish (tl history), Publish history) \<in> before client" by blast+
        then show ?thesis using sent_grows old_edge by blast
      next
        case False
        with sent have new: "history \<in> publications_sent (system client') - publications_sent (system client)" by simp
        from new_parent[OF new] have "tl history \<in> insert [] (publications_sent (system client'))" using sent_grows by blast
        moreover have "tl history \<noteq> [] \<longrightarrow> (Publish (tl history), Publish history) \<in> before client'"
          using new edges by auto
        ultimately show ?thesis by simp
      qed
    qed
    show "responses_after_commits client'"
      unfolding responses_after_commits_def
    proof (intro allI impI)
      fix task
      assume "Respond task \<in> events client'"
      then have "Respond task \<in> events client" using events by auto
      from invariant_responses[OF inv, unfolded responses_after_commits_def, rule_format, OF this]
      obtain history where
        committed: "history \<in> publications_committed (system client)" and carried: "task = task_of client history"
        and edge: "(Commit history, Respond task) \<in> before client" by blast
      have same_task: "task_of client' history = task_of client history"
        using old_task[of history] committed_sent[OF committed] by simp
      have committed': "history \<in> publications_committed (system client')" using committed committed_grows by blast
      have edge': "(Commit history, Respond task) \<in> before client'" by (rule old_edge[OF edge])
      have carried': "task = task_of client' history" using carried same_task by simp
      show "\<exists>owner\<in>publications_committed (system client'). task = task_of client' owner
                                                            \<and> (Commit owner, Respond task) \<in> before client'"
        using committed' edge' carried' by blast
    qed
    show "commits_after_publications client'"
      unfolding commits_after_publications_def
    proof (intro allI impI)
      fix history
      assume "Commit history \<in> events client'"
      then have "Commit history \<in> events client
                 \<or> history \<in> publications_committed (system client') - publications_committed (system client)" using events by auto
      then show "(Publish history, Commit history) \<in> before client'"
      proof
        assume "Commit history \<in> events client"
        from invariant_commits_published[OF inv, unfolded commits_after_publications_def, rule_format, OF this]
        show ?thesis using old_edge by blast
      next
        assume "history \<in> publications_committed (system client') - publications_committed (system client)"
        then show ?thesis using edges by auto
      qed
    qed
  qed
qed

lemma client_reachable_invariant:
  assumes reach: "client_reachable client"
  shows "client_invariant client"
  using assms
proof (induction rule: client_reachable.induct)
  case boot
  then show ?case using client_invariant_boot by blast
next
  case (advance client client')
  from advance.hyps(2) show ?case
  proof (cases rule: client_step.cases)
    case (invoke task after)
    show ?thesis by (rule client_invariant_invoke[OF advance.IH invoke(1,2,3)])
  next
    case (respond history task)
    show ?thesis by (rule client_invariant_respond[OF advance.IH respond(1,2,3,4)])
  next
    case step_system
    show ?thesis by (rule client_invariant_system[OF advance.IH step_system(1,3,4,5,6)])
  qed
qed

text \<open>
  The causality that a client sees. A client that submits an update says which earlier updates it has seen succeed
  (\<open>depends_on\<close>). Every such update's response happened before the new update's invocation.
\<close>

definition dependencies_ok :: "'task client_state \<Rightarrow> bool" where
  "dependencies_ok client \<longleftrightarrow>
    (\<forall>task earlier. earlier \<in> depends_on client task \<longrightarrow> (Respond earlier, Invoke task) \<in> before client)"

lemma client_reachable_dependencies:
  assumes reach: "client_reachable client"
  shows "dependencies_ok client"
  using reach
proof (induction rule: client_reachable.induct)
  case boot
  then show ?case by (simp add: dependencies_ok_def)
next
  case (advance client client')
  from advance.hyps(2) show ?case
  proof (cases rule: client_step.cases)
    case (invoke task after)
    show ?thesis unfolding dependencies_ok_def
    proof (intro allI impI)
      fix other earlier
      assume dependency: "earlier \<in> depends_on client' other"
      show "(Respond earlier, Invoke other) \<in> before client'"
      proof (cases "other = task")
        case True
        with dependency invoke show ?thesis by auto
      next
        case False
        with dependency invoke have "earlier \<in> depends_on client other" by simp
        from advance.IH[unfolded dependencies_ok_def, rule_format, OF this]
        show ?thesis using invoke by auto
      qed
    qed
  next
    case (respond history task)
    show ?thesis unfolding dependencies_ok_def
    proof (intro allI impI)
      fix other earlier
      assume "earlier \<in> depends_on client' other"
      with respond have "earlier \<in> depends_on client other" by simp
      from advance.IH[unfolded dependencies_ok_def, rule_format, OF this]
      show "(Respond earlier, Invoke other) \<in> before client'"
        using respond by auto
    qed
  next
    case step_system
    show ?thesis unfolding dependencies_ok_def
    proof (intro allI impI)
      fix other earlier
      assume "earlier \<in> depends_on client' other"
      with step_system have "earlier \<in> depends_on client other" by simp
      from advance.IH[unfolded dependencies_ok_def, rule_format, OF this]
      show "(Respond earlier, Invoke other) \<in> before client'"
        using step_system by auto
    qed
  qed
qed

section \<open>The linearization\<close>

text \<open>
  A client sees an update begin when it invokes it and complete when it receives a success response. The invariant
  \<open>dependencies_ok\<close> says that every declared dependency's response happened before the invocation of the update that
  declares it. An execution is linearizable if there is an order of the updates that took effect, which respects the
  declared dependencies, and in which a history's register state reflects exactly the updates up to and including the one
  it carries. The order is the list of the tasks of the newest register state, so the register state of each effectively
  committed history is a prefix of it.
\<close>

definition before_in :: "'task list \<Rightarrow> 'task \<Rightarrow> 'task \<Rightarrow> bool" where
  "before_in order first second \<longleftrightarrow> (\<exists>prior between rest. order = prior @ first # between @ second # rest)"

lemma before_in_append:
  assumes "first \<in> set earlier" "second \<in> set later"
  shows "before_in (earlier @ later) first second"
proof -
  from assms(1) obtain prior between where earlier: "earlier = prior @ first # between" by (auto dest: split_list)
  from assms(2) obtain between' rest where later: "later = between' @ second # rest" by (auto dest: split_list)
  show ?thesis unfolding before_in_def
    by (rule exI[of _ prior], rule exI[of _ "between @ between'"], rule exI[of _ rest]) (simp add: earlier later)
qed

lemma tasks_of_ancestor:
  assumes "ancestor_of earlier later"
  shows "\<exists>rest. tasks_of client later = tasks_of client earlier @ rest"
  using assms
proof (induction later)
  case Nil
  then show ?case by simp
next
  case (Cons request parent)
  from Cons.prems have "earlier = request # parent \<or> ancestor_of earlier parent" by (simp add: suffix_Cons)
  then show ?case
  proof
    assume "earlier = request # parent"
    then show ?thesis by (auto intro: exI[of _ "[]"])
  next
    assume "ancestor_of earlier parent"
    from Cons.IH[OF this] show ?thesis by auto
  qed
qed

lemma tasks_of_origin:
  assumes "task \<in> set (tasks_of client history)"
  shows "\<exists>origin. ancestor_of origin history \<and> origin \<noteq> [] \<and> task = task_of client origin"
  using assms
proof (induction history)
  case Nil
  then show ?case by simp
next
  case (Cons request parent)
  from Cons.prems have "task \<in> set (tasks_of client parent)
                        \<or> task = task_of client (request # parent)" by auto
  then show ?case
  proof
    assume "task \<in> set (tasks_of client parent)"
    from Cons.IH[OF this] obtain origin where "ancestor_of origin parent" "origin \<noteq> []" "task = task_of client origin" by blast
    then show ?thesis by (blast intro: suffix_ConsI)
  next
    assume "task = task_of client (request # parent)"
    then show ?thesis by (auto intro: exI[of _ "request # parent"])
  qed
qed

lemma task_in_tasks_of:
  assumes "history \<noteq> []" "task = task_of client history"
  shows "task \<in> set (tasks_of client history)"
  using assms by (cases history) auto

text \<open>
  Sets of histories that are closed under taking the parent contain all the ancestors of their members.
\<close>

lemma closed_ancestors:
  assumes closed: "\<forall>history\<in>histories. tl history \<in> insert [] histories"
  assumes member: "later \<in> insert [] histories"
  assumes ancestor: "ancestor_of earlier later" "earlier \<noteq> []"
  shows "earlier \<in> histories"
  using member ancestor
proof (induction later)
  case Nil
  then show ?case by simp
next
  case (Cons request parent)
  from Cons.prems(1) have sent: "request # parent \<in> histories" by simp
  from bspec[OF closed sent] have parent: "parent \<in> insert [] histories" by simp
  from Cons.prems(2) have "earlier = request # parent \<or> ancestor_of earlier parent" by (simp add: suffix_Cons)
  then show ?case
  proof
    assume "earlier = request # parent"
    with sent show ?thesis by simp
  next
    assume "ancestor_of earlier parent"
    from Cons.IH[OF parent this Cons.prems(3)] show ?thesis .
  qed
qed

lemma tasks_of_distinct:
  assumes inv: "client_invariant client"
  assumes member: "history \<in> insert [] (publications_sent (system client))"
  shows "distinct (tasks_of client history)"
  using member
proof (induction history)
  case Nil
  then show ?case by simp
next
  case (Cons request parent)
  from Cons.prems have sent: "request # parent \<in> publications_sent (system client)" by simp
  from bspec[OF invariant_parents[OF inv, unfolded parents_first_def] sent]
  have parent: "parent \<in> insert [] (publications_sent (system client))" by simp
  have closed: "\<forall>history\<in>publications_sent (system client). tl history \<in> insert [] (publications_sent (system client))"
    using invariant_parents[OF inv, unfolded parents_first_def] by blast
  have fresh: "task_of client (request # parent) \<notin> set (tasks_of client parent)"
  proof
    assume in_tasks: "task_of client (request # parent) \<in> set (tasks_of client parent)"
    from tasks_of_origin[OF in_tasks] obtain origin where
      origin: "ancestor_of origin parent" "origin \<noteq> []" "task_of client (request # parent) = task_of client origin" by blast
    from closed_ancestors[OF closed parent origin(1) origin(2)]
    have origin_sent: "origin \<in> publications_sent (system client)" .
    have different: "origin \<noteq> request # parent" using origin(1) suffix_length_le by fastforce
    from bspec[OF bspec[OF invariant_tasks_distinct[OF inv, unfolded tasks_distinct_def] sent] origin_sent] different origin(3)
    show False by simp
  qed
  with Cons.IH[OF parent] show ?case by simp
qed

lemma ancestors_published_before:
  assumes inv: "client_invariant client"
  assumes sent: "later \<in> publications_sent (system client)"
  assumes ancestor: "ancestor_of earlier later" "earlier \<noteq> []" "earlier \<noteq> later"
  shows "(Publish earlier, Publish later) \<in> (before client)\<^sup>+"
  using sent ancestor
proof (induction later)
  case Nil
  then show ?case by simp
next
  case (Cons request parent)
  from Cons.prems(1) have sent: "request # parent \<in> publications_sent (system client)" by simp
  have parent_sent: "parent \<in> insert [] (publications_sent (system client))"
    using bspec[OF invariant_parents[OF inv, unfolded parents_first_def] sent] by simp
  have step: "parent \<noteq> [] \<longrightarrow> (Publish parent, Publish (request # parent)) \<in> before client"
    using bspec[OF invariant_parents[OF inv, unfolded parents_first_def] sent] by simp
  from Cons.prems(2,4) have earlier_ancestor: "ancestor_of earlier parent" by (simp add: suffix_Cons)
  from earlier_ancestor Cons.prems(3) have parent_nonempty: "parent \<noteq> []" by auto
  with step have link: "(Publish parent, Publish (request # parent)) \<in> before client" by simp
  from parent_nonempty parent_sent have parent_in: "parent \<in> publications_sent (system client)" by simp
  show ?case
  proof (cases "earlier = parent")
    case True
    with link show ?thesis by (blast intro: r_into_trancl)
  next
    case False
    from Cons.IH[OF parent_in earlier_ancestor Cons.prems(3) False] link
    show ?thesis by (blast intro: trancl_into_trancl)
  qed
qed

theorem linearizable:
  assumes reach: "client_reachable client"
  shows "\<exists>order. distinct order
                 \<and> (\<forall>task. Respond task \<in> events client \<longrightarrow> task \<in> set order)
                 \<and> (\<forall>task\<in>set order. task \<in> invoked client)
                 \<and> (\<forall>first second. first \<in> depends_on client second \<and> second \<in> set order \<longrightarrow> before_in
                                                                                               order
                                                                                               first
                                                                                               second)
                 \<and> (\<forall>history. effectively_committed (system client) history \<longrightarrow> (\<exists>rest. order = tasks_of client history @ rest))"
proof -
  note inv = client_reachable_invariant[OF reach]
  have system_reach: "abstract_reachable (system client)" using invariant_reach[OF inv] .
  interpret now: single_state initial_configuration "system client" .
  have committed_sent: "\<And>history. history \<in> publications_committed (system client) \<Longrightarrow> history \<in> publications_sent (system client)"
    using now.committed_published[OF now.committed_published_invariant[OF system_reach]] by blast
  have finite_sent: "finite (publications_sent (system client))"
    using now.finite_publications[OF now.finite_publications_invariant[OF system_reach]] .
  have no_empty: "[] \<notin> publications_sent (system client)"
    using now.empty_history_unpublished[OF now.empty_history_unpublished_invariant[OF system_reach]] .
  have closed: "\<forall>history\<in>publications_sent (system client). tl history \<in> insert [] (publications_sent (system client))"
    using invariant_parents[OF inv, unfolded parents_first_def] by blast
  let ?effective = "{history. effectively_committed (system client) history}"
  have finite_effective: "finite ?effective"
  proof -
    have "?effective \<subseteq> insert [] (\<Union>committed\<in>publications_committed (system client). set (suffixes committed))"
      unfolding effectively_committed_def by auto
    moreover have "finite (insert [] (\<Union>committed\<in>publications_committed (system client). set (suffixes committed)))"
      using finite_sent committed_sent by (auto intro: finite_subset)
    ultimately show ?thesis by (rule finite_subset)
  qed
  have "[] \<in> ?effective" unfolding effectively_committed_def by simp
  then have nonempty: "length ` ?effective \<noteq> {}" by blast
  from Max_in[OF finite_imageI[OF finite_effective] nonempty]
  obtain top where
    top_effective: "top \<in> ?effective" and top_length: "length top = Max (length ` ?effective)" by auto
  have top_max: "\<And>history. history \<in> ?effective \<Longrightarrow> length history \<le> length top"
    using top_length Max_ge[OF finite_imageI[OF finite_effective]] by auto
  have ancestor_of_top: "\<And>history. effectively_committed (system client) history \<Longrightarrow> ancestor_of history top"
  proof -
    fix history
    assume effective: "effectively_committed (system client) history"
    from now.effectively_committed_chain[OF system_reach effective top_effective[unfolded mem_Collect_eq]]
    show "ancestor_of history top"
    proof
      assume "ancestor_of history top"
      then show ?thesis .
    next
      assume "ancestor_of top history"
      then obtain extra where history: "history = extra @ top" unfolding suffix_def by auto
      with top_max[of history] effective have "extra = []" by simp
      with history show ?thesis by simp
    qed
  qed
  have top_member: "top \<in> insert [] (publications_sent (system client))"
  proof -
    from top_effective have "top = []
                             \<or> (\<exists>committed\<in>publications_committed (system client). ancestor_of top committed)"
      unfolding effectively_committed_def by simp
    then show ?thesis
    proof
      assume "top = []"
      then show ?thesis by simp
    next
      assume "\<exists>committed\<in>publications_committed (system client). ancestor_of top committed"
      then obtain committed where committed: "committed \<in> publications_committed (system client)" "ancestor_of top committed" by blast
      show ?thesis
      proof (cases "top = []")
        case True
        then show ?thesis by simp
      next
        case False
        from closed_ancestors[OF closed _ committed(2) False] committed_sent[OF committed(1)]
        show ?thesis by simp
      qed
    qed
  qed
  have origin_sent: "\<And>origin. ancestor_of origin top \<Longrightarrow> origin \<noteq> [] \<Longrightarrow> origin \<in> publications_sent (system client)"
    using closed_ancestors[OF closed top_member] .
  have committed_effective: "\<And>history. history \<in> publications_committed (system client) \<Longrightarrow> effectively_committed (system client) history"
    using committed_effectively_committed .
  have distinct_order: "distinct (tasks_of client top)" using tasks_of_distinct[OF inv top_member] .
  have responded: "\<forall>task. Respond task \<in> events client \<longrightarrow> task \<in> set (tasks_of client top)"
  proof (intro allI impI)
    fix task
    assume "Respond task \<in> events client"
    from invariant_responses[OF inv, unfolded responses_after_commits_def, rule_format, OF this]
    obtain history where
      history: "history \<in> publications_committed (system client)" "task = task_of client history" by blast
    have nonempty: "history \<noteq> []" using committed_sent[OF history(1)] no_empty by auto
    from tasks_of_ancestor[OF ancestor_of_top[OF committed_effective[OF history(1)]]]
    obtain rest where
      "tasks_of client top = tasks_of client history @ rest" by blast
    then show "task \<in> set (tasks_of client top)" using task_in_tasks_of[OF nonempty history(2)] by auto
  qed
  have invoked_order: "\<forall>task\<in>set (tasks_of client top). task \<in> invoked client"
  proof (intro ballI)
    fix task
    assume "task \<in> set (tasks_of client top)"
    from tasks_of_origin[OF this] obtain origin where
      origin: "ancestor_of origin top" "origin \<noteq> []" "task = task_of client origin" by blast
    from bspec[OF invariant_tasks_invoked[OF inv, unfolded tasks_invoked_def] origin_sent[OF origin(1,2)]]
    have "(Invoke task, Publish origin) \<in> before client" using origin(3) by simp
    from invariant_edges[OF inv, unfolded edges_in_events_def, rule_format, OF this]
    show "task \<in> invoked client" unfolding invoked_def by simp
  qed
  have dependencies: "dependencies_ok client" by (rule client_reachable_dependencies[OF reach])
  have acyclic: "\<And>event. (event, event) \<notin> (before client)\<^sup>+"
    using invariant_acyclic[OF inv] unfolding causality_acyclic_def by blast
  have causality: "\<forall>first second. first \<in> depends_on client second
                                  \<and> second \<in> set (tasks_of client top) \<longrightarrow> before_in
                                                                             (tasks_of client top)
                                                                             first
                                                                             second"
  proof (intro allI impI)
    fix first second
    assume both: "first \<in> depends_on client second \<and> second \<in> set (tasks_of client top)"
    then have dependency: "first \<in> depends_on client second" and second_in: "second \<in> set (tasks_of client top)" by simp_all
    have dependency_edge: "(Respond first, Invoke second) \<in> before client"
      using dependencies[unfolded dependencies_ok_def, rule_format, OF dependency] .
    from invariant_edges[OF inv, unfolded edges_in_events_def, rule_format, OF dependency_edge]
    have first_responded: "Respond first \<in> events client" by simp
    from invariant_responses[OF inv, unfolded responses_after_commits_def, rule_format, OF first_responded]
    obtain first_history where
      first_committed: "first_history \<in> publications_committed (system client)" and first_task: "first = task_of client first_history"
      and commit_edge: "(Commit first_history, Respond first) \<in> before client" by blast
    have first_sent: "first_history \<in> publications_sent (system client)" using committed_sent[OF first_committed] .
    have first_nonempty: "first_history \<noteq> []" using first_sent no_empty by auto
    have first_commit_event: "Commit first_history \<in> events client"
      using invariant_match[OF inv] first_committed unfolding events_match_def by blast
    have publish_edge: "(Publish first_history, Commit first_history) \<in> before client"
      using invariant_commits_published[OF inv, unfolded commits_after_publications_def, rule_format, OF first_commit_event] .
    from tasks_of_origin[OF second_in] obtain second_history where
      second_anc: "ancestor_of second_history top" "second_history \<noteq> []" and second_task: "second = task_of client second_history" by blast
    have second_sent: "second_history \<in> publications_sent (system client)" using origin_sent[OF second_anc] .
    have invoke_edge: "(Invoke second, Publish second_history) \<in> before client"
      using bspec[OF invariant_tasks_invoked[OF inv, unfolded tasks_invoked_def] second_sent] second_task by simp
    have chain: "(Publish first_history, Publish second_history) \<in> (before client)\<^sup>+"
      using publish_edge commit_edge dependency_edge invoke_edge
      by (blast intro: r_into_trancl trancl_into_trancl)
    have first_anc: "ancestor_of first_history top" using ancestor_of_top[OF committed_effective[OF first_committed]] .
    from suffix_same_cases[OF first_anc second_anc(1)]
    have comparable: "ancestor_of first_history second_history
                      \<or> ancestor_of second_history first_history" by blast
    show "before_in (tasks_of client top) first second"
    proof (cases "first_history = second_history")
      case True
      with chain acyclic show ?thesis by blast
    next
      case different: False
      from comparable show ?thesis
      proof
        assume first_earlier: "ancestor_of first_history second_history"
        from tasks_of_ancestor[OF second_anc(1)] obtain rest where top_tasks: "tasks_of client top = tasks_of client second_history @ rest" by blast
        from tasks_of_ancestor[OF first_earlier] obtain between where
          second_tasks: "tasks_of client second_history = tasks_of client first_history @ between" by blast
        have second_not_before: "second \<notin> set (tasks_of client first_history)"
        proof
          assume "second \<in> set (tasks_of client first_history)"
          from tasks_of_origin[OF this] obtain origin where
            origin: "ancestor_of origin first_history" "origin \<noteq> []" "second = task_of client origin" by blast
          have origin_in: "origin \<in> publications_sent (system client)" using closed_ancestors[OF closed _ origin(1) origin(2)] first_sent by simp
          have "origin \<noteq> second_history"
          proof
            assume "origin = second_history"
            with origin(1) first_earlier have "ancestor_of second_history first_history" "ancestor_of first_history second_history" by simp_all
            with different show False by (blast intro: suffix_order.antisym)
          qed
          from bspec[OF bspec[OF invariant_tasks_distinct[OF inv, unfolded tasks_distinct_def] second_sent] origin_in] this[symmetric] origin(3) second_task
          show False by simp
        qed
        from second_in top_tasks second_tasks second_not_before
        have second_in_rest: "second \<in> set (between @ rest)" by auto
        have first_in: "first \<in> set (tasks_of client first_history)" using task_in_tasks_of[OF first_nonempty first_task] .
        from before_in_append[OF first_in second_in_rest] top_tasks second_tasks
        show ?thesis by simp
      next
        assume second_earlier: "ancestor_of second_history first_history"
        with different have proper: "second_history \<noteq> first_history" by simp
        from ancestors_published_before[OF inv first_sent second_earlier second_anc(2) proper] chain
        have "(Publish first_history, Publish first_history) \<in> (before client)\<^sup>+" by (blast intro: trancl_trans)
        with acyclic show ?thesis by blast
      qed
    qed
  qed
  have prefixes: "\<forall>history. effectively_committed (system client) history \<longrightarrow> (\<exists>rest. tasks_of client top = tasks_of client history @ rest)"
  proof (intro allI impI)
    fix history
    assume "effectively_committed (system client) history"
    from tasks_of_ancestor[OF ancestor_of_top[OF this]]
    show "\<exists>rest. tasks_of client top = tasks_of client history @ rest" by blast
  qed
  show ?thesis
    using distinct_order responded invoked_order causality prefixes
    by (intro exI[of _ "tasks_of client top"]) blast
qed

end

end
