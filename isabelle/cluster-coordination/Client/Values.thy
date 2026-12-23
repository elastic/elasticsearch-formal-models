theory Values
  imports "../Java/Model"
begin

section \<open>Where the values of nodes come from\<close>

text \<open>
  The values that the model carries are opaque, and the protocol never inspects them. This theory shows that the
  value a node holds is never invented: the last accepted state of a node, in memory and on disk, is either the
  initial one, or it is the state of a publish request that was sent. The caller contract is what gives a node a
  value of a message it was sent, so no call makes a node accept a value that nobody published.

  There is one exception, which is a placeholder: a coordinating-only node replaces its disk, once, with a state
  that has an empty value and the stale configuration (\<open>replaced_disk\<close>). A node that is later restarted from
  that disk, with another role, holds the placeholder value together with the stale configuration. The pairs that a
  node holds are therefore published, or they are the placeholder with the stale configuration; and the claim of
  a persistence worker, which does not know its configuration, is published or the initial value, because the
  worker writes the stale configuration with it.
\<close>

definition published_pair :: "message set \<Rightarrow> position \<Rightarrow> cluster_state \<Rightarrow> bool" where
  "published_pair messages position value \<longleftrightarrow>
    (position_term position = 0 \<and> value = initial_value)
    \<or> (\<exists>destination sender request. Publish_Msg sender destination request value \<in> messages
                                    \<and> publication_position request = position)"

definition held_pair :: "message set \<Rightarrow> position \<Rightarrow> cluster_state \<Rightarrow> config \<Rightarrow> bool" where
  "held_pair messages position value accepted_config \<longleftrightarrow>
    published_pair messages position value
    \<or> (value = initial_value \<and> accepted_config = stale_config)"

definition claim_pair :: "message set \<Rightarrow> position \<Rightarrow> cluster_state \<Rightarrow> bool" where
  "claim_pair messages position value \<longleftrightarrow> published_pair messages position value
                                        \<or> value = initial_value"

definition values_published :: "java_state \<Rightarrow> bool" where
  "values_published state \<longleftrightarrow>
    (\<forall>node. java_started state node \<longrightarrow> held_pair
                                          (java_messages state)
                                          (last_accepted_position (java_memory state node))
                                          (last_accepted_value (java_memory state node))
                                          (last_accepted_configuration (java_memory state node))
                                      \<and> held_pair
                                            (java_messages state)
                                            (disk_position (java_disk state node))
                                            (disk_value (java_disk state node))
                                            (disk_accepted_configuration (java_disk state node))
                                      \<and> (\<forall>position value. claimed_state (java_memory state node) = Some (position, value) \<longrightarrow>
                                            claim_pair (java_messages state) position value))"

lemma published_pair_mono:
  assumes "published_pair messages position value"
  assumes "messages \<subseteq> more_messages"
  shows "published_pair more_messages position value"
  using assms unfolding published_pair_def by blast

lemma held_pair_mono:
  assumes "held_pair messages position value accepted_config"
  assumes "messages \<subseteq> more_messages"
  shows "held_pair more_messages position value accepted_config"
  using assms published_pair_mono unfolding held_pair_def by blast

lemma claim_pair_mono:
  assumes "claim_pair messages position value"
  assumes "messages \<subseteq> more_messages"
  shows "claim_pair more_messages position value"
  using assms published_pair_mono unfolding claim_pair_def by blast

lemma held_pair_claim: "held_pair messages position value accepted_config \<Longrightarrow> claim_pair
                                                                                messages
                                                                                position
                                                                                value"
  unfolding held_pair_def claim_pair_def by blast

lemma held_pair_published: "held_pair messages position value accepted_config \<Longrightarrow> accepted_config \<noteq> stale_config \<Longrightarrow>
    published_pair messages position value"
  unfolding held_pair_def by blast

lemma java_put_values:
  assumes ok: "values_published state"
  assumes new: "java_started state node \<Longrightarrow> held_pair
                                              (java_messages state \<union> new_messages)
                                              (last_accepted_position new_memory)
                                              (last_accepted_value new_memory)
                                              (last_accepted_configuration new_memory)"
  assumes claims: "claimed_state new_memory = claimed_state (java_memory state node)"
  shows "values_published (java_put state node condition new_memory new_messages)"
proof (cases "java_started state node \<and> condition")
  case False
  then have "java_put state node condition new_memory new_messages = state"
    unfolding java_put_def by (rule if_not_P)
  then show ?thesis using ok by simp
next
  case True
  then have started: "java_started state node" by simp
  have mono: "java_messages state \<subseteq> java_messages state \<union> new_messages" by blast
  show ?thesis unfolding values_published_def
  proof (intro allI impI)
    fix other
    assume other_started: "java_started (java_put state node condition new_memory new_messages) other"
    have started_other: "java_started state other"
      using other_started started True by (cases "other = node") (auto simp: java_put_def)
    from ok started_other have old: "held_pair
                                         (java_messages state)
                                         (last_accepted_position (java_memory state other))
                                         (last_accepted_value (java_memory state other))
                                         (last_accepted_configuration (java_memory state other))
                                     \<and> held_pair
                                           (java_messages state)
                                           (disk_position (java_disk state other))
                                           (disk_value (java_disk state other))
                                           (disk_accepted_configuration (java_disk state other))
                                     \<and> (\<forall>position value. claimed_state (java_memory state other) = Some (position, value) \<longrightarrow>
                                           claim_pair (java_messages state) position value)"
      unfolding values_published_def by blast
    have old_claims: "\<forall>position value. claimed_state (java_memory state other) = Some (position, value) \<longrightarrow>
        claim_pair (java_messages state \<union> new_messages) position value"
      using old by (blast intro: claim_pair_mono[OF _ mono])
    have disk_new: "held_pair
                        (java_messages state \<union> new_messages)
                        (disk_position (disk_of new_memory))
                        (disk_value (disk_of new_memory))
                        (disk_accepted_configuration (disk_of new_memory))"
      using new started by (simp add: disk_of_def)
    show "held_pair
              (java_messages (java_put state node condition new_memory new_messages))
              (last_accepted_position (java_memory (java_put
                                                        state
                                                        node
                                                        condition
                                                        new_memory
                                                        new_messages) other))
              (last_accepted_value (java_memory (java_put
                                                     state
                                                     node
                                                     condition
                                                     new_memory
                                                     new_messages) other))
              (last_accepted_configuration (java_memory (java_put
                                                             state
                                                             node
                                                             condition
                                                             new_memory
                                                             new_messages) other))
          \<and> held_pair
                (java_messages (java_put state node condition new_memory new_messages))
                (disk_position (java_disk (java_put state node condition new_memory new_messages) other))
                (disk_value (java_disk (java_put state node condition new_memory new_messages) other))
                (disk_accepted_configuration (java_disk (java_put
                                                             state
                                                             node
                                                             condition
                                                             new_memory
                                                             new_messages) other))
          \<and> (\<forall>position value. claimed_state (java_memory (java_put
                                                              state
                                                              node
                                                              condition
                                                              new_memory
                                                              new_messages) other)
                              =
                               Some (position, value) \<longrightarrow>
                claim_pair
                    (java_messages (java_put state node condition new_memory new_messages))
                    position
                    value)"
      using True old new started disk_new claims old_claims held_pair_mono[OF _ mono]
      by (cases "other = node") (auto simp: java_put_def)
  qed
qed

text \<open>
  Starting a node with a disk and an in-memory state whose pairs are published, and whose claim is, keeps the
  values published.
\<close>

lemma values_published_set:
  assumes ok: "values_published state"
    and memory: "held_pair
                     (java_messages state)
                     (last_accepted_position memory)
                     (last_accepted_value memory)
                     (last_accepted_configuration memory)"
    and disk: "held_pair
                   (java_messages state)
                   (disk_position disk)
                   (disk_value disk)
                   (disk_accepted_configuration disk)"
    and claims: "\<forall>position value. claimed_state memory = Some (position, value) \<longrightarrow>
      claim_pair (java_messages state) position value"
  shows "values_published (java_set state node disk memory)"
  unfolding values_published_def
proof (intro allI impI)
  fix other
  assume started: "java_started (java_set state node disk memory) other"
  show "held_pair
            (java_messages (java_set state node disk memory))
            (last_accepted_position (java_memory (java_set state node disk memory) other))
            (last_accepted_value (java_memory (java_set state node disk memory) other))
            (last_accepted_configuration (java_memory (java_set state node disk memory) other))
        \<and> held_pair
              (java_messages (java_set state node disk memory))
              (disk_position (java_disk (java_set state node disk memory) other))
              (disk_value (java_disk (java_set state node disk memory) other))
              (disk_accepted_configuration (java_disk (java_set state node disk memory) other))
        \<and> (\<forall>position value. claimed_state (java_memory (java_set state node disk memory) other) = Some (position, value) \<longrightarrow>
              claim_pair (java_messages (java_set state node disk memory)) position value)"
  proof (cases "other = node")
    case True
    then show ?thesis using memory disk claims by simp
  next
    case False
    with started have "java_started state other" by simp
    then show ?thesis using ok False unfolding values_published_def by simp
  qed
qed

text \<open>
  A write of the disk through \<open>java_persist\<close>, which has the same effect.
\<close>

lemma java_persist_values:
  assumes ok: "values_published state"
    and memory: "java_started state node \<Longrightarrow> held_pair
                                               (java_messages state)
                                               (last_accepted_position new_memory)
                                               (last_accepted_value new_memory)
                                               (last_accepted_configuration new_memory)"
    and disk: "held_pair
                   (java_messages state)
                   (disk_position new_disk)
                   (disk_value new_disk)
                   (disk_accepted_configuration new_disk)"
    and claims: "claimed_state new_memory = claimed_state (java_memory state node)"
  shows "values_published (java_persist state node condition new_memory new_disk)"
proof (cases "java_started state node \<and> condition")
  case True
  then have started: "java_started state node" by simp
  have "\<forall>position value. claimed_state new_memory = Some (position, value) \<longrightarrow>
      claim_pair (java_messages state) position value"
    using ok started claims unfolding values_published_def by metis
  then show ?thesis
    unfolding java_persist_def using True values_published_set[OF ok memory[OF started] disk] by simp
next
  case False
  then have "java_persist state node condition new_memory new_disk = state"
    unfolding java_persist_def by (rule if_not_P)
  then show ?thesis using ok by simp
qed

lemma queue_accepted[simp]:
  "last_accepted_position (queue_term node_memory_state) = last_accepted_position node_memory_state"
  "last_accepted_value (queue_term node_memory_state) = last_accepted_value node_memory_state"
  "last_accepted_position (queue_state node_memory_state) = last_accepted_position node_memory_state"
  "last_accepted_value (queue_state node_memory_state) = last_accepted_value node_memory_state"
  "last_accepted_configuration (queue_term node_memory_state) = last_accepted_configuration node_memory_state"
  "last_accepted_configuration (queue_state node_memory_state) = last_accepted_configuration node_memory_state"
  by (simp_all add: queue_term_def queue_state_def)

lemma values_published_initial: "values_published java_initial"
  by (simp add: values_published_def java_started_def java_initial_def)

lemma values_published_call:
  assumes ok: "values_published state"
  assumes contract: "java_call state action \<noteq> state \<longrightarrow> caller_contract
                                                          initial_configuration
                                                          state
                                                          action"
  shows "values_published (java_call state action)"
proof (cases "java_call state action = state")
  case True
  with ok show ?thesis by simp
next
  case False
  with contract have contract: "caller_contract initial_configuration state action" by simp
  have old: "\<And>node. java_started state node \<Longrightarrow> held_pair
                                                  (java_messages state)
                                                  (last_accepted_position (java_memory state node))
                                                  (last_accepted_value (java_memory state node))
                                                  (last_accepted_configuration (java_memory state node))
                                              \<and> held_pair
                                                    (java_messages state)
                                                    (disk_position (java_disk state node))
                                                    (disk_value (java_disk state node))
                                                    (disk_accepted_configuration (java_disk state node))"
    using ok unfolding values_published_def by blast
  show ?thesis
  proof (cases action)
    case (Java_Set_Initial_State node initial_position new_value initial_accepted_config initial_committed_config)
    then have "position_term initial_position = 0" "new_value = initial_value"
      using contract by (auto simp: Let_def)
    then show ?thesis unfolding Java_Set_Initial_State java_call.simps Let_def
      by (intro java_put_values[OF ok]; (simp add: held_pair_def published_pair_def | simp))
  next
    case (Java_Handle_Start_Join voter candidate new_term)
    show ?thesis unfolding Java_Handle_Start_Join java_call.simps Let_def
      by (rule java_put_values[OF ok]; ((simp, rule held_pair_mono[OF old[THEN conjunct1]], blast+) | simp))
  next
    case (Java_Handle_Join voter voter_role candidate join_term voter_position)
    show ?thesis unfolding Java_Handle_Join java_call.simps Let_def
      by (rule java_put_values[OF ok]; ((simp, rule held_pair_mono[OF old[THEN conjunct1]], blast+) | simp))
  next
    case (Java_Handle_Client_Value leader new_term version new_value new_config previous_config)
    show ?thesis unfolding Java_Handle_Client_Value java_call.simps Let_def
      by (rule java_put_values[OF ok]; ((simp, rule held_pair_mono[OF old[THEN conjunct1]], blast+) | simp))
  next
    case (Java_Handle_Publish_Request node request new_value)
    with contract obtain sender where message: "Publish_Msg
                                                    sender
                                                    (address_of state node)
                                                    request
                                                    new_value \<in> java_messages state" by auto
    show ?thesis unfolding Java_Handle_Publish_Request java_call.simps Let_def
      by (rule java_put_values[OF ok]; ((simp add: held_pair_def published_pair_def, blast intro: message) | simp))
  next
    case (Java_Handle_Publish_Response voter voter_role leader position)
    show ?thesis unfolding Java_Handle_Publish_Response java_call.simps Let_def
      by (rule java_put_values[OF ok]; ((simp split del: if_split, rule held_pair_mono[OF old[THEN conjunct1]], (rule Un_upper1 | assumption)+) | simp))
  next
    case (Java_Handle_Commit node leader position)
    let ?memory = "java_memory state node"
    let ?new = "queue_state (?memory\<lparr>last_committed_configuration := last_accepted_configuration ?memory\<rparr>)"
    have put: "\<And>condition. values_published (java_put state node condition ?new {})"
      by (rule java_put_values[OF ok]; ((simp, rule held_pair_mono[OF old[THEN conjunct1]], blast+) | simp))
    have persist: "\<And>condition t p. values_published
        (java_persist state node condition (?new\<lparr>startup_persisted := None\<rparr>) (replaced_disk t p))"
      by (rule java_persist_values[OF ok])
         (use old[THEN conjunct1] in \<open>auto simp: held_pair_def replaced_disk_def\<close>)
    show ?thesis
    proof (cases "startup_persisted ?memory")
      case None
      then show ?thesis unfolding Java_Handle_Commit java_call.simps Let_def using put by simp
    next
      case (Some tp)
      then obtain t p where "startup_persisted ?memory = Some (t, p)" by (cases tp) simp
      then show ?thesis unfolding Java_Handle_Commit java_call.simps Let_def using put persist by (simp split: if_splits)
    qed
  next
    case (Java_Restart node new_role)
    show ?thesis
    proof (cases "java_decommissioned state node")
      case True
      then show ?thesis using ok by (simp add: Java_Restart)
    next
      case alive: False
      let ?old_disk = "if java_started state node then java_disk state node else empty_disk"
      have old_pair: "held_pair
                          (java_messages state)
                          (disk_position ?old_disk)
                          (disk_value ?old_disk)
                          (disk_accepted_configuration ?old_disk)"
        using old by (cases "java_started state node") (auto simp: empty_disk_def held_pair_def published_pair_def)
      have eq: "java_call state action = java_set state node ?old_disk
          ((memory_of_disk new_role ?old_disk)\<lparr>ephemeral_id := Suc (ephemeral_id (java_memory state node))\<rparr>)"
        using alive by (simp add: Java_Restart Let_def)
      show ?thesis unfolding eq
        by (rule values_published_set[OF ok _ old_pair])
           (use old_pair in \<open>simp_all add: memory_of_disk_def\<close>)
    qed
  next
    case (Java_Decommission node)
    show ?thesis unfolding Java_Decommission java_call.simps
      using ok by (auto simp: values_published_def java_started_def java_memory_def java_disk_def split: if_splits)
  next
    case (Java_Claim_Persist node)
    show ?thesis
    proof (cases "java_started state node
                  \<and> node_role (java_memory state node) = Data_Only
                  \<and> claimed_term (java_memory state node) = None
                  \<and> claimed_state (java_memory state node) = None
                  \<and> (term_queued (java_memory state node) \<or> state_queued (java_memory state node))")
      case False
      have "java_call state action = state"
        unfolding Java_Claim_Persist java_call.simps Let_def java_put_def by (rule if_not_P[OF False])
      then show ?thesis using ok by simp
    next
      case True
      then have started: "java_started state node" and data: "node_role (java_memory state node) = Data_Only" by simp_all
      from old[OF started] have memory_pair: "held_pair
                                                  (java_messages state)
                                                  (last_accepted_position (java_memory state node))
                                                  (last_accepted_value (java_memory state node))
                                                  (last_accepted_configuration (java_memory state node))"
        and disk_pair: "held_pair
                            (java_messages state)
                            (disk_position (java_disk state node))
                            (disk_value (java_disk state node))
                            (disk_accepted_configuration (java_disk state node))"
        by blast+
      have claim_pair: "claim_pair
                            (java_messages state)
                            (last_accepted_position (java_memory state node))
                            (last_accepted_value (java_memory state node))"
        by (rule held_pair_claim[OF memory_pair])
      have eq: "java_call state action = java_set
                                             state
                                             node
                                             (java_disk state node)
                                             ((java_memory state node)\<lparr>
                                               term_queued   := False,
                                               state_queued  := False,
                                               claimed_term  := (if term_queued (java_memory state node) then Some (current_term (java_memory state node)) else None),
                                               claimed_state := (if state_queued (java_memory state node)
                                                                 then Some (last_accepted_position (java_memory state node), last_accepted_value (java_memory state node))
                                                                 else None)
                                             \<rparr>)"
        using True data unfolding Java_Claim_Persist java_call.simps Let_def java_put_def by simp
      show ?thesis unfolding eq
        by (rule values_published_set[OF ok _ disk_pair]) (use memory_pair claim_pair in simp_all)
    qed
  next
    case (Java_Persist_Term node)
    show ?thesis
    proof (cases "java_started state node
                  \<and> node_role (java_memory state node) = Data_Only
                  \<and> claimed_term (java_memory state node) \<noteq> None")
      case False
      have "java_call state action = state"
        unfolding Java_Persist_Term java_call.simps Let_def java_persist_def by (rule if_not_P[OF False])
      then show ?thesis using ok by simp
    next
      case True
      then have started: "java_started state node" by simp
      from ok started have pairs: "held_pair
                                       (java_messages state)
                                       (last_accepted_position (java_memory state node))
                                       (last_accepted_value (java_memory state node))
                                       (last_accepted_configuration (java_memory state node))"
        "held_pair
             (java_messages state)
             (disk_position (java_disk state node))
             (disk_value (java_disk state node))
             (disk_accepted_configuration (java_disk state node))"
        "\<forall>position value. claimed_state (java_memory state node) = Some (position, value) \<longrightarrow>
            claim_pair (java_messages state) position value"
        unfolding values_published_def by blast+
      have eq: "java_call state action = java_set
                                             state
                                             node
                                             ((java_disk state node)\<lparr>disk_term := the (claimed_term (java_memory state node))\<rparr>)
                                             ((java_memory state node)\<lparr>claimed_term := None\<rparr>)"
        using True unfolding Java_Persist_Term java_call.simps Let_def java_persist_def by simp
      show ?thesis unfolding eq
        by (rule values_published_set[OF ok _ _ _]) (use pairs in simp_all)
    qed
  next
    case (Java_Persist_State node)
    show ?thesis
    proof (cases "java_started state node
                  \<and> node_role (java_memory state node) = Data_Only
                  \<and> claimed_term (java_memory state node) = None
                  \<and> claimed_state (java_memory state node) \<noteq> None")
      case False
      have "java_call state action = state"
        unfolding Java_Persist_State java_call.simps Let_def java_persist_def by (rule if_not_P[OF False])
      then show ?thesis using ok by simp
    next
      case True
      then have started: "java_started state node" by simp
      from True obtain claimed_position claimed_value where claimed: "claimed_state (java_memory state node) = Some (claimed_position, claimed_value)"
        by auto
      from ok started have pairs: "held_pair
                                       (java_messages state)
                                       (last_accepted_position (java_memory state node))
                                       (last_accepted_value (java_memory state node))
                                       (last_accepted_configuration (java_memory state node))"
        "\<forall>position value. claimed_state (java_memory state node) = Some (position, value) \<longrightarrow>
            claim_pair (java_messages state) position value"
        unfolding values_published_def by blast+
      have eq: "java_call state action = java_set
                                             state
                                             node
                                             ((java_disk state node)\<lparr>
                                               disk_position                := claimed_position,
                                               disk_value                   := claimed_value,
                                               disk_accepted_configuration  := stale_config,
                                               disk_committed_configuration := stale_config
                                             \<rparr>)
                                             ((java_memory state node)\<lparr>claimed_state := None\<rparr>)"
        using True claimed unfolding Java_Persist_State java_call.simps Let_def java_persist_def by simp
      show ?thesis unfolding eq
        by (rule values_published_set[OF ok]) (use pairs claimed in \<open>simp_all add: held_pair_def claim_pair_def\<close>)
    qed
  qed
qed

lemma values_published_reachable:
  assumes "java_reachable initial_configuration state"
  shows "values_published state"
  using assms by induction (simp_all add: values_published_initial values_published_call)

text \<open>
  The messages of a state only grow, and a call other than a call to \<open>handleClientValue\<close> that changes the state
  never sends a publish request.
\<close>

lemma call_messages_mono: "java_messages state \<subseteq> java_messages (java_call state action)"
  by (cases action) (auto simp: java_put_def java_persist_def Let_def split: if_splits option.splits prod.splits)

lemma call_no_publish_messages:
  assumes not_publish: "\<And>leader new_term version new_value new_config previous_config.
    action = Java_Handle_Client_Value leader new_term version new_value new_config previous_config \<Longrightarrow>
    java_call state action = state"
  assumes sent: "Publish_Msg sender destination request value \<in> java_messages (java_call state action)"
  shows "Publish_Msg sender destination request value \<in> java_messages state"
  using sent
proof (cases action)
  case (Java_Handle_Client_Value leader new_term version new_value new_config previous_config)
  with not_publish have "java_call state action = state" by blast
  with sent show ?thesis by simp
qed (auto simp: java_put_def java_persist_def Let_def split: if_splits option.splits prod.splits)

text \<open>
  A call to \<open>handleClientValue\<close> that changes the state sends publish requests for one request and value, and nothing
  else.
\<close>

lemma call_client_value_messages:
  assumes changed: "java_call state (Java_Handle_Client_Value
                                         leader
                                         new_term
                                         version
                                         new_value
                                         new_config
                                         previous_config)
    \<noteq> state"
  assumes message: "message \<in> java_messages (java_call state
    (Java_Handle_Client_Value leader new_term version new_value new_config previous_config))"
  shows "message \<in> java_messages state
         \<or> (\<exists>destination sender. message = Publish_Msg
                                               sender
                                               destination
                                               \<lparr>
                                                 publication_position        = \<lparr>
                                                   position_term    = new_term,
                                                   position_version = version
                                                 \<rparr>,
                                                 publication_owner           = leader,
                                                 publication_config          = new_config,
                                                 publication_previous_config = previous_config
                                               \<rparr>
                                               new_value)"
  using changed message by (auto simp: java_put_def Let_def split: if_splits)

end
