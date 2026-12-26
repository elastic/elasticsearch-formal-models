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
  that has an empty value and the stale configuration (\<open>replaced_disk\<close>), and a node that is not master-eligible
  and holds data reads only the term and the position of its disk back, with the empty value and the stale
  configuration. A node that is later restarted from such a disk, or that holds such a skeleton, has the placeholder
  value together with the stale configuration. The pairs that a node holds, in memory and in every state that it might
  recover, are therefore published, or they are the placeholder with the stale configuration.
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

definition held_disk :: "message set \<Rightarrow> node_disk_state \<Rightarrow> bool" where
  "held_disk messages node_disk_state \<longleftrightarrow>
    held_pair
        messages
        (disk_position node_disk_state)
        (disk_value node_disk_state)
        (disk_accepted_configuration node_disk_state)"

definition values_published :: "java_state \<Rightarrow> bool" where
  "values_published state \<longleftrightarrow>
    (\<forall>node. java_started state node \<longrightarrow> held_pair
                                          (java_messages state)
                                          (last_accepted_position (java_memory state node))
                                          (last_accepted_value (java_memory state node))
                                          (last_accepted_configuration (java_memory state node))
                                      \<and> (\<forall>disk \<in> java_disks state node. held_disk (java_messages state) disk))"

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

lemma held_disk_mono:
  assumes "held_disk messages node_disk_state"
  assumes "messages \<subseteq> more_messages"
  shows "held_disk more_messages node_disk_state"
  using assms held_pair_mono unfolding held_disk_def by blast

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
    then have started_other: "java_started state other" by (simp add: java_put_fields)
    from ok started_other have old_memory: "held_pair
        (java_messages state)
        (last_accepted_position (java_memory state other))
        (last_accepted_value (java_memory state other))
        (last_accepted_configuration (java_memory state other))"
      and old_disks: "\<forall>disk \<in> java_disks state other. held_disk (java_messages state) disk"
      unfolding values_published_def by blast+
    have disk_new: "held_disk (java_messages state \<union> new_messages) (disk_of new_memory)"
      using new started by (simp add: disk_of_def held_disk_def)
    show "held_pair
              (java_messages (java_put state node condition new_memory new_messages))
              (last_accepted_position (java_memory (java_put state node condition new_memory new_messages) other))
              (last_accepted_value (java_memory (java_put state node condition new_memory new_messages) other))
              (last_accepted_configuration (java_memory (java_put state node condition new_memory new_messages) other))
          \<and> (\<forall>disk \<in> java_disks (java_put state node condition new_memory new_messages) other.
                held_disk (java_messages (java_put state node condition new_memory new_messages)) disk)"
    proof (cases "other = node")
      case other: True
      show ?thesis
        using True started old_disks disk_new new
        by (auto simp: java_put_fields other held_disk_mono[OF _ mono])
    next
      case other: False
      show ?thesis
        using True started old_disks old_memory
        by (auto simp: java_put_fields other held_pair_mono[OF _ mono] held_disk_mono[OF _ mono])
    qed
  qed
qed

text \<open>
  Starting a node with the states that it might recover and an in-memory state whose pairs are published, or
  placeholders, keeps the values published. A write of the states that a node might recover through
  \<open>java_persist\<close> has the same effect.
\<close>

lemma values_published_set:
  assumes ok: "values_published state"
    and memory: "held_pair
                     (java_messages state)
                     (last_accepted_position memory)
                     (last_accepted_value memory)
                     (last_accepted_configuration memory)"
    and disks: "\<forall>disk \<in> disks. held_disk (java_messages state) disk"
  shows "values_published (java_set state node disks memory)"
  unfolding values_published_def
proof (intro allI impI)
  fix other
  assume started: "java_started (java_set state node disks memory) other"
  show "held_pair
            (java_messages (java_set state node disks memory))
            (last_accepted_position (java_memory (java_set state node disks memory) other))
            (last_accepted_value (java_memory (java_set state node disks memory) other))
            (last_accepted_configuration (java_memory (java_set state node disks memory) other))
        \<and> (\<forall>disk \<in> java_disks (java_set state node disks memory) other.
              held_disk (java_messages (java_set state node disks memory)) disk)"
  proof (cases "other = node")
    case True
    then show ?thesis using memory disks by simp
  next
    case False
    with started have "java_started state other" by simp
    then show ?thesis using ok False unfolding values_published_def by simp
  qed
qed

lemma java_persist_values:
  assumes ok: "values_published state"
    and memory: "java_started state node \<Longrightarrow> held_pair
                                               (java_messages state)
                                               (last_accepted_position new_memory)
                                               (last_accepted_value new_memory)
                                               (last_accepted_configuration new_memory)"
    and disks: "\<forall>disk \<in> new_disks. held_disk (java_messages state) disk"
  shows "values_published (java_persist state node condition new_memory new_disks)"
proof (cases "java_started state node \<and> condition")
  case True
  then show ?thesis
    unfolding java_persist_def using True values_published_set[OF ok memory disks] by simp
next
  case False
  then have "java_persist state node condition new_memory new_disks = state"
    unfolding java_persist_def by (rule if_not_P)
  then show ?thesis using ok by simp
qed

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
                                                  (last_accepted_configuration (java_memory state node))"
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
      by (rule java_put_values[OF ok]; ((simp, rule held_pair_mono[OF old], blast+) | simp))
  next
    case (Java_Handle_Join voter voter_role candidate join_term voter_position)
    show ?thesis unfolding Java_Handle_Join java_call.simps Let_def
      by (rule java_put_values[OF ok]; ((simp, rule held_pair_mono[OF old], blast+) | simp))
  next
    case (Java_Handle_Client_Value leader new_term version new_value new_config previous_config)
    show ?thesis unfolding Java_Handle_Client_Value java_call.simps Let_def
      by (rule java_put_values[OF ok]; ((simp, rule held_pair_mono[OF old], blast+) | simp))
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
      by (rule java_put_values[OF ok]; ((simp split del: if_split, rule held_pair_mono[OF old], (rule Un_upper1 | assumption)+) | simp))
  next
    case (Java_Handle_Commit node leader position)
    let ?memory = "java_memory state node"
    let ?committed = "?memory\<lparr>last_committed_configuration := last_accepted_configuration ?memory\<rparr>"
    have same_pair: "\<And>(mm :: node_memory_state). last_accepted_position mm = last_accepted_position ?memory \<Longrightarrow>
        last_accepted_value mm = last_accepted_value ?memory \<Longrightarrow>
        last_accepted_configuration mm = last_accepted_configuration ?memory \<Longrightarrow>
        java_started state node \<Longrightarrow> held_pair
            (java_messages state)
            (last_accepted_position mm)
            (last_accepted_value mm)
            (last_accepted_configuration mm)"
    proof -
      fix mm :: node_memory_state
      assume "last_accepted_position mm = last_accepted_position ?memory"
        "last_accepted_value mm = last_accepted_value ?memory"
        "last_accepted_configuration mm = last_accepted_configuration ?memory"
        "java_started state node"
      then show "held_pair
          (java_messages state)
          (last_accepted_position mm)
          (last_accepted_value mm)
          (last_accepted_configuration mm)"
        using old[of node] by simp
    qed
    have data_disk: "java_started state node \<Longrightarrow> held_disk (java_messages state) (data_commit_disk ?memory)"
      using old[of node] unfolding held_disk_def held_pair_def by (auto simp: data_commit_disk_def)
    have replaced: "\<And>t p. held_disk (java_messages state) (replaced_disk t p)"
      by (simp add: held_disk_def held_pair_def replaced_disk_def)
    have put: "\<And>condition (mm :: node_memory_state). last_accepted_position mm = last_accepted_position ?memory \<Longrightarrow>
        last_accepted_value mm = last_accepted_value ?memory \<Longrightarrow>
        last_accepted_configuration mm = last_accepted_configuration ?memory \<Longrightarrow>
        values_published (java_put state node condition mm {})"
    proof -
      fix condition and mm :: node_memory_state
      assume eqs: "last_accepted_position mm = last_accepted_position ?memory"
        "last_accepted_value mm = last_accepted_value ?memory"
        "last_accepted_configuration mm = last_accepted_configuration ?memory"
      have "java_started state node \<Longrightarrow> held_pair
          (java_messages state \<union> {})
          (last_accepted_position mm)
          (last_accepted_value mm)
          (last_accepted_configuration mm)"
        using same_pair[OF eqs(1) eqs(2) eqs(3)] by simp
      then show "values_published (java_put state node condition mm {})"
        by (rule java_put_values[OF ok])
    qed
    have persist: "\<And>condition (mm :: node_memory_state) new_disks. last_accepted_position mm = last_accepted_position ?memory \<Longrightarrow>
        last_accepted_value mm = last_accepted_value ?memory \<Longrightarrow>
        last_accepted_configuration mm = last_accepted_configuration ?memory \<Longrightarrow>
        (java_started state node \<Longrightarrow> \<forall>disk \<in> new_disks. held_disk (java_messages state) disk) \<Longrightarrow>
        values_published (java_persist state node condition mm new_disks)"
    proof -
      fix condition and mm :: node_memory_state and new_disks
      assume eqs: "last_accepted_position mm = last_accepted_position ?memory"
        "last_accepted_value mm = last_accepted_value ?memory"
        "last_accepted_configuration mm = last_accepted_configuration ?memory"
        and disks: "java_started state node \<Longrightarrow> \<forall>disk \<in> new_disks. held_disk (java_messages state) disk"
      show "values_published (java_persist state node condition mm new_disks)"
      proof (cases "java_started state node")
        case True
        show ?thesis
          by (rule java_persist_values[OF ok same_pair[OF eqs(1) eqs(2) eqs(3)] disks[OF True]])
      next
        case False
        then have "java_persist state node condition mm new_disks = state" by (simp add: java_persist_def)
        then show ?thesis using ok by simp
      qed
    qed
    have old_disks: "java_started state node \<Longrightarrow> \<forall>disk \<in> java_disks state node. held_disk (java_messages state) disk"
      using ok unfolding values_published_def by blast
    show ?thesis
    proof (cases "node_role ?memory")
      case Master_Eligible
      then show ?thesis
        unfolding Java_Handle_Commit java_call.simps Let_def
        by (simp add: put)
    next
      case Data_Only
      then show ?thesis
        unfolding Java_Handle_Commit java_call.simps Let_def
        by (simp add: persist data_disk old_disks)
    next
      case Coordinating_Only
      then show ?thesis
        unfolding Java_Handle_Commit java_call.simps Let_def
        by (cases "startup_persisted ?memory") (simp_all add: put persist replaced split: prod.splits)
    qed
  next
    case (Java_Restart node new_role chosen_disk)
    show ?thesis
    proof (cases "java_decommissioned state node \<or> chosen_disk \<notin> restart_choices state node")
      case True
      then show ?thesis using ok by (simp add: Java_Restart)
    next
      case valid: False
      then have alive: "\<not> java_decommissioned state node" and chosen: "chosen_disk \<in> restart_choices state node"
        by simp_all
      have choices: "\<forall>disk \<in> restart_choices state node. held_disk (java_messages state) disk"
        using ok by (cases "java_started state node") (auto simp: values_published_def held_disk_def empty_disk_def held_pair_def published_pair_def)
      with chosen have chosen_pair: "held_disk (java_messages state) chosen_disk" by blast
      have disks: "\<forall>disk \<in> restart_disks state node new_role chosen_disk. held_disk (java_messages state) disk"
        using choices chosen_pair by (cases "new_role = Master_Eligible") simp_all
      have memory: "held_pair
          (java_messages state)
          (last_accepted_position (startup_memory new_role chosen_disk))
          (last_accepted_value (startup_memory new_role chosen_disk))
          (last_accepted_configuration (startup_memory new_role chosen_disk))"
        using chosen_pair
        by (cases "new_role = Data_Only") (simp_all add: held_disk_def held_pair_def startup_memory_def)
      show ?thesis unfolding Java_Restart restart_valid[OF alive chosen]
        by (rule values_published_set[OF ok _ disks]) (use memory in simp)
    qed
  next
    case (Java_Decommission node)
    show ?thesis unfolding Java_Decommission java_call.simps
      using ok by (auto simp: values_published_def java_started_def java_memory_def java_disks_def split: if_splits)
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
  by (cases action) (auto simp: java_put_def java_persist_def Let_def split: if_splits option.splits prod.splits role.splits)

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
qed (auto simp: java_put_def java_persist_def Let_def split: if_splits option.splits prod.splits role.splits)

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
