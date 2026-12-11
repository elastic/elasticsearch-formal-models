theory Refinement
  imports "Simulation/Disk" "Simulation/Election" "Simulation/Client_Value" "Simulation/Publish_Request" "Simulation/Publish_Response_Commit"
begin


section \<open>Every call is simulated\<close>

text \<open>
  A Java call that respects the caller contract is simulated by at most one transition of the
  abstract model, or by a chain of silent transitions (\<open>abstract_moves\<close>). A call that changes the
  persisted state of a master-eligible node, or that publishes or commits, is a transition. A call
  that the class rejects, or that only changes the transient state of a node, is a stutter: the
  abstract state does not change. A restart of a node is a chain of up to three silent transitions:
  it catches up the abstract node, which does not follow what the worker of a node that is not
  master-eligible writes to disk, with what is on its disk (\<open>simulate_restart_node\<close>).
\<close>

context simulation
begin

theorem simulate_call:
  assumes contract: "caller_contract initial_configuration state action"
  shows "\<exists>next_abstract_state.
           abstract_moves initial_configuration abstract_state next_abstract_state
           \<and> linked initial_configuration (java_call state action) next_abstract_state
           \<and> ((\<forall>leader new_term version new_value new_config previous_config.
                 action = Java_Handle_Client_Value
                              leader
                              new_term
                              version
                              new_value
                              new_config
                              previous_config \<longrightarrow>
                 java_call state action = state) \<longrightarrow>
               publications_sent next_abstract_state = publications_sent abstract_state)"
proof (cases action)
  case (Java_Set_Initial_State node initial_position new_value initial_accepted_config initial_committed_config)
  then have contract_for_case:
    "caller_contract
         initial_configuration
         state
         (Java_Set_Initial_State
              node
              initial_position
              new_value
              initial_accepted_config
              initial_committed_config)"
    using contract by simp
  then show ?thesis using simulate_set_initial_state[OF contract_for_case] Java_Set_Initial_State by (auto simp: abstract_moves_def)
next
  case (Java_Handle_Start_Join voter candidate new_term)
  then have contract_for_case:
    "caller_contract initial_configuration state (Java_Handle_Start_Join voter candidate new_term)"
    using contract by simp
  then show ?thesis using simulate_handle_start_join[OF contract_for_case] Java_Handle_Start_Join by (auto simp: abstract_moves_def)
next
  case (Java_Handle_Join voter voter_role candidate join_term voter_position)
  then have contract_for_case:
    "caller_contract
         initial_configuration
         state
         (Java_Handle_Join voter voter_role candidate join_term voter_position)"
    using contract by simp
  then show ?thesis using simulate_handle_join[OF contract_for_case] Java_Handle_Join by (auto simp: abstract_moves_def)
next
  case (Java_Handle_Client_Value leader new_term version new_value new_config previous_config)
  then have contract_for_case:
    "caller_contract
         initial_configuration
         state
         (Java_Handle_Client_Value leader new_term version new_value new_config previous_config)"
    using contract by simp
  from simulate_handle_client_value[OF contract_for_case]
  obtain next_abstract_state where
    all: "(next_abstract_state = abstract_state
           \<or> abstract_model.transition initial_configuration abstract_state next_abstract_state)
          \<and> linked
                initial_configuration
                (java_call state (Java_Handle_Client_Value
                                      leader
                                      new_term
                                      version
                                      new_value
                                      new_config
                                      previous_config))
                next_abstract_state
          \<and> (java_call state (Java_Handle_Client_Value
                                  leader
                                  new_term
                                  version
                                  new_value
                                  new_config
                                  previous_config)
               \<noteq> state \<longrightarrow>
              (\<exists>new_history. new_history \<notin> publications_sent abstract_state
                             \<and> publications_sent next_abstract_state = insert new_history (publications_sent abstract_state)
                             \<and> position_of_tip_of new_history = \<lparr>
                               position_term    = new_term,
                               position_version = version
                             \<rparr>
                             \<and> tl new_history = publications_accepted abstract_state leader))
          \<and> (java_call state (Java_Handle_Client_Value
                                  leader
                                  new_term
                                  version
                                  new_value
                                  new_config
                                  previous_config)
             =
              state \<longrightarrow>
              publications_sent next_abstract_state = publications_sent abstract_state)"
    by (rule exE)
  have moves: "abstract_moves initial_configuration abstract_state next_abstract_state"
    using conjunct1[OF all] by (auto simp: abstract_moves_def)
  have linked_part:
    "linked initial_configuration (java_call state action) next_abstract_state"
    unfolding Java_Handle_Client_Value using all by (rule conjunct2[THEN conjunct1])
  have stutter_part:
    "java_call state action = state \<longrightarrow>
     publications_sent next_abstract_state = publications_sent abstract_state"
    unfolding Java_Handle_Client_Value using all
    by (rule conjunct2[THEN conjunct2, THEN conjunct2])
  show ?thesis
  proof (rule exI[of _ next_abstract_state], intro conjI impI)
    show "abstract_moves initial_configuration abstract_state next_abstract_state" by (rule moves)
    show "linked initial_configuration (java_call state action) next_abstract_state"
      by (rule linked_part)
  next
    assume "\<forall>leader new_term version new_value new_config previous_config.
              action = Java_Handle_Client_Value
                           leader
                           new_term
                           version
                           new_value
                           new_config
                           previous_config
              \<longrightarrow> java_call state action = state"
    then have "java_call state action = state" using Java_Handle_Client_Value by blast
    then show "publications_sent next_abstract_state = publications_sent abstract_state"
      using stutter_part by (rule mp[rotated])
  qed
next
  case (Java_Handle_Publish_Request node request new_value)
  then have contract_for_case:
    "caller_contract
         initial_configuration
         state
         (Java_Handle_Publish_Request node request new_value)"
    using contract by simp
  then show ?thesis using simulate_handle_publish_request[OF contract_for_case] Java_Handle_Publish_Request by (auto simp: abstract_moves_def)
next
  case (Java_Handle_Publish_Response voter voter_role leader position)
  then have contract_for_case:
    "caller_contract
         initial_configuration
         state
         (Java_Handle_Publish_Response voter voter_role leader position)"
    using contract by simp
  then show ?thesis using simulate_handle_publish_response[OF contract_for_case] Java_Handle_Publish_Response by (auto simp: abstract_moves_def)
next
  case (Java_Handle_Commit node leader position)
  then have contract_for_case:
    "caller_contract initial_configuration state (Java_Handle_Commit node leader position)"
    using contract by simp
  then show ?thesis using simulate_handle_commit[OF contract_for_case] Java_Handle_Commit by (auto simp: abstract_moves_def)
next
  case (Java_Restart node new_role)
  then have contract_for_case:
    "caller_contract initial_configuration state (Java_Restart node new_role)"
    using contract by simp
  then show ?thesis using simulate_restart_node[OF contract_for_case] Java_Restart by (auto simp: abstract_moves_def)
next
  case (Java_Decommission node)
  show ?thesis
  proof (rule exI[of _ abstract_state])
    have "linked initial_configuration (java_call state (Java_Decommission node)) abstract_state"
      using link unfolding linked_def Java_Decommission
      by (auto simp: java_decommissioned_def java_memory_def java_disk_def split: if_splits)
    then show "abstract_moves initial_configuration abstract_state abstract_state
               \<and> linked initial_configuration (java_call state action) abstract_state
               \<and> ((\<forall>leader new_term version new_value new_config previous_config.
                     action = Java_Handle_Client_Value
                                  leader
                                  new_term
                                  version
                                  new_value
                                  new_config
                                  previous_config \<longrightarrow>
                     java_call state action = state) \<longrightarrow> publications_sent abstract_state = publications_sent abstract_state)"
      using Java_Decommission by (simp add: abstract_moves_def)
  qed
next
  case (Java_Claim_Persist node)
  then have contract_for_case:
    "caller_contract initial_configuration state (Java_Claim_Persist node)"
    using contract by simp
  then show ?thesis using simulate_claim_persist[OF contract_for_case] Java_Claim_Persist by (auto simp: abstract_moves_def)
next
  case (Java_Persist_Term node)
  then have contract_for_case:
    "caller_contract initial_configuration state (Java_Persist_Term node)"
    using contract by simp
  then show ?thesis using simulate_persist_term[OF contract_for_case] Java_Persist_Term by (auto simp: abstract_moves_def)
next
  case (Java_Persist_State node)
  then have contract_for_case:
    "caller_contract initial_configuration state (Java_Persist_State node)"
    using contract by simp
  then show ?thesis using simulate_persist_state[OF contract_for_case] Java_Persist_State by (auto simp: abstract_moves_def)
qed

end

theorem java_refinement:
  assumes reach: "java_reachable initial_configuration state"
  shows "\<exists>abstract_state. abstract_model.abstract_reachable initial_configuration abstract_state
                          \<and> linked initial_configuration state abstract_state"
  using reach
proof (induction rule: java_reachable.induct)
  case init
  show ?case by (intro exI[of _ "abstract_model.bootstrapped initial_configuration"] conjI)
      (rule abstract_model.abstract_reachable.boot[OF init.hyps(2)], rule linked_initial)
next
  case (advance state action)
  then obtain abstract_state where abstract_state:
    "abstract_model.abstract_reachable initial_configuration abstract_state"
    "linked initial_configuration state abstract_state" by blast
  show ?case
  proof (cases "java_call state action = state")
    case True
    with abstract_state show ?thesis by (intro exI[of _ abstract_state]) simp
  next
    case False
    have nonempty: "initial_configuration \<noteq> {}"
      using abstract_state(1) abstract_model.abstract_reachable_nonempty by blast
    interpret simulation initial_configuration state abstract_state by (unfold_locales; fact)
    from simulate_call[OF advance.hyps(2)[rule_format, OF False]]
    obtain next_abstract_state where
      step: "abstract_moves initial_configuration abstract_state next_abstract_state"
      and link: "linked initial_configuration (java_call state action) next_abstract_state" by blast
    have "abstract_model.abstract_reachable initial_configuration next_abstract_state"
      using abstract_state(1) step by (rule abstract_moves_reachable)
    with link show ?thesis by blast
  qed
qed

end
