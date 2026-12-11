theory Publish_Request
  imports "../Link"
begin

context simulation
begin

text \<open>
  The simulation of \<open>handlePublishRequest\<close>. A master-eligible node's acceptance of a publication
  is the abstract \<open>accept\<close> transition. On a node that is not master-eligible it only changes the
  in-memory state, which the abstract model does not track, so it is a stutter step.
\<close>

lemma publish_request_simulation:
  assumes contract: "caller_contract
                         initial_configuration
                         state
                         (Java_Handle_Publish_Request node request new_value)"
  shows "\<exists>next_abstract_state. (next_abstract_state = abstract_state
                                \<or> abstract_model.transition
                                      initial_configuration
                                      abstract_state
                                      next_abstract_state)
                               \<and> linked
                                     initial_configuration
                                     (java_call state (Java_Handle_Publish_Request
                                                           node
                                                           request
                                                           new_value))
                                     next_abstract_state
                               \<and> publications_sent next_abstract_state = publications_sent abstract_state"
proof (cases "java_started state node")
  case False
  then show ?thesis by (intro exI[of _ abstract_state]) (simp add: Let_def java_put_def link)
next
  case started: True
  then have alive: "\<not> java_decommissioned state node" by simp
  let ?node_memory = "java_memory state node"
  let ?new_node_memory = "queue_state (?node_memory\<lparr>
    last_accepted_position       := publication_position request,
    last_accepted_value          := new_value,
    last_accepted_configuration  := publication_config request,
    last_committed_configuration := publication_previous_config request
  \<rparr>)"
  let ?msgs = "{Response_Msg node (node_role ?node_memory) sender (publication_position request)
                | sender. Publish_Msg sender (address_of state node) request new_value \<in> java_messages state
                  \<and> address_node sender = publication_owner request}"
  let ?cond = "position_term (publication_position request) = current_term ?node_memory
               \<and> \<not> (position_term (publication_position request) = position_term (last_accepted_position ?node_memory)
                    \<and> position_version (publication_position request) \<le> position_version (last_accepted_position ?node_memory))"
  from contract obtain sender where
    sent: "Publish_Msg sender (address_of state node) request new_value \<in> java_messages state" by auto
  show ?thesis
  proof (cases ?cond)
    case False
    note neg = this
    have "java_call state (Java_Handle_Publish_Request node request new_value) = state"
      unfolding java_call.simps Let_def by (rule java_put_rejected) (use False in simp)
    then show ?thesis using link by (intro exI[of _ abstract_state]) simp
  next
    case True
    then have term_eq: "position_term (publication_position request) = current_term ?node_memory"
      and version_increases: "position_term (publication_position request) = position_term (last_accepted_position ?node_memory) \<Longrightarrow>
        position_version (last_accepted_position ?node_memory) < position_version (publication_position request)"
      by auto
    obtain base where history_sent: "request # base \<in> publications_sent abstract_state" and nonempty_configs: "publication_config request \<noteq> {}" "publication_previous_config request \<noteq> {}"
      using linkedD(3)[OF link sent] by auto
    have role': "node_role ?new_node_memory = node_role ?node_memory" by (simp add: queue_state_def)
    have call_result: "java_call state (Java_Handle_Publish_Request node request new_value) =
        (java_set
             state
             node
             (if node_role ?new_node_memory = Master_Eligible then disk_of ?new_node_memory else java_disk state node)
             ?new_node_memory)
          \<lparr>java_messages := java_messages state \<union> ?msgs\<rparr>"
      unfolding java_call.simps Let_def java_put_def by (rule if_P) (rule conjI[OF started True])
    have same_mem: "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_memory (java_call state (Java_Handle_Publish_Request
                                                                                       node
                                                                                       request
                                                                                       new_value)) other_node
                                                     =
                                 java_memory state other_node"
      unfolding call_result by simp
    have same_disk: "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_disk (java_call state (Java_Handle_Publish_Request
                                                                                      node
                                                                                      request
                                                                                      new_value)) other_node
                                                      =
                                  java_disk state other_node"
      unfolding call_result by simp
    have memory_after: "java_memory (java_call state (Java_Handle_Publish_Request
                                                          node
                                                          request
                                                          new_value)) node
                        =
                         ?new_node_memory" unfolding call_result by simp
    have messages_after: "java_messages (java_call state (Java_Handle_Publish_Request
                                                              node
                                                              request
                                                              new_value))
                          =
                           java_messages state \<union> ?msgs"
      unfolding call_result by simp
    have unique: "wire_unique (java_messages state \<union> ?msgs)"
      by (rule wire_unique_control[OF linkedD(4)[OF link]]) simp
    have frame: "other_node \<noteq> node \<Longrightarrow> node_frame abstract_state abstract_state other_node" for other_node by simp
    show ?thesis
    proof (cases "node_role ?node_memory = Master_Eligible")
      case master: True
      let ?old_memory = "java_memory state node"
      let ?updated_memory = "?old_memory\<lparr>
        last_accepted_position       := publication_position request,
        last_accepted_value          := new_value,
        last_accepted_configuration  := publication_config request,
        last_committed_configuration := publication_previous_config request
      \<rparr>"
      have new_memory_eq: "?new_node_memory = ?updated_memory" using master by (simp add: queue_state_def)
      have old_node_link: "node_link initial_configuration abstract_state node ?old_memory"
        by (rule linkedD(1)[OF link alive master])
      let ?msgs' = "{Response_Msg node Master_Eligible sender (publication_position request)
                     | sender. Publish_Msg sender (address_of state node) request new_value \<in> java_messages state
                       \<and> address_node sender = publication_owner request}"
      have msg_eq: "?msgs = ?msgs'" using master by simp
      have same_term: "position_term (publication_position request) = current_term_of abstract_state node"
        using term_eq node_linkD(1)[OF old_node_link] by simp
      let ?new_history = "request # base"
      let ?next_abstract_state = "abstract_state\<lparr>
        publications_accepted           := (publications_accepted abstract_state)(node := ?new_history),
        last_committed_configuration_of := (last_committed_configuration_of abstract_state)(node := previous_config_of_tip_of initial_configuration ?new_history),
        publish_responses_sent          := insert (node,?new_history) (publish_responses_sent abstract_state)
      \<rparr>"
      have positive_term: "0 < position_term (publication_position request)" using publication_positive[OF single_state.empty_history_unpublished_invariant[OF reach] single_state.published_terms_positive_invariant[OF reach] history_sent] by simp
      have term_bound: "position_term (last_accepted_position ?old_memory) \<le> position_term (publication_position request)"
        using single_state.accepted_term_current[OF single_state.accepted_term_current_invariant[OF reach], of node] node_linkD(4)[OF old_node_link] same_term
        by (metis normalized_term)
      obtain accepted_term accepted_version where position: "last_accepted_position ?old_memory = \<lparr>
        position_term    = accepted_term,
        position_version = accepted_version
      \<rparr>"
        by (cases "last_accepted_position ?old_memory") auto
      have increase: "accepted_version < position_version (publication_position request)" if "accepted_term = position_term (publication_position request)"
        using that position version_increases by auto
      have "normalized (last_accepted_position ?old_memory) < publication_position request"
      proof (cases "accepted_term = 0")
        case True
        then show ?thesis using position positive_term by (simp add: normalized_def position_less_iff)
      next
        case False
        from term_bound position have "accepted_term \<le> position_term (publication_position request)" by simp
        then have "accepted_term < position_term (publication_position request)
                   \<or> accepted_term = position_term (publication_position request)" by (simp add: le_less)
        then show ?thesis using position False increase by (auto simp: normalized_def position_le_iff position_less_iff)
      qed
      then have position_increases: "position_of_tip_of (publications_accepted abstract_state node) < position_of_tip_of ?new_history"
        using node_linkD(4)[OF old_node_link] by simp
      have step: "abstract_model.transition initial_configuration abstract_state ?next_abstract_state"
        by (rule abstract_model.transition.accept[OF history_sent _ position_increases]) (simp add: same_term)
      have grow: "grows abstract_state ?next_abstract_state" by (rule transition_grows[OF step])
      have new_term_matches: "term_of_tip_of ?new_history = current_term_of abstract_state node" using same_term by simp
      have fresh_join_votes: "abstract_model.fresh_votes ?next_abstract_state node
                                                                                  (current_term_of ?next_abstract_state node)
                                                                                  (publications_accepted ?next_abstract_state node)
                                                                                  (join_votes ?updated_memory)"
        using fresh_frame[OF grow node_linkD(8)[OF old_node_link] less_imp_le[OF position_increases], of "join_votes ?old_memory"] by simp
      have active: "abstract_model.active_leader abstract_state node" if "election_won ?old_memory" using that node_linkD(3)[OF old_node_link master] by simp
      have at_tip: "abstract_model.current_published_history abstract_state node = ?new_history" if won: "election_won ?old_memory"
      proof -
        have "term_of_tip_of (abstract_model.current_published_history abstract_state node) = current_term_of abstract_state node"
          using node_linkD(10)[OF old_node_link won] node_linkD(1)[OF old_node_link] older_tip_impossible[OF active[OF won] history_sent new_term_matches]
          unfolding known_tip_def by auto
        then have published: "single_state.has_published_in_current_term abstract_state node"
          using active[OF won] unfolding single_state.has_published_in_current_term_def by simp
        then show ?thesis using single_state.accept_at_current_published_history[OF reach
            single_state.current_published_history_ok_current_published_history_accepted[OF single_state.current_published_history_ok_invariant[OF reach]]
            published history_sent new_term_matches position_increases] by simp
      qed
      have leader: "java_is_election_quorum ?updated_memory (join_votes ?updated_memory)
                    \<and> known_tip initial_configuration ?next_abstract_state node ?updated_memory" if won: "election_won ?old_memory"
      proof -
        have old_tip: "known_tip initial_configuration abstract_state node ?old_memory" by (rule node_linkD(10)[OF old_node_link won])
        with at_tip[OF won] same_term node_linkD(1)[OF old_node_link] history_sent
        show ?thesis using node_linkD(9)[OF old_node_link won] unfolding known_tip_def java_is_election_quorum_def by auto
      qed
      have new_link: "node_link initial_configuration ?next_abstract_state node ?updated_memory"
      proof -
        have persisted: "persisted_link initial_configuration ?next_abstract_state node ?updated_memory"
          using old_node_link positive_term nonempty_configs unfolding node_link_def persisted_link_def by (auto simp: normalized_def split: if_splits)
        have active_leader_unchanged: "abstract_model.active_leader ?next_abstract_state node = abstract_model.active_leader abstract_state node"
          unfolding abstract_model.active_leader_def by simp
        have started_eq: "started_join_since_last_reboot ?old_memory \<Longrightarrow> election_won ?old_memory = abstract_model.active_leader abstract_state node"
          by (rule node_linkD(15)[OF old_node_link master])
        have effective: "election_won ?old_memory \<Longrightarrow> abstract_model.effective_config
                                                        initial_configuration
                                                        (publications_committed ?next_abstract_state)
                                                        (abstract_model.current_published_history ?next_abstract_state node)
                                                        (last_committed_configuration_of ?next_abstract_state node)"
        proof -
          assume won: "election_won ?old_memory"
          have "abstract_model.current_published_history ?next_abstract_state node = ?new_history"
            using at_tip[OF won] by (simp add: abstract_model.last_published_history_of_update_publications_accepted)
          then show ?thesis by (simp add: abstract_model.effective_config_def)
        qed
        have transient: "transient_link initial_configuration ?next_abstract_state node ?updated_memory"
          using node_linkD(2)[OF old_node_link master] node_linkD(16)[OF old_node_link master] started_eq active_leader_unchanged effective fresh_join_votes leader master
          unfolding transient_link_def by simp
        show ?thesis using persisted transient unfolding node_link_def by blast
      qed
      have response_wire_link: "\<And>message. message \<in> ?msgs' \<Longrightarrow> wire_link ?next_abstract_state message"
        using history_sent by (auto intro!: bexI[of _ ?new_history])
      have publish_votes_eq: "publish_votes ?updated_memory = publish_votes ?old_memory" by simp
      have frame': "\<And>other_node. other_node \<noteq> node \<Longrightarrow> node_frame abstract_state ?next_abstract_state other_node"
        unfolding node_frame_def abstract_model.active_leader_def by auto
      have linked_after: "linked initial_configuration (java_call state (Java_Handle_Publish_Request
                                                                             node
                                                                             request
                                                                             new_value)) ?next_abstract_state"
      proof (rule link_update[OF link grow _ _ frame'])
        show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_memory (java_call state (Java_Handle_Publish_Request
                                                                                 node
                                                                                 request
                                                                                 new_value)) other_node
                                               =
                                                java_memory state other_node
                                               \<and> java_disk (java_call state (Java_Handle_Publish_Request
                                                                                 node
                                                                                 request
                                                                                 new_value)) other_node
                                                 =
                                                  java_disk state other_node"
          using same_mem same_disk by blast
        show "node_role (java_memory (java_call state (Java_Handle_Publish_Request
                                                           node
                                                           request
                                                           new_value)) node)
              =
               Master_Eligible \<Longrightarrow>
            node_link
                initial_configuration
                ?next_abstract_state
                node
                (java_memory (java_call state (Java_Handle_Publish_Request node request new_value)) node)"
          unfolding memory_after new_memory_eq by (intro impI new_link)
        show "node_role (java_memory (java_call state (Java_Handle_Publish_Request
                                                           node
                                                           request
                                                           new_value)) node)
              =
               Master_Eligible \<Longrightarrow>
            java_disk (java_call state (Java_Handle_Publish_Request node request new_value)) node
            = disk_of (java_memory (java_call state (Java_Handle_Publish_Request
                                                         node
                                                         request
                                                         new_value)) node)"
          unfolding call_result using master role' by (simp)
        show "node_role (java_memory (java_call state (Java_Handle_Publish_Request
                                                           node
                                                           request
                                                           new_value)) node)
              =
               Master_Eligible \<Longrightarrow>
            \<forall>voter\<in>publish_votes (java_memory (java_call state (Java_Handle_Publish_Request
                                                                    node
                                                                    request
                                                                    new_value)) node).
              Response_Msg
                  voter
                  Master_Eligible
                  (address_of (java_call state (Java_Handle_Publish_Request node request new_value)) node)
                  (last_published_position (java_memory (java_call state (Java_Handle_Publish_Request
                                                                              node
                                                                              request
                                                                              new_value)) node))
              \<in> java_messages (java_call state (Java_Handle_Publish_Request node request new_value))"
          unfolding memory_after new_memory_eq messages_after using linkedD(2)[OF link alive master] by simp
        show "node_role (java_memory (java_call state (Java_Handle_Publish_Request
                                                           node
                                                           request
                                                           new_value)) node)
              =
               Data_Only \<Longrightarrow>
            memory_link ?next_abstract_state node (java_memory (java_call state (Java_Handle_Publish_Request
                                                                                     node
                                                                                     request
                                                                                     new_value)) node)"
          unfolding call_result using master role' by (simp)
        show "node_role (java_memory (java_call state (Java_Handle_Publish_Request
                                                           node
                                                           request
                                                           new_value)) node) \<noteq> Master_Eligible \<Longrightarrow>
            \<not> election_won (java_memory (java_call state (Java_Handle_Publish_Request
                                                              node
                                                              request
                                                              new_value)) node)
            \<and> join_votes (java_memory (java_call state (Java_Handle_Publish_Request
                                                            node
                                                            request
                                                            new_value)) node)
              =
               {}
            \<and> publish_votes (java_memory (java_call state (Java_Handle_Publish_Request
                                                               node
                                                               request
                                                               new_value)) node)
              =
               {}"
          unfolding call_result using master role' by (simp)
        show "node_role (java_memory (java_call state (Java_Handle_Publish_Request
                                                           node
                                                           request
                                                           new_value)) node) \<noteq> Master_Eligible \<Longrightarrow>
            disk_link
                initial_configuration
                ?next_abstract_state
                node
                (java_memory (java_call state (Java_Handle_Publish_Request node request new_value)) node)
                (java_disk (java_call state (Java_Handle_Publish_Request node request new_value)) node)"
          unfolding call_result using master role' by (simp)
        show "java_messages state \<subseteq> java_messages (java_call state (Java_Handle_Publish_Request
                                                                        node
                                                                        request
                                                                        new_value))"
          unfolding messages_after by blast
        show "\<And>message. message \<in> java_messages (java_call state (Java_Handle_Publish_Request
                                                                      node
                                                                      request
                                                                      new_value)) \<Longrightarrow>
            message \<notin> java_messages state \<Longrightarrow> wire_link ?next_abstract_state message"
          unfolding messages_after using response_wire_link msg_eq by auto
        show "wire_unique (java_messages (java_call state (Java_Handle_Publish_Request
                                                               node
                                                               request
                                                               new_value)))"
          unfolding messages_after by (rule unique)
        show "\<And>other_node. other_node \<noteq> node \<Longrightarrow>
            java_node (java_call state (Java_Handle_Publish_Request node request new_value)) other_node = java_node state other_node"
          unfolding call_result by simp
        show "\<not> java_decommissioned (java_call state (Java_Handle_Publish_Request
                                                          node
                                                          request
                                                          new_value)) node"
          unfolding call_result by simp
      qed
      show ?thesis using step linked_after by (intro exI[of _ ?next_abstract_state]) simp
    next
      case nonmaster: False
      let ?after = "java_call state (Java_Handle_Publish_Request node request new_value)"
      have positive_term: "0 < position_term (publication_position request)"
        using publication_positive[OF single_state.empty_history_unpublished_invariant[OF reach]
            single_state.published_terms_positive_invariant[OF reach] history_sent] by simp
      have new_greater: "position_term (last_accepted_position ?node_memory) \<le> current_term ?node_memory \<Longrightarrow>
          normalized (last_accepted_position ?node_memory) \<le> publication_position request"
      proof -
        assume term_bounded: "position_term (last_accepted_position ?node_memory) \<le> current_term ?node_memory"
        show ?thesis
        proof (cases "position_term (last_accepted_position ?node_memory) = 0")
          case True
          then show ?thesis using positive_term by (simp add: normalized_def position_le_iff)
        next
          case False
          then have "normalized (last_accepted_position ?node_memory) = last_accepted_position ?node_memory" by (simp add: normalized_def)
          moreover have "last_accepted_position ?node_memory \<le> publication_position request"
            using term_bounded term_eq version_increases by (cases "last_accepted_position ?node_memory") (auto simp: position_le_iff)
          ultimately show ?thesis by simp
        qed
      qed
      have published_position: "\<exists>publication_history\<in>publications_sent abstract_state. position_of_tip_of publication_history = publication_position request"
        using history_sent by (intro bexI[of _ "request # base"]) simp_all
      have mem_link: "node_role ?node_memory = Data_Only \<Longrightarrow>
          memory_link abstract_state node ?new_node_memory
          \<and> normalized (last_accepted_position ?node_memory) \<le> normalized (last_accepted_position ?new_node_memory)"
      proof -
        assume data: "node_role ?node_memory = Data_Only"
        from linkedD(6)[OF link alive data]
        have tip_le: "position_of_tip_of (publications_accepted abstract_state node) \<le> normalized (last_accepted_position ?node_memory)"
          and term_bounded: "position_term (last_accepted_position ?node_memory) \<le> current_term ?node_memory"
          and startup_term: "current_term_of abstract_state node \<le> current_term ?node_memory"
          unfolding memory_link_def by auto
        have greater: "normalized (last_accepted_position ?node_memory) \<le> publication_position request" by (rule new_greater[OF term_bounded])
        have tip_new: "position_of_tip_of (publications_accepted abstract_state node) \<le> publication_position request"
          using tip_le greater by order
        show "memory_link abstract_state node ?new_node_memory
              \<and> normalized (last_accepted_position ?node_memory) \<le> normalized (last_accepted_position ?new_node_memory)"
          using tip_new greater term_bounded term_eq positive_term startup_term published_position
          unfolding memory_link_def queue_state_def by (auto simp: normalized_def split: if_splits)
      qed
      have coord_facts: "node_role ?node_memory = Coordinating_Only \<Longrightarrow>
          current_term ?node_memory \<le> current_term ?new_node_memory
          \<and> normalized (last_accepted_position ?node_memory) \<le> normalized (last_accepted_position ?new_node_memory)
          \<and> position_term (last_accepted_position ?new_node_memory) \<le> current_term ?new_node_memory"
      proof -
        assume coordinating: "node_role ?node_memory = Coordinating_Only"
        have term_bounded: "position_term (last_accepted_position ?node_memory) \<le> current_term ?node_memory"
          using linkedD(8)[OF link alive nonmaster] coordinating unfolding disk_link_def by simp
        have greater: "normalized (last_accepted_position ?node_memory) \<le> publication_position request" by (rule new_greater[OF term_bounded])
        show "current_term ?node_memory \<le> current_term ?new_node_memory
              \<and> normalized (last_accepted_position ?node_memory) \<le> normalized (last_accepted_position ?new_node_memory)
              \<and> position_term (last_accepted_position ?new_node_memory) \<le> current_term ?new_node_memory"
          using greater term_eq positive_term unfolding queue_state_def by (auto simp: normalized_def split: if_splits)
      qed
      have linked_after: "linked initial_configuration ?after abstract_state"
      proof (rule link_update[OF link grows_refl _ _ frame])
        show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_memory ?after other_node = java_memory state other_node
                                               \<and> java_disk ?after other_node = java_disk state other_node"
          using same_mem same_disk by blast
        show "node_role (java_memory ?after node) = Master_Eligible \<Longrightarrow>
            node_link initial_configuration abstract_state node (java_memory ?after node)"
          unfolding call_result using nonmaster role' by simp
        show "node_role (java_memory ?after node) = Master_Eligible \<Longrightarrow>
            java_disk ?after node = disk_of (java_memory ?after node)"
          unfolding call_result using nonmaster role' by simp
        show "node_role (java_memory ?after node) = Master_Eligible \<Longrightarrow>
            \<forall>voter\<in>publish_votes (java_memory ?after node).
              Response_Msg
                  voter
                  Master_Eligible
                  (address_of ?after node)
                  (last_published_position (java_memory ?after node)) \<in> java_messages ?after"
          unfolding call_result using nonmaster role' by simp
        show "node_role (java_memory ?after node) = Data_Only \<Longrightarrow> memory_link
                                                                    abstract_state
                                                                    node
                                                                    (java_memory ?after node)"
          unfolding memory_after using role' mem_link by simp
        show "node_role (java_memory ?after node) \<noteq> Master_Eligible \<Longrightarrow>
            \<not> election_won (java_memory ?after node)
            \<and> join_votes (java_memory ?after node) = {}
            \<and> publish_votes (java_memory ?after node) = {}"
          unfolding memory_after using linkedD(7)[OF link alive nonmaster] linkedD(9)[OF link alive nonmaster]
            linkedD(10)[OF link alive nonmaster] by (simp add: queue_state_def)
        show "node_role (java_memory ?after node) \<noteq> Master_Eligible \<Longrightarrow>
            disk_link
                initial_configuration
                abstract_state
                node
                (java_memory ?after node)
                (java_disk ?after node)"
        proof -
          have "disk_link initial_configuration abstract_state node ?new_node_memory (java_disk state node)"
            by (rule disk_link_memory_update[OF linkedD(8)[OF link alive nonmaster]])
               (use role' mem_link coord_facts in \<open>simp_all add: queue_state_def\<close>)
          then show "node_role (java_memory ?after node) \<noteq> Master_Eligible \<Longrightarrow> ?thesis" unfolding call_result using nonmaster role' by simp
        qed
        show "java_messages state \<subseteq> java_messages ?after" unfolding messages_after by blast
        show "\<And>message. message \<in> java_messages ?after \<Longrightarrow> message \<notin> java_messages state \<Longrightarrow> wire_link abstract_state message"
          unfolding messages_after using nonmaster history_sent by auto
        show "wire_unique (java_messages ?after)" unfolding messages_after by (rule unique)
        show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_node ?after other_node = java_node state other_node"
          unfolding call_result by simp
        show "\<not> java_decommissioned ?after node" unfolding call_result by simp
      qed
      show ?thesis using linked_after by (intro exI[of _ abstract_state]) simp
    qed
  qed
qed

lemma simulate_handle_publish_request:
  assumes "caller_contract
               initial_configuration
               state
               (Java_Handle_Publish_Request node request new_value)"
  shows "\<exists>next_abstract_state. (next_abstract_state = abstract_state
                                \<or> abstract_model.transition
                                      initial_configuration
                                      abstract_state
                                      next_abstract_state)
                               \<and> linked
                                     initial_configuration
                                     (java_call state (Java_Handle_Publish_Request
                                                           node
                                                           request
                                                           new_value))
                                     next_abstract_state
                               \<and> publications_sent next_abstract_state = publications_sent abstract_state"
  by (rule publish_request_simulation[OF assms])

end

end
