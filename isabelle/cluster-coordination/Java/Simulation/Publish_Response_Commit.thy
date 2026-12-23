theory Publish_Response_Commit
  imports "../Link"
begin


context simulation
begin

text \<open>
  Proof aids for the simulation of \<open>handlePublishResponse\<close> and \<open>handleCommit\<close>.

  \<^item> \<open>quorum_votes_nonempty\<close>: a quorum of a configuration is not empty.
\<close>

lemma quorum_votes_nonempty:
  assumes "quorum configuration votes"
  shows "votes \<noteq> {}"
  using assms unfolding quorum_def majority_def by auto

lemma simulate_handle_publish_response:
  assumes contract: "caller_contract
                         initial_configuration
                         state
                         (Java_Handle_Publish_Response voter voter_role leader position)"
  shows "\<exists>next_abstract_state. (next_abstract_state = abstract_state
                                \<or> abstract_model.transition
                                      initial_configuration
                                      abstract_state
                                      next_abstract_state)
                               \<and> linked
                                     initial_configuration
                                     (java_call state (Java_Handle_Publish_Response
                                                           voter
                                                           voter_role
                                                           leader
                                                           position))
                                     next_abstract_state
                               \<and> publications_sent next_abstract_state = publications_sent abstract_state"
proof -
  let ?leader_state = "java_memory state leader"
  from contract have master: "node_role ?leader_state = Master_Eligible"
    and sent: "Response_Msg voter voter_role (address_of state leader) position \<in> java_messages state" by simp_all
  have leader_started: "java_started state leader" by (rule java_started_of_role) (simp add: master)
  then have alive: "\<not> java_decommissioned state leader" by simp
  have nl: "node_link initial_configuration abstract_state leader ?leader_state"
    by (rule linkedD(1)[OF link alive master])
  have sr: "\<And>supporter. supporter \<in> publish_votes ?leader_state \<Longrightarrow>
      Response_Msg
          supporter
          Master_Eligible
          (address_of state leader)
          (last_published_position ?leader_state) \<in> java_messages state"
    using linkedD(2)[OF link alive master] by simp
  let ?published_history = "abstract_model.current_published_history abstract_state leader"
  let ?new_votes = "if voter_role = Master_Eligible then insert voter (publish_votes ?leader_state) else publish_votes ?leader_state"
  let ?new_leader_state = "?leader_state\<lparr>publish_votes := ?new_votes\<rparr>"
  have master': "node_role ?new_leader_state = Master_Eligible" using master by simp
  show ?thesis
  proof (cases "election_won ?leader_state \<and> position = last_published_position ?leader_state")
    case False
    have "java_call state (Java_Handle_Publish_Response voter voter_role leader position) = state"
      unfolding java_call.simps Let_def by (rule java_put_rejected) (use False in simp)
    with link show ?thesis by (intro exI[of _ abstract_state]) simp
  next
    case True
    then have won: "election_won ?leader_state" and position: "position = last_published_position ?leader_state" by simp_all
    let ?new_messages = "if java_is_publish_quorum ?leader_state ?new_votes then {Commit_Msg
                                                                                      leader
                                                                                      destination
                                                                                      position
                                                                                  | destination.
                                                                                    \<exists>request payload. Publish_Msg
                                                                                                          (address_of state leader)
                                                                                                          destination
                                                                                                          request
                                                                                                          payload
                                                                                                         \<in> java_messages state
                                                                                                      \<and> publication_position request = position} else {}"
    let ?new_state = "(java_set state leader (disk_of ?new_leader_state) (?new_leader_state))\<lparr>java_messages := java_messages state \<union> ?new_messages\<rparr>"
    have jc: "java_call state (Java_Handle_Publish_Response voter voter_role leader position) = ?new_state"
      using True master' leader_started by (simp add: Let_def java_put_def)
    have active: "abstract_model.active_leader abstract_state leader"
      using won node_linkD(3)[OF nl master] by simp
    have term_match: "position_term position = current_term_of abstract_state leader" using position node_linkD(1)[OF nl] by simp
    have replies: "\<forall>supporter\<in>?new_votes. Response_Msg
                                              supporter
                                              Master_Eligible
                                              (address_of state leader)
                                              position \<in> java_messages state"
      using sent position sr by (cases "voter_role = Master_Eligible") auto
    have local_replies: "\<forall>supporter\<in>publish_votes ?new_leader_state.
        Response_Msg
            supporter
            Master_Eligible
            (address_of state leader)
            (last_published_position ?new_leader_state) \<in> java_messages state \<union> ?new_messages"
      using replies position by auto
    show ?thesis
    proof (cases "java_is_publish_quorum ?leader_state ?new_votes")
      case False
      then have no_new_messages: "?new_messages = {}" by simp
      have nl': "node_link initial_configuration abstract_state leader ?new_leader_state" using nl master by simp
      have "linked initial_configuration ?new_state abstract_state"
        by (rule master_node_update[OF grows_refl master' master nl' _ local_replies])
           (use linkedD(4)[OF link] False no_new_messages in \<open>auto simp: node_frame_def\<close>)
      with jc show ?thesis by (intro exI[of _ abstract_state]) simp
    next
      case True
      have no_new_messages: "\<And>message. message \<in> ?new_messages \<Longrightarrow> \<exists>destination. message = Commit_Msg
                                                                                             leader
                                                                                             destination
                                                                                             position"
        using True by auto
      have "?new_votes \<noteq> {}" using True quorum_votes_nonempty unfolding java_is_publish_quorum_def has_quorum_eq by blast
      then obtain p0 where "p0 \<in> ?new_votes" by blast
      from linkedD(3)[OF link replies[rule_format, OF this]]
      obtain history where mem: "history \<in> publications_sent abstract_state" and tip_position: "position_of_tip_of history = position" by auto
      have ht: "term_of_tip_of history = current_term_of abstract_state leader" by (simp add: tip_position term_match)
      have tip: "?published_history \<in> publications_sent abstract_state" "position_of_tip_of ?published_history = position" "owner_of_tip_of ?published_history = leader"
        "last_published_configuration ?leader_state = config_of_tip_of initial_configuration ?published_history"
        using node_linkD(10)[OF nl won] position node_linkD(1)[OF nl] older_tip_impossible[OF active mem ht]
        unfolding known_tip_def by auto
      have cur: "term_of_tip_of ?published_history = current_term_of abstract_state leader" using tip(2) term_match by simp
      have acks: "\<forall>supporter\<in>?new_votes. (supporter,?published_history) \<in> publish_responses_sent abstract_state"
      proof (intro ballI)
        fix supporter
        assume "supporter \<in> ?new_votes"
        from linkedD(3)[OF link replies[rule_format, OF this]]
        obtain acknowledged_history where acknowledged_history: "acknowledged_history \<in> publications_sent abstract_state" "(supporter,acknowledged_history) \<in> publish_responses_sent abstract_state" "position_of_tip_of acknowledged_history = position" by auto
        have "acknowledged_history = ?published_history" by (rule single_state.unique_publication[OF reach acknowledged_history(1) tip(1)]) (simp add: acknowledged_history(3) tip(2))
        with acknowledged_history(2) show "(supporter,?published_history) \<in> publish_responses_sent abstract_state" by simp
      qed
      let ?next_abstract_state = "abstract_state\<lparr>publications_committed := insert ?published_history (publications_committed abstract_state)\<rparr>"
      have joint: "abstract_model.acknowledged_by_joint_quorum initial_configuration abstract_state ?published_history"
      proof (cases "?published_history \<in> publications_committed abstract_state")
        case True
        from single_state.committed_acknowledged[OF single_state.committed_acknowledged_invariant[OF reach] True]
        show ?thesis .
      next
        case False
        have "last_committed_configuration_of abstract_state leader = last_committed_configuration ?leader_state"
          using node_linkD(7)[OF nl node_link_won_configurations(2)[OF nl won]] \<open>java_is_publish_quorum ?leader_state ?new_votes\<close>
          unfolding java_is_publish_quorum_def has_quorum_eq by (auto dest: quorum_nonempty)
        with \<open>java_is_publish_quorum ?leader_state ?new_votes\<close> tip(4) acks
        have "\<exists>votes. quorum (last_committed_configuration_of abstract_state leader) votes
                      \<and> quorum (config_of_tip_of initial_configuration ?published_history) votes
                      \<and> (\<forall>supporter\<in>votes. (supporter,?published_history) \<in> publish_responses_sent abstract_state)"
          unfolding java_is_publish_quorum_def has_quorum_eq by (intro exI[of _ ?new_votes]) auto
        with single_state.first_commit_quorums_agree[OF reach node_linkD(14)[OF nl master won] False]
        show ?thesis by simp
      qed
      have step: "abstract_model.transition initial_configuration abstract_state ?next_abstract_state"
        by (rule abstract_model.transition.commit[OF active refl tip(1) cur tip(3) joint])
      have nl': "node_link initial_configuration ?next_abstract_state leader ?new_leader_state"
        using node_link_quorum_commits[OF nl subset_insertI] master by simp
      have frame: "other_node \<noteq> leader \<Longrightarrow> node_frame abstract_state ?next_abstract_state other_node" for other_node
        unfolding node_frame_def abstract_model.active_leader_def by simp
      have new: "wire_link ?next_abstract_state message" if "message \<in> java_messages ?new_state" "message \<notin> java_messages state" for message
      proof -
        have ex: "\<exists>destination. message = Commit_Msg leader destination position" using that no_new_messages by auto
        then obtain destination where "message = Commit_Msg leader destination position" by blast
        then show ?thesis using tip by (auto intro!: bexI[of _ ?published_history])
      qed
      have unique: "wire_unique (java_messages ?new_state)"
      proof -
        have "wire_unique (java_messages state \<union> ?new_messages)"
          by (rule wire_unique_control[OF linkedD(4)[OF link]]) (use no_new_messages in blast)
        then show ?thesis by simp
      qed
      have "linked initial_configuration ?new_state ?next_abstract_state"
        by (rule master_node_update[OF transition_grows[OF step] master' master nl' frame local_replies])
           (use new unique in \<open>auto simp: master'\<close>)
      with jc step show ?thesis by (intro exI[of _ ?next_abstract_state]) simp
    qed
  qed
qed

lemma simulate_handle_commit:
  assumes contract: "caller_contract
                         initial_configuration
                         state
                         (Java_Handle_Commit node leader position)"
  shows "\<exists>next_abstract_state. (next_abstract_state = abstract_state
                                \<or> abstract_model.transition
                                      initial_configuration
                                      abstract_state
                                      next_abstract_state)
                               \<and> linked
                                     initial_configuration
                                     (java_call state (Java_Handle_Commit node leader position))
                                     next_abstract_state
                               \<and> publications_sent next_abstract_state = publications_sent abstract_state"
proof (cases "java_started state node")
  case False
  then have "java_call state (Java_Handle_Commit node leader position) = state"
    by (cases "startup_persisted (java_memory state node)")
       (auto simp: Let_def java_put_def java_persist_def split: prod.splits)
  with link show ?thesis by (intro exI[of _ abstract_state]) simp
next
  case started: True
  then have alive: "\<not> java_decommissioned state node" by simp
  let ?node_state = "java_memory state node"
  from contract have sent: "Commit_Msg leader (address_of state node) position \<in> java_messages state"
    and late: "election_won ?node_state
               \<and> position_version position \<noteq> last_published_version ?node_state \<longrightarrow>
        last_committed_configuration ?node_state = last_accepted_configuration ?node_state"
    by (simp_all add: Let_def)
  show ?thesis
  proof (cases "position_term position = current_term ?node_state
                \<and> position = last_accepted_position ?node_state")
    case False
    have "java_call state (Java_Handle_Commit node leader position) = state"
      unfolding java_call.simps Let_def
      by (cases "startup_persisted ?node_state")
         (use False in \<open>auto simp: java_put_def java_persist_def split: prod.splits\<close>)
    with link show ?thesis by (intro exI[of _ abstract_state]) simp
  next
    case True
    then have t0: "position_term position = current_term ?node_state" and position: "position = last_accepted_position ?node_state"
      by (rule conjunct1, rule conjunct2)
    let ?new_node_state = "queue_state (?node_state\<lparr>last_committed_configuration := last_accepted_configuration ?node_state\<rparr>)"
    show ?thesis
    proof (cases "node_role ?node_state = Master_Eligible")
      case master: True
      have nl: "node_link initial_configuration abstract_state node ?node_state" by (rule linkedD(1)[OF link alive master])
      have sr: "\<And>supporter. supporter \<in> publish_votes ?node_state \<Longrightarrow>
          Response_Msg
              supporter
              Master_Eligible
              (address_of state node)
              (last_published_position ?node_state) \<in> java_messages state"
        using linkedD(2)[OF link alive master] by simp
      have ydef: "?new_node_state = ?node_state\<lparr>last_committed_configuration := last_accepted_configuration ?node_state\<rparr>"
        using master by (simp add: queue_state_def)
      have master': "node_role ?new_node_state = Master_Eligible" using master by (simp add: ydef)
      let ?new_state = "java_set state node (disk_of ?new_node_state) (?new_node_state)"
      have jc: "java_call state (Java_Handle_Commit node leader position) = ?new_state"
        unfolding java_call.simps Let_def
        by (cases "startup_persisted ?node_state")
           (use master in \<open>auto simp: java_persist_def split: prod.splits\<close>,
            subst java_put_accepted[OF started True], simp add: master master')+
      have msg_same: "?new_state\<lparr>java_messages := java_messages state\<rparr> = ?new_state"
        by (rule java_state.equality) simp_all
      have replies: "\<forall>supporter\<in>publish_votes ?new_node_state.
          Response_Msg
              supporter
              Master_Eligible
              (address_of state node)
              (last_published_position ?new_node_state) \<in> java_messages state"
        using sr by (auto simp: ydef)
      show ?thesis
      proof (cases "election_won ?node_state
                    \<and> position_version position \<noteq> last_published_version ?node_state")
        case True
        from late[rule_format, OF True]
        have eq: "last_committed_configuration ?node_state = last_accepted_configuration ?node_state" .
        have "?node_state\<lparr>last_committed_configuration := last_accepted_configuration ?node_state\<rparr> = ?node_state"
          by (rule sym, cases ?node_state, use eq in simp)
        then have "?new_node_state = ?node_state" by (rule trans[OF ydef])
        then have "?new_state = state"
          using linkedD(5)[OF link alive master, symmetric] java_set_same[OF started] by simp
        with jc link show ?thesis by (intro exI[of _ abstract_state]) simp
      next
        case nolate: False
        then have guard: "election_won ?node_state \<Longrightarrow> position_version position = last_published_version ?node_state" by simp
        let ?accepted_history = "publications_accepted abstract_state node"
        let ?next_abstract_state = "abstract_state\<lparr>last_committed_configuration_of := (last_committed_configuration_of abstract_state)(node := config_of_tip_of initial_configuration ?accepted_history)\<rparr>"
        show ?thesis
        proof (cases "last_accepted_configuration ?node_state \<noteq> stale_config")
          case real: True
          obtain committed_history where committed: "committed_history \<in> publications_committed abstract_state" and hk: "position_of_tip_of committed_history = position"
            using linkedD(3)[OF link sent] by auto
          have pub: "committed_history \<in> publications_sent abstract_state" by (rule single_state.committed_published[OF single_state.committed_published_invariant[OF reach] committed])
          have pos: "0 < position_term position" using publication_positive[OF single_state.empty_history_unpublished_invariant[OF reach] single_state.published_terms_positive_invariant[OF reach] pub] hk by simp
          have term_matches: "position_term position = current_term_of abstract_state node" using t0 node_linkD(1)[OF nl] by simp
          have match: "position_of_tip_of ?accepted_history = position"
            using node_linkD(4)[OF nl] position pos unfolding normalized_def by simp
          have mem: "?accepted_history \<in> publications_sent abstract_state" using single_state.accepted_history_published[OF single_state.accepted_history_published_invariant[OF reach], of node] match pos by auto
          have same_h: "?accepted_history = committed_history" by (rule single_state.unique_publication[OF reach mem pub]) (simp add: hk match)
          have ack: "?accepted_history \<in> publications_committed abstract_state" using same_h committed by simp
          have cur: "term_of_tip_of ?accepted_history = current_term_of abstract_state node" using match term_matches by simp
          have own: "election_won ?node_state \<Longrightarrow> ?accepted_history = abstract_model.current_published_history abstract_state node"
            using guard position linked_position_equal[OF nl] by auto
          have step: "abstract_model.transition initial_configuration abstract_state ?next_abstract_state"
            by (rule abstract_model.transition.apply_commit[OF ack cur])
          have nonempty: "last_accepted_configuration ?node_state \<noteq> {}"
            using node_linkD(5)[OF nl] mem single_state.empty_history_unpublished[OF single_state.empty_history_unpublished_invariant[OF reach]] by auto
          have cfg: "last_accepted_configuration ?node_state = config_of_tip_of initial_configuration ?accepted_history"
            by (rule node_linkD(6)[OF nl nonempty real])
          have known: "election_won ?node_state \<Longrightarrow> known_tip initial_configuration ?next_abstract_state node (?node_state\<lparr>last_committed_configuration := last_accepted_configuration ?node_state\<rparr>)"
            using node_linkD(10)[OF nl] unfolding known_tip_def by simp
          have nl': "node_link initial_configuration ?next_abstract_state node ?new_node_state"
          proof -
            have pl: "persisted_link initial_configuration ?next_abstract_state node ?new_node_state"
              using nl[unfolded node_link_def, THEN conjunct1] nonempty cfg real
              unfolding ydef persisted_link_def by (auto split: if_splits)
            have act_b: "abstract_model.active_leader ?next_abstract_state node = abstract_model.active_leader abstract_state node"
              unfolding abstract_model.active_leader_def by simp
            have eff: "election_won ?node_state \<Longrightarrow> abstract_model.effective_config
                                                      initial_configuration
                                                      (publications_committed ?next_abstract_state)
                                                      (abstract_model.current_published_history ?next_abstract_state node)
                                                      (last_committed_configuration_of ?next_abstract_state node)"
              using own ack by (simp add: abstract_model.effective_config_def)
            have fv: "abstract_model.fresh_votes ?next_abstract_state node
                                                                          (current_term_of ?next_abstract_state node)
                                                                          (publications_accepted ?next_abstract_state node)
                                                                          (join_votes ?new_node_state)"
              using node_linkD(8)[OF nl] unfolding abstract_model.fresh_votes_def by (simp add: ydef)
            have iq: "election_won ?node_state \<Longrightarrow> java_is_election_quorum ?new_node_state (join_votes ?new_node_state)"
              using node_linkD(9)[OF nl] unfolding java_is_election_quorum_def has_quorum_eq by (simp add: ydef)
            have tl: "transient_link initial_configuration ?next_abstract_state node ?new_node_state"
              using node_linkD(2)[OF nl master] node_linkD(15)[OF nl master] node_linkD(16)[OF nl master]
                act_b eff fv iq known master
              unfolding transient_link_def by (simp add: ydef)
            show ?thesis using pl tl unfolding node_link_def by blast
          qed
          have frame: "other_node \<noteq> node \<Longrightarrow> node_frame abstract_state ?next_abstract_state other_node" for other_node
            unfolding node_frame_def abstract_model.active_leader_def by simp
          have "linked initial_configuration (?new_state\<lparr>java_messages := java_messages state\<rparr>) ?next_abstract_state"
            by (rule master_node_update[OF transition_grows[OF step] master' master nl' frame replies])
               (use linkedD(3)[OF link] linkedD(4)[OF link] in auto)
          then have "linked initial_configuration ?new_state ?next_abstract_state" using msg_same by simp
          with jc step show ?thesis by (intro exI[of _ ?next_abstract_state]) simp
        next
          case False
          have stale: "last_accepted_configuration ?node_state = stale_config" using False by simp
          have not_won: "\<not> election_won ?node_state"
          proof
            assume won: "election_won ?node_state"
            from node_link_won_configurations(1)[OF nl won] stale
            show False by simp
          qed
          have nl': "node_link initial_configuration abstract_state node ?new_node_state" using nl not_won stale master
            unfolding node_link_defs known_tip_def java_is_election_quorum_def has_quorum_eq
              abstract_model.fresh_votes_def abstract_model.active_leader_def ydef
            by (auto split: if_splits)
          have "linked
                    initial_configuration
                    (?new_state\<lparr>java_messages := java_messages state\<rparr>)
                    abstract_state"
            by (rule master_node_update[OF grows_refl master' master nl' _ replies])
               (use linkedD(3)[OF link] linkedD(4)[OF link] in \<open>auto simp: node_frame_def\<close>)
          then have "linked initial_configuration ?new_state abstract_state" using msg_same by simp
          with jc show ?thesis by (intro exI[of _ abstract_state]) simp
        qed
      qed
    next
      case other: False
      have nonmaster: "node_role ?node_state \<noteq> Master_Eligible" using other by simp
      have fields: "node_role ?new_node_state = node_role ?node_state"
        "current_term ?new_node_state = current_term ?node_state"
        "last_accepted_position ?new_node_state = last_accepted_position ?node_state"
        "startup_persisted ?new_node_state = startup_persisted ?node_state"
        "claimed_term ?new_node_state = claimed_term ?node_state"
        "claimed_state ?new_node_state = claimed_state ?node_state"
        "term_queued ?new_node_state = term_queued ?node_state"
        "election_won ?new_node_state = election_won ?node_state"
        "join_votes ?new_node_state = join_votes ?node_state"
        "publish_votes ?new_node_state = publish_votes ?node_state"
        by (simp_all add: queue_state_def)
      have gen: "\<And>new_memory new_disk. node_role new_memory \<noteq> Master_Eligible \<Longrightarrow> \<not> election_won new_memory \<Longrightarrow>
          join_votes new_memory = {} \<Longrightarrow> publish_votes new_memory = {} \<Longrightarrow>
          (node_role new_memory = Data_Only \<Longrightarrow> memory_link abstract_state node new_memory) \<Longrightarrow>
          disk_link initial_configuration abstract_state node new_memory new_disk \<Longrightarrow>
          linked initial_configuration (java_set state node new_disk new_memory) abstract_state"
      proof -
        fix new_memory new_disk
        assume nm: "node_role new_memory \<noteq> Master_Eligible" and nw: "\<not> election_won new_memory"
          and jv: "join_votes new_memory = {}" and pv: "publish_votes new_memory = {}"
          and ml: "node_role new_memory = Data_Only \<Longrightarrow> memory_link abstract_state node new_memory"
          and dl: "disk_link initial_configuration abstract_state node new_memory new_disk"
        show "linked initial_configuration (java_set state node new_disk new_memory) abstract_state"
          by (rule link_update[where node=node, OF link grows_refl])
             (use nm nw jv pv ml dl linkedD(4)[OF link] alive in \<open>auto simp: node_frame_def\<close>)
      qed
      have no_votes: "\<not> election_won ?node_state" "join_votes ?node_state = {}" "publish_votes ?node_state = {}"
        using linkedD(7)[OF link alive nonmaster] linkedD(9)[OF link alive nonmaster] linkedD(10)[OF link alive nonmaster] by simp_all
      have old_link: "disk_link initial_configuration abstract_state node ?node_state (java_disk state node)"
        by (rule linkedD(8)[OF link alive nonmaster])
      have coord_bound: "node_role ?node_state = Coordinating_Only \<Longrightarrow>
          position_term (last_accepted_position ?node_state) \<le> current_term ?node_state"
        using old_link unfolding disk_link_def by simp
      have new_ml: "node_role ?node_state = Data_Only \<Longrightarrow> memory_link abstract_state node ?new_node_state"
        using linkedD(6)[OF link alive] unfolding memory_link_def by (simp add: fields)
      show ?thesis
      proof (cases "node_role ?node_state = Coordinating_Only
                    \<and> (\<exists>t p. startup_persisted ?node_state = Some (t, p))")
        case replace: True
        then obtain t p where coord: "node_role ?node_state = Coordinating_Only"
          and sp: "startup_persisted ?node_state = Some (t, p)" by blast
        let ?new_memory = "?new_node_state\<lparr>startup_persisted := None\<rparr>"
        have t0': "position_term (last_accepted_position ?node_state) = current_term ?node_state"
          using t0 position by metis
        have jc: "java_call state (Java_Handle_Commit node leader position)
                  = java_set state node (replaced_disk t p) ?new_memory"
          unfolding java_call.simps Let_def
          using started True t0' sp coord by (simp add: java_persist_def)
        from old_link coord sp
        have eqs: "t = disk_term (java_disk state node)" "p = disk_position (java_disk state node)"
          "disk_term (java_disk state node) = current_term_of abstract_state node"
          "normalized (disk_position (java_disk state node)) = position_of_tip_of (publications_accepted abstract_state node)"
          and bounds: "disk_term (java_disk state node) \<le> current_term ?node_state"
            "normalized (disk_position (java_disk state node)) \<le> normalized (last_accepted_position ?node_state)"
            "position_term (last_accepted_position ?node_state) \<le> current_term ?node_state"
            "position_term (disk_position (java_disk state node)) \<le> disk_term (java_disk state node)"
          unfolding disk_link_def disk_catch_up_def by (auto simp: sp coord)
        have configs: "disk_configs_ok initial_configuration abstract_state node (replaced_disk t p)"
          by (rule disk_configs_ok_stale) (simp_all add: replaced_disk_def)
        have cu: "disk_catch_up initial_configuration abstract_state node (replaced_disk t p)"
          unfolding disk_catch_up_def using configs eqs bounds by (simp add: replaced_disk_def)
        have dl: "disk_link initial_configuration abstract_state node ?new_memory (replaced_disk t p)"
          unfolding disk_link_def using cu eqs bounds coord by (simp add: replaced_disk_def fields)
        have "linked
                  initial_configuration
                  (java_set state node (replaced_disk t p) ?new_memory)
                  abstract_state"
          by (rule gen) (use dl fields no_votes coord in \<open>simp_all add: fields\<close>)
        with jc show ?thesis by (intro exI[of _ abstract_state]) simp
      next
        case not_replace: False
        have put: "java_put
                       state
                       node
                       (position_term position = current_term ?node_state
                        \<and> position = last_accepted_position ?node_state) ?new_node_state {}
                   = java_set state node (java_disk state node) ?new_node_state"
          by (subst java_put_accepted[OF started True]) (simp add: nonmaster fields)
        have jc: "java_call state (Java_Handle_Commit node leader position)
                  = java_set state node (java_disk state node) ?new_node_state"
        proof (cases "startup_persisted ?node_state")
          case None
          then show ?thesis unfolding java_call.simps Let_def using put by simp
        next
          case (Some tp)
          then obtain t p where sp: "startup_persisted ?node_state = Some (t, p)" by (cases tp) simp
          then have c: "node_role ?node_state \<noteq> Coordinating_Only" using not_replace by blast
          show ?thesis
            unfolding java_call.simps Let_def using put sp c by (auto split: if_splits)
        qed
        have dl: "disk_link initial_configuration abstract_state node ?new_node_state (java_disk state node)"
          by (rule disk_link_memory_update[OF old_link])
             (use fields coord_bound in \<open>simp_all add: fields\<close>)
        have "linked
                  initial_configuration
                  (java_set state node (java_disk state node) ?new_node_state)
                  abstract_state"
          by (rule gen) (use dl fields no_votes new_ml nonmaster in \<open>simp_all add: fields\<close>)
        with jc show ?thesis by (intro exI[of _ abstract_state]) simp
      qed
    qed
  qed
qed

end

end
