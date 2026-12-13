Require Import code.theories.Prelude.
Require Import code.theories.ProgramGraph.
Require Import code.theories.TransitionSystem.
Require Import code.theories.Monitor.
Require Import code.theories.ParallelComp.
Require Import code.theories.Examples.HTTP.
Require Import code.theories.Examples.HTTPMonitor.
Require Import Arith.
Require Import Lia.

(*_________________Single Trace verification section:_________________________ *)
Record HTTPStep := mkHTTPStep {
  hs_loc     : HandlerLoc;
  hs_500_mon  : MonitorStatus;
  hs_auth_mon     : MonitorStatus;
  hs_retry_mon     : MonitorStatus;
  hs_act     : HandlerAct;
  hs_status  : nat;
  hs_admin   : nat;
  hs_token   : nat;
  hs_authz   : nat;
  hs_retries : nat;
}.

Definition http_monitors (v a t db : nat) : list (MonEntry HandlerAct Eval) := [
  mk_entry HTTPValidQ
    (fun q act env => mon_bridge robust_mon_loc_eqb (robustness_monitor_pg v a t db) handler_act_eqb q act env)
    (fun q => match q with HTTPValidQ => MonValid | HTTPInvalidQ => MonInvalid end);
 
  mk_entry SecValidQ
    (fun q act env => mon_bridge security_mon_loc_eqb (security_monitor_pg v a t db) handler_act_eqb q act env)
    (fun q => match q with SecValidQ => MonValid | SecInvalidQ => MonInvalid end);
    
  mk_entry RetryValidQ
    (fun q act env => mon_bridge retry_mon_loc_eqb (retry_monitor_pg v a t db) handler_act_eqb q act env)
    (fun q => match q with RetryValidQ => MonValid | RetryInvalidQ => MonInvalid end)
].
Definition get_at {Act Env : Type}
    (entries : list (MonEntry Act Env)) (pos : nat) : MonitorStatus :=
  match List.nth_error entries pos with
  | Some e => entry_status e
  | None   => MonValid
  end.

Definition show_http_step
    (s : HandlerLoc * list (MonEntry HandlerAct Eval) * HandlerAct * Eval)
    : HTTPStep :=
  match s with
  | (loc, entries, act, e) =>
      mkHTTPStep loc
        (get_at entries 0)
        (get_at entries 1)
        (get_at entries 2)
        act
        (e var_status) (e var_is_admin_path) (e var_has_token)
        (e var_is_authorized) (e var_repeat_attempts)
  end.

Definition show_http_trace
    (trace : list (HandlerLoc * list (MonEntry HandlerAct Eval) * HandlerAct * Eval))
    : list HTTPStep :=
  map show_http_step trace.

Definition run_http (v a t db fuel : nat) :=
  generate_synchronized_trace
    (prog_bridge handler_loc_eqb (handler_pg v a t db))
    (fun entries act env => step_all_entries entries act env)
    fuel
    HStart
    (http_monitors v a t db)
    (http_init_eval v a t db).

Fixpoint verify_http_safe
    (trace : list (HandlerLoc * list (MonEntry HandlerAct Eval) * HandlerAct * Eval))
    : bool :=
  match trace with
  | [] => true
  | (_, entries, _, _) :: rest =>
      if monitor_status_eqb (get_at entries 0) MonInvalid then false
      else if monitor_status_eqb (get_at entries 1) MonInvalid then false
      else if monitor_status_eqb (get_at entries 2) MonInvalid then false
      else verify_http_safe rest
  end.
  
Time Eval compute  in (show_http_trace (run_http 0 1 1 1 1000)).
Time Eval compute  in (verify_http_safe (run_http 0 1 1 1 1000)).

(*________________________________Proof Section (Not finished or used in paper_______________________________*)
Definition http_combined_retry_ts (v a t db : nat) :=
 
    TS_parallel_sync
      (TS_of_PG (handler_pg v a t db) handler_loc_eqb (http_init_eval v a t db))
      (TS_of_PG (retry_monitor_pg v a t db) retry_mon_loc_eqb (http_init_eval v a t db))
      [ActParse]
      handler_act_eqb.

Definition http_retry_safe  (s : (HandlerLoc * RetryMonQ) * Eval) : Prop :=
  match s with
  | ((HEvaluated, RetryValidQ), e) => Nat.leb (e var_repeat_attempts) (e var_MAX_REPEAT_ATTEMPTS) = true 
  | _                      => True
  end.

Lemma invariant_http_initial :
  forall init_v init_a init_t init_db s,
    TS_init (http_combined_retry_ts init_v init_a init_t init_db) s ->
    http_retry_safe s.
Proof.
  intros init_v init_a init_t init_db s Hinit.

Admitted.

Lemma program_http_safety_preservation :
  forall init_v init_a init_t init_db s a s',
    TS_reachable (http_combined_retry_ts init_v init_a init_t init_db) s ->
    TS_trans (http_combined_retry_ts init_v init_a init_t init_db) s a s' ->
    http_retry_safe s ->
    http_retry_safe s'.
Proof.

Admitted.
Theorem program_Http_safety :
  forall init_v init_a init_t init_db s,
    TS_reachable (http_combined_retry_ts init_v init_a init_t init_db) s ->
    http_retry_safe s.
Proof.
  intros init_v init_a init_t init_db s Hreach.
  induction Hreach as [s Hinit | s a s' Hreach IH Htrans].
  (* Case: Initial *)
  - apply (invariant_http_initial init_v init_a init_t init_db s).
    exact Hinit.
  (* Case: Preserved *)
  - apply( program_http_safety_preservation init_v init_a init_t init_db s a).
    + exact Hreach.
    + exact Htrans.
    + exact IH.
Qed.