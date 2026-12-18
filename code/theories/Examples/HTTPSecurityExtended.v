Require Import code.theories.Prelude.
Require Import code.theories.ProgramGraph.
Require Import code.theories.Monitor.
Require Import code.theories.ParallelComp.
Require Import code.theories.Examples.HTTP.

Require Import code.theories.SafetyFormula.

(* Actual selected transition, not a predicted effect. *)
Record Observation := obs { source : HandlerLoc; before : Eval;
  action : HandlerAct; target : HandlerLoc; after : Eval }.
Definition impliesb (a b : bool) := negb a || b.
Definition process (o : Observation) := handler_act_eqb (action o) ActProcess.
Definition parse (o : Observation) := handler_act_eqb (action o) ActParse.
Definition status (o : Observation) := after o var_status.
Definition policy_R o := impliesb (process o) (status o <? 500).
Definition policy_A o := impliesb (process o && (after o var_is_admin_path =? 1) && (status o =? 200)) (after o var_has_token =? 1).
Definition policy_T o := impliesb (parse o) (after o var_repeat_attempts <? after o var_MAX_REPEAT_ATTEMPTS).
Definition policy_C o := impliesb (process o)
 (impliesb (after o var_is_authorized =? 1)
 ((after o var_req_is_valid =? 1) && ((after o var_is_admin_path =? 0) || (after o var_has_token =? 1))) &&
 impliesb (status o =? 200) (after o var_is_authorized =? 1)).
Definition policy_I o := impliesb (process o && (status o =? 400))
 (after o var_repeat_attempts =? S (before o var_repeat_attempts)) &&
 impliesb (process o && (status o =? 200)) (after o var_repeat_attempts =? 0).
(* All six monitors are generated from logical specifications. *)
Definition initial_event o := handler_act_eqb (action o) ActInit.
Definition parsing_event o := parse o && handler_loc_eqb (source o) HReceived.
Definition retry_event o := parse o && handler_loc_eqb (source o) HEvaluated.
Definition complete_event o := handler_act_eqb (action o) ActComplete.
Definition formula_H : SafetyFormula Observation :=
 Both (WeakUntil (fun o => negb (process o)) parsing_event)
 (Both (WeakUntil (fun o => negb (complete_event o)) process)
 (AfterUntil retry_event (fun o => negb (process o || complete_event o)) parsing_event)).
Definition formulas : list (SafetyFormula Observation) :=
 [Always policy_R; Always policy_A; Always policy_T; Always policy_C; Always policy_I; formula_H].
Definition all_monitors : list (MonEntry HandlerAct Observation) :=
 map (fun f => formula_to_monitor f) formulas.
Definition select_monitors (mask : nat) := map snd (filter (fun p => Nat.testbit mask (fst p)) (combine (seq 0 6) all_monitors)).
Definition invalid_entry (e : MonEntry HandlerAct Observation) := monitor_status_eqb (entry_status e) MonInvalid.
(* Fault 1: omit counter increment. Fault 2: skip parsing. Fault 3: set retry counter to its threshold. Fault 4: repair authorization. *)
Definition variant_step (fault : nat) (pg : ProgramGraph HandlerLoc HandlerAct) (q : HandlerLoc) (e : Eval) : option (HandlerLoc * HandlerAct * (Eval -> Eval)) :=
 if (fault =? 2) && handler_loc_eqb q HReceived then Some (HEvaluated,ActProcess,effect_process)
 else match prog_bridge handler_loc_eqb pg q e with
 | None => None
 | Some (q',a,f) => Some (q',a,fun x =>
   let y := f x in
   if (fault =? 1) && handler_act_eqb a ActProcess && (y var_status =? 400) then y [var_repeat_attempts := x var_repeat_attempts]
   else if (fault =? 3) && handler_act_eqb a ActParse then y [var_repeat_attempts := y var_MAX_REPEAT_ATTEMPTS]
   else if (fault =? 4) && handler_act_eqb a ActProcess then
     if (y var_req_is_valid =? 1) && ((y var_is_admin_path =? 0) || (y var_has_token =? 1)) then y
     else (y [var_is_authorized := 0]) [var_status := 403]
   else y)
 end.
Fixpoint run (fuel fault : nat) (pg : ProgramGraph HandlerLoc HandlerAct) (q : HandlerLoc) (e : Eval) (ms : list (MonEntry HandlerAct Observation)) : list (list bool) :=
 match fuel with 0 => [] | S n =>
 match variant_step fault pg q e with None => [] | Some (q',a,f) =>
 let e' := f e in let ms' := step_all_entries ms a (obs q e a q' e') in
 map invalid_entry ms' :: run n fault pg q' e' ms' end end.
Definition experiment fuel fault v a t d mask := run fuel fault (handler_pg v a t d) HStart (http_init_eval v a t d) (select_monitors mask).
Definition outcome fuel fault v a t d mask := map (existsb (fun b => b)) (experiment fuel fault v a t d mask).
Example counter_fault_detected : existsb (fun b => b) (outcome 16 1 0 0 0 1 16) = true.
Proof. vm_compute. reflexivity. Qed.
Example sequence_fault_detected : existsb (fun b => b) (outcome 16 2 1 0 0 1 32) = true.
Proof. vm_compute. reflexivity. Qed.
Example normal_sequence : existsb (fun b => b) (outcome 32 0 0 0 0 1 32) = false.
Proof. vm_compute. reflexivity. Qed.
Example original_authorization_violation : existsb (fun b => b) (outcome 16 0 0 0 0 1 8) = true.
Proof. vm_compute. reflexivity. Qed.

(* Each experiment row lists the selected monitors' violation flags after
   one transition. Check the complete trace for both controlled variants. *)
Example retry_threshold_detected :
  experiment 32 3 0 0 0 1 4 = [[false]; [true]; [true]; [true]].
Proof. vm_compute. reflexivity. Qed.
Example authorization_repair :
  experiment 32 4 1 1 0 1 10 =
    [[false; false]; [false; false]; [false; false]; [false; false]].
Proof. vm_compute. reflexivity. Qed.

Print Assumptions counter_fault_detected.
Print Assumptions sequence_fault_detected.
Print Assumptions normal_sequence.
Print Assumptions original_authorization_violation.
Print Assumptions retry_threshold_detected.
Print Assumptions authorization_repair.
