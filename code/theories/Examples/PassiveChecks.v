Require Import code.theories.Prelude.
Require Import code.theories.ProgramGraph.
Require Import code.theories.TransitionSystem.
Require Import code.theories.SafetyFormula.
Require Import code.theories.ParallelComp.
Require Import code.theories.PassiveComp.
Require Import code.theories.Examples.Mult.
Require Import code.theories.Examples.PassiveArithmetic.

(* Reproduce the five initial-state-inclusive traces in Section 8.2. *)
Definition mult_trace m n fuel :=
  ts_gen_trace (mult_pg_simple m n) mult_loc_eqb (mult_init_eval m n) fuel.
Definition mult_trace_check m n : bool :=
  let tr := mult_trace m n (m+2) in
  let '(l,e) := last tr (MStart,empty_eval) in
  (length tr =? m+3) && mult_loc_eqb l MStop &&
  (e var_x =? 0) && (e var_y =? m*n).
Example mult_check_10 : mult_trace_check 10 3 = true.
Proof. vm_compute. reflexivity. Qed.
Example mult_check_50 : mult_trace_check 50 3 = true.
Proof. vm_compute. reflexivity. Qed.
Example mult_check_100 : mult_trace_check 100 3 = true.
Proof. vm_compute. reflexivity. Qed.
Example mult_check_250 : mult_trace_check 250 3 = true.
Proof. vm_compute. reflexivity. Qed.
Example mult_check_500 : mult_trace_check 500 3 = true.
Proof. vm_compute. reflexivity. Qed.

(* The same actual edge drives both program and generated residual monitor. *)
Definition rpm_next m n (c : TS_State MultLoc * Residual rpm_obs) :
  option (TS_State MultLoc * Residual rpm_obs) :=
  match enabled_edges (PG_edges (rpm_pg_simple m n))
          (fst (fst c)) (snd (fst c)) mult_loc_eqb with
  | [] => None
  | ed :: _ =>
    let s' := (edge_tgt ed, edge_effect ed (snd (fst c))) in
    Some (s', rpm_update (snd c) (fst c) (edge_act ed) s')
  end.
Fixpoint rpm_run m n fuel (c : TS_State MultLoc * Residual rpm_obs) :=
  match fuel with
  | 0 => c
  | S k =>
    match rpm_next m n c with
    | None => c
    | Some c' => rpm_run m n k c'
    end
  end.
Definition rpm_start m n : TS_State MultLoc * Residual rpm_obs :=
  ((MStart,mult_init_eval m n), Pending rpm_formula).
Definition rpm_snapshot m n k :=
  let c := rpm_run m n k (rpm_start m n) in
  let '(l,e) := fst c in
  (l,e var_x,e var_y,e var_res,accepting (snd c)).

(* One entry per actual transition, excluding the initial state. *)
Fixpoint rpm_post_trace m n fuel (c : TS_State MultLoc * Residual rpm_obs) :
  list (TS_State MultLoc * Residual rpm_obs) :=
  match fuel with
  | 0 => []
  | S k =>
    match rpm_next m n c with
    | None => []
    | Some c' => c' :: rpm_post_trace m n k c'
    end
  end.
Fixpoint rpm_first_bad (i : nat)
    (tr : list (TS_State MultLoc * Residual rpm_obs)) : nat :=
  match tr with
  | [] => 0
  | c :: rest =>
      if accepting (snd c) then rpm_first_bad (S i) rest else i
  end.

(* Boolean checks avoid conversion of large unary naturals as proof goals. *)
Definition rpm_snapshot_check m n k
    (l : MultLoc) (x y r : nat) (ok : bool) : bool :=
  let '(l',x',y',r',ok') := rpm_snapshot m n k in
  mult_loc_eqb l' l && (x' =? x) && (y' =? y) &&
  (r' =? r) && Bool.eqb ok' ok.
Definition rpm_trace_check m n steps bad : bool :=
  let tr := rpm_post_trace m n 32 (rpm_start m n) in
  (length tr =? steps) && (rpm_first_bad 1 tr =? bad).

Example rpm_double_step : rpm_snapshot 2 3 2 = (MLoop,1,6,0,true).
Proof. vm_compute. reflexivity. Qed.
Example rpm_add_step : rpm_snapshot 2 3 3 = (MLoop,0,12,6,true).
Proof. vm_compute. reflexivity. Qed.
Example rpm_small_terminal : rpm_snapshot 2 3 4 = (MStop,0,12,6,true).
Proof. vm_compute. reflexivity. Qed.
Example rpm_small_trace : rpm_trace_check 2 3 4 0 = true.
Proof. vm_compute. reflexivity. Qed.
Example rpm_medium_trace : rpm_trace_check 100 50 9 0 = true.
Proof. vm_compute. reflexivity. Qed.
Example rpm_medium_terminal :
  rpm_snapshot_check 100 50 9 MStop 0 6400 5000 true = true.
Proof. vm_compute. reflexivity. Qed.
Example rpm_before_violation :
  rpm_snapshot_check 2000 50 11 MLoop 1 51200 48800 true = true.
Proof. vm_compute. reflexivity. Qed.
Example rpm_at_violation :
  rpm_snapshot_check 2000 50 12 MLoop 0 102400 100000 false = true.
Proof. vm_compute. reflexivity. Qed.
Example rpm_overflow_trace : rpm_trace_check 2000 50 13 12 = true.
Proof. vm_compute. reflexivity. Qed.
Definition rpm_overflow_terminal_check : bool :=
  rpm_snapshot_check 2000 50 32 MStop 0 102400 100000 false.
Example rpm_overflow_terminal : rpm_overflow_terminal_check = true.
Proof. vm_compute. reflexivity. Qed.

(* The strict range specification checks every arithmetic update, even
   the unused final doubling. A representable product is not sufficient. *)
Example rpm_representable_product_trace :
  rpm_trace_check 1 40000 3 2 = true.
Proof. vm_compute. reflexivity. Qed.
Example rpm_representable_product_terminal :
  rpm_snapshot_check 1 40000 3 MStop 0 80000 40000 false = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions mult_check_10.
Print Assumptions mult_check_50.
Print Assumptions mult_check_100.
Print Assumptions mult_check_250.
Print Assumptions mult_check_500.
Print Assumptions rpm_double_step.
Print Assumptions rpm_add_step.
Print Assumptions rpm_small_terminal.
Print Assumptions rpm_small_trace.
Print Assumptions rpm_medium_trace.
Print Assumptions rpm_medium_terminal.
Print Assumptions rpm_before_violation.
Print Assumptions rpm_at_violation.
Print Assumptions rpm_overflow_trace.
Print Assumptions rpm_overflow_terminal.
Print Assumptions rpm_representable_product_trace.
Print Assumptions rpm_representable_product_terminal.
