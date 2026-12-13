(** * Mult: Multiplication Algorithm as Program Graph *)
(** Case Study 1: Integer Overflow Detection *)

Require Import code.theories.Prelude.
Require Import code.theories.ProgramGraph.
Require Import code.theories.TransitionSystem.

(** ** Multiplication Locations *)
Inductive MultLoc :=
  | MStart  (* Initial state *)
  | MLoop   (* Loop body *)
  | MStop.  (* Terminal state *)

Definition mult_loc_eqb (l1 l2 : MultLoc) : bool :=
  match l1, l2 with
  | MStart, MStart => true
  | MLoop, MLoop => true
  | MStop, MStop => true
  | _, _ => false
  end.

(** ** Multiplication Actions *)
Inductive MultAct :=
  | ActInit    (* Initialize: x := m, y := 0 *)
  | ActAdd     (* y := y + n and  x := x - 1 *)
  | ActDone.   (* Terminate *)
  
Definition mult_act_eqb (a1 a2 : MultAct) : bool :=
  match a1, a2 with
  | ActInit, ActInit => true
  | ActAdd, ActAdd => true
  | ActDone, ActDone => true
  | _, _ => false
end.

Definition mult_effect_init (m n : nat) : Eval -> Eval :=
  fun e => (e [var_x := m]) [var_y := 0] [var_n := n].

(** ** Combined effect for one loop iteration *)
(** In practice, we combine Add and Decr into one step *)
Definition mult_effect_step : Eval -> Eval :=
  fun e => 
    let y' := (e var_y) + (e var_n) in
    let x' := (e var_x) - 1 in
    (e [var_y := y']) [var_x := x'].

Definition mult_effect_done : Eval -> Eval :=
  fun e => e.  (* No change *)

(** ** Guards *)
Definition guard_x_gt_0 : Cond := fun e => Nat.ltb 0 (e var_x).
Definition guard_x_eq_0 : Cond := fun e => Nat.eqb (e var_x) 0.

(** Connects effects with the names of actions for the main program (Used so monitor can call effects to see if invalidates invariant) **)
Definition mult_get_effect (m n : nat) (act : MultAct) : Eval -> Eval :=
  match act with
  | ActInit => mult_effect_init m n
  | ActAdd  => mult_effect_step
  | ActDone => mult_effect_done
  end.
(** ** Simplified Multiplication PG (single loop action) *)
Definition mult_pg_simple (m n : nat) : ProgramGraph MultLoc MultAct :=
  {|
    PG_locs := [MStart; MLoop; MStop];
    PG_acts := [ActInit; ActAdd; ActDone];
    PG_init := MStart;
    PG_edges := [
      (* Start -> Loop: initialize *)
      (MStart, cond_true, ActInit, mult_effect_init m n, MLoop);
      
      (* Loop -> Loop: x > 0, do one iteration *)
      (MLoop, guard_x_gt_0, ActAdd, mult_effect_step, MLoop);
      
      (* Loop -> Stop: x = 0 *)
      (MLoop, guard_x_eq_0, ActDone, mult_effect_done, MStop)
    ];
    PG_init_guard := cond_true
  |}.


(* Initial evaluation *)
Definition mult_init_eval (m n : nat) : Eval :=
  fun v =>
    if Nat.eqb v var_m then m
    else if Nat.eqb v var_n then n
    else 0.

(*Russian peasant actions *)
Inductive MultPAct :=
  | PActInit    (* Initialize: x := m, y := n, res := 0 *)
  | PActAdd     (* x is odd *)
  | PActDouble    (* x is even*)
  | PActDone.   (* Terminate *)
  
Definition mult_p_act_eqb (a1 a2 : MultPAct) : bool :=
  match a1, a2 with
  | PActInit, PActInit => true
  | PActAdd, PActAdd => true
  | PActDouble, PActDouble => true
  | PActDone, PActDone => true
  | _, _ => false
  end.


Definition rpm_effect_init (m n : nat) : Eval -> Eval :=
  fun e => (e [var_x := m]) [var_y := n] [var_res := 0].

Definition rpm_effect_odd : Eval -> Eval :=
  fun e => 
    let res' := (e var_res) + (e var_y) in
    let x' := (e var_x) / 2 in
    let y' := (e var_y) * 2 in
    ((e [var_res := res']) [var_x := x']) [var_y := y'].


Definition rpm_effect_even : Eval -> Eval :=
  fun e => 
    let x' := (e var_x) / 2 in
    let y' := (e var_y) * 2 in
    (e [var_x := x']) [var_y := y'].

Definition rpm_effect_done : Eval -> Eval :=
  fun e => e.

Definition rpm_get_effect (m n : nat) (act : MultPAct) : Eval -> Eval :=
  match act with
  | PActInit => rpm_effect_init m n
  | PActAdd  => rpm_effect_odd
  | PActDouble => rpm_effect_even
  | PActDone => rpm_effect_done
  end.
Definition guard_x_is_odd : Cond := fun e => Nat.odd (e var_x).
Definition guard_loop_odd : Cond := fun e => (guard_x_gt_0 e ) && (guard_x_is_odd e).
Definition guard_loop_even : Cond := fun e => (guard_x_gt_0 e ) && (negb (guard_x_is_odd e)).
  
Definition rpm_pg_simple (m n : nat) : ProgramGraph MultLoc MultPAct :=
  {|
    PG_locs := [MStart; MLoop; MStop];
    PG_acts := [PActInit; PActAdd; PActDouble; PActDone];
    PG_init := MStart;
    PG_edges := [
      (* Start -> Loop: initialize *)
      (MStart, cond_true, PActInit, rpm_effect_init m n, MLoop);

      (MLoop, guard_loop_odd, PActAdd, rpm_effect_odd, MLoop);

      (MLoop, guard_loop_even, PActDouble, rpm_effect_even, MLoop);

      (MLoop, guard_x_eq_0, PActDone, rpm_effect_done, MStop)
    ];
    PG_init_guard := cond_true
  |}.




(** Unused Code leftover**
Definition mult_inv (m n : nat) (s : MultLoc * Eval) : bool :=
  let (loc, e) := s in
  match loc with
  | MStart => true
  | MLoop => Nat.eqb (e var_y) ((m - e var_x) * (e var_n))
  | MStop => andb (Nat.eqb (e var_y) (m * n)) (Nat.eqb (e var_x) 0)
  end.
  (* Negated invariant for monitor *)
Definition mult_neg_inv (m n : nat) (s : MultLoc * Eval) : bool :=
  negb (mult_inv m n s). 





 (** CODE USED TO DEBUG AND EXPERIMENT**)
(** ** Generate multiplication trace *)
Definition mult_trace (m n fuel : nat) : list (MultLoc * Eval) :=
  ts_gen_trace (mult_pg_simple m n) mult_loc_eqb (mult_init_eval m n) fuel.

(** ** Example computations *)
Example mult_trace_3_4 : list (MultLoc * Eval) := mult_trace 3 4 10.

(** Extract result from trace *)
Definition get_result (trace : list (MultLoc * Eval)) : nat :=
  match last trace (MStart, empty_eval) with
  | (_, e) => e var_y
  end.

Definition show_step (s : MultLoc * Eval) : MultLoc * nat * nat :=
  let (loc, e) := s in
  (loc, e var_x, e var_y).

Compute map show_step (mult_trace 3 4 10) .
*)