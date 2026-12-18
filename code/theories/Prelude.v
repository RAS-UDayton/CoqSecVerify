(** * Prelude: Basic Definitions and Tactics *)
(** MEMOCODE 2024: From Program Graphs to Proofs *)

Require Export List Bool Arith Lia.
Require Export Coq.Program.Wf.
Export ListNotations.

(** ** Basic Type Aliases *)
Definition Var := nat.
Definition Val := nat.

(** ** Evaluation: mapping variables to values *) 
Definition Eval := Var -> Val.

(** Empty evaluation (all zeros) *)
Definition empty_eval : Eval := fun _ => 0.

(** Update evaluation at a specific variable *)
Definition update_eval (e : Eval) (x : Var) (v : Val) : Eval :=
  fun y => if Nat.eqb x y then v else e y.

Notation "e [ x := v ]" := (update_eval e x v) (at level 10).


Definition get_bool (v : Val) : bool :=
  match v with
  | 1 => true
  | _ => false (* Safely translates 0, 2, 99, etc. to false *)
  end.
 
(** ** Variable indices for multiplication example *)
Definition var_x : Var := 0.
Definition var_y : Var := 1.
Definition var_m : Var := 2.
Definition var_n : Var := 3.
Definition var_res : Var := 4.
(** ** Variable indices for HTTP example *)
Definition var_status     : Var := 10. 
Definition var_is_admin_path      : Var := 11.  (* 1 if true, 0 if false *)
Definition var_has_token          : Var := 12.  (* 1 if true, 0 if false *)
Definition var_input_v : Var := 13. 
Definition var_input_a  : Var := 14. 
Definition var_input_t  : Var := 15. 
Definition var_MAX_REPEAT_ATTEMPTS   : Var := 16. 
Definition var_req_is_valid  : Var := 17. 
Definition var_is_authorized  : Var := 18. 
Definition var_repeat_attempts  : Var := 19. 
Definition var_db_up  : Var := 21. 

(** ** Guard/Condition evaluation **)
Definition Cond := (Eval -> bool).

(** Basic conditions *)
Definition cond_true : Cond := fun _ => true.
Definition cond_false : Cond := fun _ => false.

Definition cond_gt_zero (v : Var) : Cond := fun e => Nat.ltb 0 (e v).
Definition cond_eq_zero (v : Var) : Cond := fun e => Nat.eqb (e v) 0.
Definition cond_leq (v : Var) (n : nat) : Cond := fun e => Nat.leb (e v) n.

(** Condition evaluation *)
Definition eval_cond (c : Cond) (e : Eval) : bool := c e.

(** ** Decidable equality for common types *)
Definition state_eqb {S : Type} (eq : S -> S -> bool) (s1 s2 : S) : bool := eq s1 s2.

(** ** List utilities *)
Fixpoint list_mem {A : Type} (eq : A -> A -> bool) (x : A) (l : list A) : bool :=
  match l with
  | [] => false
  | h :: t => if eq h x then true else list_mem eq x t (*was list_mem eq h t but it is looking for x not h so swapped h for x*)
  end.

(** ** Useful tactics *)
Ltac destruct_match :=
  match goal with
  | [ |- context[match ?x with _ => _ end] ] => destruct x eqn:?
  | [ |- context[if ?x then _ else _ ] ] => destruct x eqn:?
  | [ H: context[match ?x with _ => _ end] |- _ ] => destruct x eqn:?
  | [ H: context[if ?x then _ else _ ] |- _ ] => destruct x eqn:?
  end.

Ltac simplify := simpl in *; try reflexivity; try lia; auto.

(** ** Safety property type *)
Definition SafetyProp (S : Type) := S -> Prop.

(** ** Trace type *)
Definition Trace (S : Type) := list S.

(** ** Reachability (generic) *)
Inductive Reachable {S : Type} (init : S -> Prop) (trans : S -> S -> Prop) : S -> Prop :=
  | reach_init : forall s, init s -> Reachable init trans s
  | reach_step : forall s s', 
      Reachable init trans s -> trans s s' -> Reachable init trans s'.

Definition monitor_effect : Eval -> Eval :=
  fun e => e.

(** ** MAX value for overflow checking *)
Definition MAX_UINT16 : nat := 65535. (* 2^16 - 1 *)
Definition MAX_SMALL : nat := 1000.        (* For testing *)
Compute list_mem Nat.eqb 3 [1; 2; 3; 4].  (* should give true *)
Compute list_mem Nat.eqb 5 [1; 2; 3; 4].  (* should give false *)

