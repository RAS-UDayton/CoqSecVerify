Require Import code.theories.Prelude.
Require Import code.theories.ProgramGraph.
Require Import code.theories.TransitionSystem.
Require Import code.theories.Examples.Mult.
Require Import code.theories.Monitor.
Require Import code.theories.ParallelComp.
(* Overflow monitor locations *)
Inductive OverflowMonQ :=
  | OFValidQ
  | OFInvalidQ.

Definition overflow_mon_loc_eqb (l1 l2 : OverflowMonQ) : bool :=
  match l1, l2 with
  | OFValidQ,   OFValidQ   => true
  | OFInvalidQ, OFInvalidQ => true
  | _,          _          => false
  end.

(** Checks if Invariant Holds After Mult Program Action**) 
Definition mult_inv_overflow (m n : nat) (act : MultPAct) (e : Eval) : bool :=
  (* Gets the effect from the action in main program*)
  let effect_f := rpm_get_effect m n act in
  (* Simulates the outcome of that action*)
  let future_e := effect_f e in
  (* Checks if invariant holds for that action*)
  Nat.leb (future_e var_res) MAX_UINT16 &&  Nat.leb (future_e var_y) MAX_UINT16.
  
(** Checks if Invariant Does Not Hold After A RPM Program Action**)
Definition mult_neg_inv_overflow (m n : nat) (act : MultPAct) (e : Eval) : bool :=
 negb (mult_inv_overflow m n act e).
 
(** Overflow Monitor for RPM Program **)
Definition mult_overflow_monitor_pg (init_m init_n : nat) : ProgramGraph OverflowMonQ MultPAct :=
  {|
    PG_locs := [OFValidQ; OFInvalidQ];
    PG_acts := [PActAdd;PActDouble];
    PG_init := OFValidQ;
    (** Only shares Actions with the main program that can cause the program to go into an invalid state **)
    PG_edges := [
      
      (OFValidQ, (fun e => mult_inv_overflow init_m init_n PActAdd e) , PActAdd, monitor_effect, OFValidQ);
      (OFValidQ, (fun e => mult_neg_inv_overflow init_m init_n PActAdd e ) , PActAdd, monitor_effect, OFInvalidQ);
      (OFValidQ, (fun e => mult_inv_overflow init_m init_n PActDouble e) , PActDouble, monitor_effect, OFValidQ);
      (OFValidQ, (fun e => mult_neg_inv_overflow init_m init_n PActDouble e ) , PActDouble, monitor_effect, OFInvalidQ)
    ];
    PG_init_guard := cond_true
  |}.