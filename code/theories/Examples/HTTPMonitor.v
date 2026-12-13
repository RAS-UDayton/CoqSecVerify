Require Import code.theories.Prelude.
Require Import code.theories.ProgramGraph.
Require Import code.theories.TransitionSystem.
Require Import code.theories.Examples.HTTP.
Require Import code.theories.Monitor.
Require Import code.theories.ParallelComp.

(* Control locations *)
Inductive RobustnessMonQ :=
| HTTPValidQ
| HTTPInvalidQ.

(* The safety monitor condition *)
Definition robust_inv_no_error (act : HandlerAct) (e : Eval) : bool :=
  let effect_f := handler_get_effect act in
  let future_e := effect_f e in
  Nat.ltb (future_e var_status) 500.

(* The negated safety condition  *)
Definition robust_neg_inv_no_error  (act : HandlerAct) (e : Eval) : bool :=
  negb (robust_inv_no_error act e).

Definition robust_mon_loc_eqb (l1 l2 : RobustnessMonQ) : bool :=
  match l1, l2 with
  | HTTPValidQ, HTTPValidQ => true
  | HTTPInvalidQ, HTTPInvalidQ => true
  | _, _ => false
end.

Definition robustness_monitor_pg (v a t db : nat) : ProgramGraph RobustnessMonQ HandlerAct :=
{|
  PG_locs := [HTTPValidQ; HTTPInvalidQ];
  PG_acts := [ActProcess];
  PG_init := HTTPValidQ;
  PG_edges := [
 
    (HTTPValidQ, (fun e => robust_inv_no_error ActProcess e), ActProcess, monitor_effect, HTTPValidQ);
    (HTTPValidQ, (fun e => robust_neg_inv_no_error ActProcess e), ActProcess, monitor_effect, HTTPInvalidQ)

  ];
  PG_init_guard := cond_true
|}.


(* security monitor *)
Inductive SecurityMonQ := | SecValidQ | SecInvalidQ.

Definition sec_inv_auth_lock   (act : HandlerAct) (e : Eval) : bool :=
  let effect_f := handler_get_effect  act in
  let future_e := effect_f e in
  (* Invariant Fails if it is an admin path, lacks a token, but grants access *)
  negb (Nat.eqb (future_e var_is_admin_path) 1 && negb (Nat.eqb (future_e var_has_token) 1 ) && Nat.eqb (future_e var_status) 200).

Definition sec_neg_inv_auth_lock (act : HandlerAct) (e : Eval) : bool :=
  negb (sec_inv_auth_lock act e).
  
Definition security_mon_loc_eqb (l1 l2 : SecurityMonQ) : bool :=
  match l1, l2 with
  | SecValidQ, SecValidQ => true
  | SecInvalidQ, SecInvalidQ => true
  | _, _ => false
  end.
Definition security_monitor_pg ( v a t db : nat) : ProgramGraph SecurityMonQ HandlerAct := {|
  PG_locs := [SecValidQ; SecInvalidQ];
  PG_acts := [ActProcess];
  PG_init := SecValidQ;
  PG_edges := [
    (SecValidQ, (fun e => sec_inv_auth_lock ActProcess e), ActProcess, monitor_effect, SecValidQ);
    (SecValidQ, (fun e => sec_neg_inv_auth_lock ActProcess e), ActProcess, monitor_effect, SecInvalidQ)
  ];
  PG_init_guard := cond_true
|}.

Inductive RetryMonQ := | RetryValidQ | RetryInvalidQ.

Definition retry_inv_under_max (act : HandlerAct) (e : Eval) : bool :=
  let effect_f := handler_get_effect act in
  let future_e := effect_f e in
  
  Nat.ltb (future_e var_repeat_attempts) (future_e var_MAX_REPEAT_ATTEMPTS).

Definition retry_neg_inv_under_max (act : HandlerAct) (e : Eval) : bool :=
  negb (retry_inv_under_max act e).
  
Definition retry_mon_loc_eqb (l1 l2 : RetryMonQ) : bool :=
  match l1, l2 with

  | RetryValidQ, RetryValidQ => true
  | RetryInvalidQ, RetryInvalidQ => true
  | _, _ => false
  end.
Definition retry_monitor_pg( v a t db : nat)  : ProgramGraph RetryMonQ HandlerAct := {|
  PG_locs := [RetryValidQ; RetryInvalidQ];
  PG_acts := [ActParse];
  PG_init := RetryValidQ;
  PG_edges := [
 
    (RetryValidQ, (fun e => retry_inv_under_max ActParse e), ActParse, monitor_effect, RetryValidQ);
    (RetryValidQ, (fun e => retry_neg_inv_under_max ActParse e), ActParse, monitor_effect, RetryInvalidQ)
  ];
  PG_init_guard := cond_true
|}. 