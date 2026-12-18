(** Case Study 2: HTTP Multi Monitor Invariant Detection *)
Require Import code.theories.Prelude.
Require Import code.theories.ProgramGraph.
Require Import code.theories.TransitionSystem.

Inductive HandlerLoc := 
  | HStart       
  | HReceived
  | HParsed     
  | HEvaluated    
  | HTerminated.   
Inductive HandlerAct := 
  | ActInit
  | ActParse
  | ActProcess
  | ActComplete.

Definition effect_parse : Eval -> Eval := fun e => 
  let incoming_v := e var_input_v in 
  let incoming_a := e var_input_a in 
  let incoming_t := e var_input_t in 
  (((e [var_req_is_valid := incoming_v]) 
       [var_is_admin_path := incoming_a]) 
       [var_has_token := incoming_t]).
Definition effect_process : Eval -> Eval := fun e => 
 (*  Rate limit path *)
  if e var_MAX_REPEAT_ATTEMPTS <=? ((e var_repeat_attempts) + 1) then
    (e [var_status := 429]) [var_is_authorized := 0]
  (* Valid path *)
  else if get_bool (e var_req_is_valid) && get_bool (e var_db_up) then
    (e [var_status := 200]) [var_repeat_attempts := 0] [var_is_authorized := 1]
  (* Invalid path *)
  else if negb (get_bool (e var_req_is_valid)) && get_bool (e var_db_up) then
    let current_retries := e var_repeat_attempts in
    (e [var_status := 400]) [var_repeat_attempts := current_retries + 1] [var_is_authorized := 1]
  (* Catch all 500 error *)
  else
    (e [var_status := 500]) [var_is_authorized := 0].
Definition effect_init : Eval -> Eval := fun e => 
  (e [var_status := 0]) 
    [var_MAX_REPEAT_ATTEMPTS := 5] 
    [var_repeat_attempts := 0]
    [var_is_authorized := 0].

Definition effect_complete : Eval -> Eval := fun e => e.


Definition http_init_eval (v a t db : nat): Eval :=
  fun p => if Nat.eqb p var_status then 0 
    else if Nat.eqb p var_input_v then v
    else if Nat.eqb p var_input_a then a
    else if Nat.eqb p var_input_t then t
    else if Nat.eqb p var_db_up then db
    else 0.

Definition handler_get_effect (act : HandlerAct)  : Eval -> Eval :=
  match act with
  | ActInit       => effect_init 
  | ActParse    => effect_parse
  | ActProcess => effect_process
  | ActComplete   => effect_complete
  end.

Definition handler_loc_eqb (a1 a2 : HandlerLoc) : bool := 
  match a1, a2 with 
  | HStart, HStart => true 
  | HReceived, HReceived => true 
  | HParsed, HParsed => true 
  | HEvaluated, HEvaluated => true 
  | HTerminated, HTerminated => true 
  | _, _ => false 
  end.
Definition handler_act_eqb (a1 a2 : HandlerAct) : bool :=
  match a1, a2 with
  | ActInit, ActInit => true
  | ActParse, ActParse => true
  | ActProcess, ActProcess => true
  | ActComplete, ActComplete => true
  | _, _ => false
  end.

Definition guard_is_retry_400 : Cond := fun e =>
  (Nat.eqb (e var_status) 400) && (Nat.ltb (e var_repeat_attempts) (e var_MAX_REPEAT_ATTEMPTS)).
Definition guard_is_terminal : Cond := fun e =>
  negb (guard_is_retry_400 e) &&   negb (Nat.eqb (e var_status) 0).
(* The graph structure is input-independent; http_init_eval stores the inputs. *)
Definition handler_pg (v a t db : nat) : ProgramGraph HandlerLoc HandlerAct := {|
  PG_locs := [HStart; HReceived; HParsed; HEvaluated; HTerminated];
  PG_acts := [ActInit; ActParse; ActProcess; ActComplete];
  PG_init := HStart;
  PG_edges := [

    (HStart, cond_true, ActInit, effect_init, HReceived);
    
    (* Parse Inputs *)
    (HReceived, cond_true, ActParse , effect_parse, HParsed);
    (* Evaluate *)
    (HParsed, cond_true, ActProcess , effect_process, HEvaluated);
    (* Retry *)
    (HEvaluated, guard_is_retry_400, ActParse, effect_parse, HReceived);
    
    (* Terminate *)
    (HEvaluated, guard_is_terminal, ActComplete, effect_complete, HTerminated)
  ];
  PG_init_guard := cond_true 
|}.

