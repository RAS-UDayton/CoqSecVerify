(*** This file contains code for the parallel composition of Program graphs, and their monitor program graphs***)
Require Import code.theories.Prelude.
Require Import code.theories.ProgramGraph.
Require Import code.theories.TransitionSystem.
Require Import code.theories.Monitor.

(*_________Parallel composition used for proofs_________*)
Definition TS_parallel_sync {L1 L2 Act Env : Type}
  (ts1 : TransitionSystem (L1 * Env) Act) 
  (ts2 : TransitionSystem (L2 * Env) Act)
  (shared : list Act) 
  (act_eqb : Act -> Act -> bool) 
  : TransitionSystem ((L1 * L2) * Env) Act :=
{| 

  TS_states := 

    let l1_list := map fst (TS_states ts1) in
    let l2_list := map fst (TS_states ts2) in
    
    let env_list := map snd (TS_states ts1) in

    let loc_pairs := list_prod l1_list l2_list in
    map (fun '(l12, env) => (l12, env)) (list_prod loc_pairs env_list);

  TS_acts := TS_acts ts1;
  

  TS_init := fun '((l1, l2), env) =>
    TS_init ts1 (l1, env) /\ TS_init ts2 (l2, env);

TS_trans := fun '((l1, l2), env) act '((l1', l2'), env') =>
    match list_mem act_eqb act shared with
    | true =>
        (* Shared action: Both step, modifying the single shared environment *)
        TS_trans ts1 (l1, env) act (l1', env') /\
        TS_trans ts2 (l2, env) act (l2', env')
    | false => 
        (* Non-shared action: Only the driver (ts1) steps and changes the environment *)
        TS_trans ts1 (l1, env) act (l1', env') /\
        l2' = l2
    end;


  TS_label := fun '((l1, l2), env) => [AP_loc ((l1, l2), env)]
|}.
(*_________Parallel composition used for trace generation_________ *)
Fixpoint generate_synchronized_trace 
  {Q1 Q2 Act Eval : Type}
  (step_prog : Q1 -> Eval -> option (Q1 * Act * (Eval -> Eval)))
  (step_mon : Q2 -> Act -> Eval -> Q2) 
  (fuel : nat)
  (curr_q1 : Q1)
  (curr_q2 : Q2)
  (curr_env : Eval) : list (Q1 * Q2 * Act * Eval) := (* <-- Added Eval here *)
  match fuel with
  | 0 => []
  | S n =>
      match step_prog curr_q1 curr_env with
      | None => []
      | Some (next_q1, act, eff) =>
          let next_q2 := step_mon curr_q2 act curr_env in 
          let next_env := eff curr_env in
          (next_q1, next_q2, act, next_env) :: 
            generate_synchronized_trace step_prog step_mon n next_q1 next_q2 next_env
      end
  end.

(* Helper to find the first valid edge in your PG_edges list *)
Definition find_first_match {Q Act Eval : Type} 
  (eq_q : Q -> Q -> bool)
  (edges : list (Q * (Eval -> bool) * Act * (Eval -> Eval) * Q))
  (curr_loc : Q) 
  (env : Eval) : option (Q * Act * (Eval -> Eval)) :=
  let valid_edge := List.find (fun '(src, guard, act, eff, target) => 
                                 if (eq_q src curr_loc) then guard env else false) edges in
  match valid_edge with
  | Some (src, guard, act, eff, target) => Some (target, act, eff)
  | None => None
  end.

(*  Connects graph to the step_prog requirement *)
Definition prog_bridge {Q Act: Type} 
  (eq_q : Q -> Q -> bool)
  (pg : ProgramGraph Q Act) 
  (q : Q) (env : Eval) : option (Q * Act * (Eval -> Eval)) :=
  find_first_match eq_q (PG_edges pg) q env.

(* Connects monitor graph to the step_mon requirement *)
Definition mon_bridge {Q_mon Act : Type} 
  (eq_mon : Q_mon -> Q_mon -> bool)
  (pg_mon : ProgramGraph Q_mon Act) 
  (act_match : Act -> Act -> bool)
  (q : Q_mon) (act : Act) (env : Eval) : Q_mon := 
  match List.find (fun '(src, guard, a, _, target) => 
                     if eq_mon src q then act_match a act && guard env else false) 
                  (PG_edges pg_mon) with
  | Some (_, _, _, _, target) => target
  | None => q
  end.

(* Simplifies Monitor input for multiple monitors to use *)
Definition MonEntry (Act Env : Type) : Type :=
  @sigT Type (fun Q =>
    (Q *                       (* current state  *)
     (Q -> Act -> Env -> Q) *  (* step function  *)
     (Q -> MonitorStatus)       (* display        *)
    )%type).

(* Simplifies creating monitor for parrallel trace *)
Definition mk_entry {Q Act Env : Type}
    (q    : Q)
    (step : Q -> Act -> Env -> Q)
    (disp : Q -> MonitorStatus)
    : MonEntry Act Env :=
  @existT Type (fun Q => (Q * (Q -> Act -> Env -> Q) * (Q -> MonitorStatus))%type)
    Q (q, step, disp).

(*performs monitor step*)
Definition step_entry {Act Env : Type}
    (e : MonEntry Act Env) (act : Act) (env : Env) : MonEntry Act Env :=
  match e with
  | existT _ Q (q, step_f, disp) =>
      @existT Type (fun Q => (Q * (Q -> Act -> Env -> Q) * (Q -> MonitorStatus))%type)
        Q (step_f q act env, step_f, disp)
  end.

(* Steps for all monitors in sync with main prgram *)
Definition step_all_entries {Act Env : Type}
    (entries : list (MonEntry Act Env)) (act : Act) (env : Env)
    : list (MonEntry Act Env) :=
  map (fun e => step_entry e act env) entries.

Definition entry_status {Act Env : Type} (e : MonEntry Act Env) : MonitorStatus :=
  match e with
  | existT _ _ (q, _, disp) => disp q
  end.