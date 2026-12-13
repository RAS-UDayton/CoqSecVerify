(** * TransitionSystem: TS Definition and PG-to-TS Translation *)

Require Import code.theories.Prelude.
Require Import code.theories.ProgramGraph.

(** ** Atomic Propositions *)
Inductive AP (Q : Type) :=
  | AP_loc : Q -> AP Q           (* "currently at location q" *)
  | AP_cond : Cond -> AP Q.      (* "condition c holds" *)

Arguments AP_loc {Q}.
Arguments AP_cond {Q}.

(** ** Transition System Record *)
Record TransitionSystem (State Act : Type) := mkTS {


  (** Set of states *)
  TS_states : list State;
  
  (** Set of actions/events *)
  TS_acts : list Act;
  
  (** Initial state predicate *)
  TS_init : State -> Prop;
  
  (** Transition relation *)
  TS_trans : State -> Act -> State -> Prop;
  
  (** Labeling function: state -> list of satisfied APs *)
  TS_label : State -> list (AP State)
}.

Arguments mkTS {State Act}.
Arguments TS_states {State Act}.
Arguments TS_acts {State Act}.
Arguments TS_init {State Act}.
Arguments TS_trans {State Act}.
Arguments TS_label {State Act}.

(** ** TS State for PG: (location, evaluation) *)
Definition TS_State (Q : Type) := (Q * Eval)%type.

(** ** Convert PG to TS *)
Definition TS_of_PG {Q Act : Type} 
    (pg : ProgramGraph Q Act)
    (q_eq : Q -> Q -> bool)
    (init_eval : Eval)
    : TransitionSystem (TS_State Q) Act :=
  {|
    TS_states := map (fun q => (q, init_eval)) (PG_locs pg);  (* simplified *)
    
    TS_acts := PG_acts pg;
    
    TS_init := fun '(q, ev) => 
      q_eq q (PG_init pg) = true /\ 
      eval_cond (PG_init_guard pg) ev = true;
    
    TS_trans := fun '(q, ev) a '(q', ev') =>
      exists e,
        In e (PG_edges pg) /\
        edge_src e = q /\
        edge_act e = a /\
        eval_cond (edge_guard e) ev = true /\
        edge_tgt e = q' /\
        ev' = (edge_effect e) ev;
    
    TS_label := fun '(q, ev) => 
      [AP_loc (q,ev)]  (* simplified: just location *) (*change!!! added (q,ev) to stop error was orriginally just q*)
  |}.

(** ** TS Reachability *)
Inductive TS_reachable {State Act : Type} (ts : TransitionSystem State Act) : State -> Prop :=
  | ts_reach_init : forall s, TS_init ts s -> TS_reachable ts s
  | ts_reach_step : forall s a s', 
      TS_reachable ts s -> 
      TS_trans ts s a s' -> 
      TS_reachable ts s'.

(** ** TS Trace (finite execution) *)
Inductive TS_trace {State Act : Type} (ts : TransitionSystem State Act) : list State -> Prop :=
  | ts_trace_init : forall s, TS_init ts s -> TS_trace ts [s]
  | ts_trace_step : forall s a s' tr,
      TS_trace ts (s :: tr) ->
      TS_trans ts s a s' ->
      TS_trace ts (s' :: s :: tr).

(** ** Generate trace (computable, bounded) *)
Fixpoint ts_gen_trace_aux {Q Act : Type}
    (pg : ProgramGraph Q Act)
    (q_eq : Q -> Q -> bool)
    (q : Q) (ev : Eval)
    (fuel : nat) : list (Q * Eval) :=
  match fuel with
  | 0 => [(q, ev)]
  | S fuel' =>
      let enabled := enabled_edges (PG_edges pg) q ev q_eq in
      match enabled with
      | [] => [(q, ev)]
      | e :: _ =>
          let q' := edge_tgt e in
          let ev' := (edge_effect e) ev in
          (q, ev) :: ts_gen_trace_aux pg q_eq q' ev' fuel'
      end
  end.

Definition ts_gen_trace {Q Act : Type}
    (pg : ProgramGraph Q Act)
    (q_eq : Q -> Q -> bool)
    (init_ev : Eval)
    (fuel : nat) : list (Q * Eval) :=
  ts_gen_trace_aux pg q_eq (PG_init pg) init_ev fuel.
