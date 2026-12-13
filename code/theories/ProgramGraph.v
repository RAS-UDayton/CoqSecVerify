(** * ProgramGraph: Extended Program Graph Definition *)
(** Following Baier & Katoen's formalism with trace extension *)

Require Import code.theories.Prelude.

(** ** Control Locations (Generic) *)
(** We parameterize by location type Q *)

(** ** Program Graph Record *)
Record ProgramGraph (Q Act : Type) := mkPG {
  (** Set of control locations *)
  PG_locs : list Q;
  
  (** Set of actions *)
  PG_acts : list Act;
  
  (** Initial location *)
  PG_init : Q;
  
  (** Transition edges: (source, guard, action, effect, target) *)
  (** Guard: Eval -> bool *)
  (** Effect: Eval -> Eval *)
  PG_edges : list (Q * Cond * Act * (Eval -> Eval) * Q);
  
  (** Initial guard condition *)
  PG_init_guard : Cond;
}.

Arguments mkPG {Q Act}.
Arguments PG_locs {Q Act}.
Arguments PG_acts {Q Act}.
Arguments PG_init {Q Act}.
Arguments PG_edges {Q Act}.
Arguments PG_init_guard {Q Act}.

(** ** Edge projection functions *)
Definition edge_src {Q Act : Type} (e : Q * Cond * Act * (Eval -> Eval) * Q) : Q :=
  fst (fst (fst (fst e))).

Definition edge_guard {Q Act : Type} (e : Q * Cond * Act * (Eval -> Eval) * Q) : Cond :=
  snd (fst (fst (fst e))).

Definition edge_act {Q Act : Type} (e : Q * Cond * Act * (Eval -> Eval) * Q) : Act :=
  snd (fst (fst e)).

Definition edge_effect {Q Act : Type} (e : Q * Cond * Act * (Eval -> Eval) * Q) : Eval -> Eval :=
  snd (fst e).

Definition edge_tgt {Q Act : Type} (e : Q * Cond * Act * (Eval -> Eval) * Q) : Q :=
  snd e.

(** ** Finding enabled transitions *)
Definition edge_enabled {Q Act : Type} 
    (e : Q * Cond * Act * (Eval -> Eval) * Q) 
    (q : Q) (ev : Eval) (q_eq : Q -> Q -> bool) : bool :=
  andb (q_eq (edge_src e) q) (eval_cond (edge_guard e) ev).

(** Find all edges enabled from state (q, ev) *)
Fixpoint enabled_edges {Q Act : Type} 
    (edges : list (Q * Cond * Act * (Eval -> Eval) * Q))
    (q : Q) (ev : Eval) (q_eq : Q -> Q -> bool) 
    : list (Q * Cond * Act * (Eval -> Eval) * Q) :=
  match edges with
  | [] => []
  | e :: es => 
      if edge_enabled e q ev q_eq 
      then e :: enabled_edges es q ev q_eq
      else enabled_edges es q ev q_eq
  end.

(** ** Configuration: (location, evaluation) pair *)
Definition Config (Q : Type) := (Q * Eval)%type.

(** ** Single step in PG *)
Definition pg_step {Q Act : Type} 
    (pg : ProgramGraph Q Act) 
    (q_eq : Q -> Q -> bool)
    (c : Config Q) (c' : Config Q) : Prop :=
  let (q, ev) := c in
  let (q', ev') := c' in
  exists e, 
    In e (PG_edges pg) /\
    edge_src e = q /\
    eval_cond (edge_guard e) ev = true /\
    edge_tgt e = q' /\
    ev' = (edge_effect e) ev.

(** ** Initial configuration *)
Definition pg_init_config {Q Act : Type} 
    (pg : ProgramGraph Q Act) (ev0 : Eval) : Config Q :=
  (PG_init pg, ev0).

(** ** Trace generation (bounded) *)
Fixpoint pg_trace_bounded {Q Act : Type}
    (pg : ProgramGraph Q Act)
    (q_eq : Q -> Q -> bool)
    (c : Config Q)
    (fuel : nat) : list (Config Q) :=
  match fuel with
  | 0 => [c]
  | S fuel' =>
      let (q, ev) := c in
      let enabled := enabled_edges (PG_edges pg) q ev q_eq in
      match enabled with
      | [] => [c]  (* No enabled transitions, terminate *)
      | e :: _ =>  (* Take first enabled (deterministic for now) *)
          let q' := edge_tgt e in
          let ev' := (edge_effect e) ev in
          c :: pg_trace_bounded pg q_eq (q', ev') fuel'
      end
  end.
