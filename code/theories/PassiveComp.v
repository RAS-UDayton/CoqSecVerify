Require Import code.theories.Prelude.
Require Import code.theories.TransitionSystem.

(* Definition 7, with a total monitor update and no initial observation.
   M can be a tuple/list of monitor states. TS_states is only metadata. *)
Definition passive_comp {S A M : Type}
 (ts : TransitionSystem S A) (m0 : M)
 (update : M -> S -> A -> S -> M) : TransitionSystem (S * M) A :=
 {| TS_states := map (fun s => (s,m0)) (TS_states ts);
    TS_acts := TS_acts ts;
    TS_init := fun c => TS_init ts (fst c) /\ snd c = m0;
    TS_trans := fun c a c' => TS_trans ts (fst c) a (fst c') /\
       snd c' = update (snd c) (fst c) a (fst c');
    TS_label := fun c => [AP_loc c] |}.

Lemma passive_step_iff {S A M} (ts : TransitionSystem S A) (m0 : M)
 (u : M -> S -> A -> S -> M) s m a s' m' :
 TS_trans (passive_comp ts m0 u) (s,m) a (s',m') <->
 TS_trans ts s a s' /\ m' = u m s a s'.
Proof. reflexivity. Qed.

Lemma passive_projection {S A M} (ts : TransitionSystem S A) (m0 : M)
 (u : M -> S -> A -> S -> M) c :
 TS_reachable (passive_comp ts m0 u) c -> TS_reachable ts (fst c).
Proof.
 intro H; induction H as [c Hi | c a c' Hr IH Ht].
 - apply ts_reach_init. exact (proj1 Hi).
 - eapply ts_reach_step; [exact IH | exact (proj1 Ht)].
Qed.

Lemma passive_lift {S A M} (ts : TransitionSystem S A) (m0 : M)
 (u : M -> S -> A -> S -> M) s :
 TS_reachable ts s -> exists m, TS_reachable (passive_comp ts m0 u) (s,m).
Proof.
 intro H; induction H as [s Hi | s a s' Hr [m IH] Ht].
 - exists m0. apply ts_reach_init. split; [exact Hi | reflexivity].
 - exists (u m s a s'). eapply ts_reach_step.
   + exact IH.
   + split; [exact Ht | reflexivity].
Qed.
