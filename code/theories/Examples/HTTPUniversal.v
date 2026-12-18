Require Import code.theories.Prelude.
Require Import code.theories.ProgramGraph.
Require Import code.theories.TransitionSystem.
Require Import code.theories.ParallelComp.
Require Import code.theories.Examples.HTTP.
Require Import code.theories.Examples.HTTPSecurityExtended.

Definition http_ts := TS_of_PG (handler_pg 0 0 0 0)
  handler_loc_eqb (http_init_eval 0 0 0 0).
Definition hstep (s : TS_State HandlerLoc) :=
  match variant_step 0 (handler_pg 0 0 0 0) (fst s) (snd s) with
  | Some (q,a,f) => Some (a,(q,f (snd s)))
  | None => None
  end.

(* The original relational model and executable driver agree. *)
Theorem http_step_iff : forall s a s',
  TS_trans http_ts s a s' <-> hstep s = Some (a,s').
Proof.
  intros [q e] a [q' e']; split.
  - intros [edge [Hin [Hs [Ha [Hg [Ht He]]]]]].
    cbn [http_ts TS_of_PG TS_trans handler_pg PG_edges] in Hin.
    repeat (destruct Hin as [Hin|Hin]; [subst edge|]); try contradiction;
      cbn [edge_src edge_act edge_guard edge_tgt edge_effect eval_cond] in *;
      subst q a q' e';
      cbv beta iota zeta delta [hstep variant_step prog_bridge find_first_match handler_pg PG_edges
           handler_loc_eqb fst snd List.find Nat.eqb cond_true edge_src edge_act edge_guard edge_tgt edge_effect eval_cond] in *;
      try rewrite Hg; try reflexivity.
    all: unfold guard_is_terminal in Hg;
      destruct (guard_is_retry_400 e) eqn:Hr; simpl in Hg; try discriminate;
      try rewrite Hr; try rewrite Hg; reflexivity.
  - intros H.
    destruct q.
    + change (Some (ActInit,(HReceived,effect_init e)) = Some (a,(q',e'))) in H.
      inversion H; subst.
      exists (HStart,cond_true,ActInit,effect_init,HReceived).
      cbn [http_ts TS_of_PG TS_trans handler_pg PG_edges edge_src edge_act edge_guard edge_tgt edge_effect eval_cond cond_true In fst snd].
      repeat split; auto 8.
    + change (Some (ActParse,(HParsed,effect_parse e)) = Some (a,(q',e'))) in H.
      inversion H; subst.
      exists (HReceived,cond_true,ActParse,effect_parse,HParsed).
      cbn [http_ts TS_of_PG TS_trans handler_pg PG_edges edge_src edge_act edge_guard edge_tgt edge_effect eval_cond cond_true In fst snd].
      repeat split; auto 8.
    + change (Some (ActProcess,(HEvaluated,effect_process e)) = Some (a,(q',e'))) in H.
      inversion H; subst.
      exists (HParsed,cond_true,ActProcess,effect_process,HEvaluated).
      cbn [http_ts TS_of_PG TS_trans handler_pg PG_edges edge_src edge_act edge_guard edge_tgt edge_effect eval_cond cond_true In fst snd].
      repeat split; auto 8.
    + cbv beta iota zeta delta [hstep variant_step prog_bridge find_first_match handler_pg PG_edges
          handler_loc_eqb fst snd List.find Nat.eqb] in H.
      destruct (guard_is_retry_400 e) eqn:Hr.
      * inversion H; subst.
        exists (HEvaluated,guard_is_retry_400,ActParse,effect_parse,HReceived).
        cbn [http_ts TS_of_PG TS_trans handler_pg PG_edges edge_src edge_act edge_guard edge_tgt edge_effect eval_cond In fst snd].
        repeat split; auto 8.
      * destruct (guard_is_terminal e) eqn:Ht; try discriminate.
        inversion H; subst.
        exists (HEvaluated,guard_is_terminal,ActComplete,effect_complete,HTerminated).
        cbn [http_ts TS_of_PG TS_trans handler_pg PG_edges edge_src edge_act edge_guard edge_tgt edge_effect eval_cond In fst snd].
        repeat split; auto 8.
    + change (None = Some (a,(q',e'))) in H. discriminate.

Qed.

Theorem http_deterministic : forall s a b t u,
  TS_trans http_ts s a t -> TS_trans http_ts s b u -> a = b /\ t = u.
Proof.
  intros s a b t u H K. apply http_step_iff in H. apply http_step_iff in K.
  rewrite H in K. inversion K. auto.
Qed.

(* Return true only if termination is observed within n transitions. *)
Fixpoint stops_within (n : nat) (s : TS_State HandlerLoc) : bool :=
  match hstep s with
  | None => true
  | Some (_,t) => match n with 0 => false | S k => stops_within k t end
  end.
Inductive http_path : TS_State HandlerLoc -> list Observation -> TS_State HandlerLoc -> Prop :=
| hp_nil : forall s, http_path s [] s
| hp_cons : forall q e a q' e' xs t,
    TS_trans http_ts (q,e) a (q',e') ->
    http_path (q',e') xs t ->
    http_path (q,e) (obs q e a q' e' :: xs) t.

Lemma stops_bounds_path : forall s xs t,
  http_path s xs t -> forall n, stops_within n s = true -> length xs <= n.
Proof.
  intros s xs t H. induction H as [s|q e a q' e' xs t Hstep Hpath IH]; intros n Hstop.
  - simpl. lia.
  - apply http_step_iff in Hstep. destruct n; cbn [stops_within] in Hstop; rewrite Hstep in Hstop; try discriminate.
    simpl. specialize (IH n Hstop). lia.
Qed.
Definition binary (n : nat) := n = 0 \/ n = 1.
Definition initial_http v a t d : TS_State HandlerLoc := (HStart,http_init_eval v a t d).
Theorem http_binary_stops : forall v a t d,
  binary v -> binary a -> binary t -> binary d ->
  stops_within 16 (initial_http v a t d) = true.
Proof.
  intros v a t d Hv Ha Ht Hd.
  unfold binary in Hv, Ha, Ht, Hd.
  destruct Hv as [Hv | Hv]; destruct Ha as [Ha | Ha];
    destruct Ht as [Ht | Ht]; destruct Hd as [Hd | Hd];
    subst v; subst a; subst t; subst d; vm_compute; reflexivity.
Qed.
Theorem http_binary_path_bound : forall v a t d xs s,
  binary v -> binary a -> binary t -> binary d ->
  http_path (initial_http v a t d) xs s -> length xs <= 16.
Proof.
  intros v a t d xs s Hv Ha Ht Hd Hpath.
  eapply stops_bounds_path; [exact Hpath|]. apply http_binary_stops; assumption.
Qed.

(* Exact profiles of the existing experiment, including first violation indices. *)
Fixpoint first_bad (i : nat) (rows : list (list bool)) (j : nat) : nat :=
  match rows with
  | [] => 0
  | row :: rest => if nth j row false then i else first_bad (S i) rest j
  end.
Definition profile v a t d :=
  let rows := experiment 32 0 v a t d 63 in
  (length rows, map (first_bad 1 rows) (seq 0 6)).
Definition expected_profile v a t d :=
  if d =? 0 then (4,[3;0;0;0;0;0])
  else if v =? 0 then (16,[0;0;0;3;0;0])
  else if (a =? 1) && (t =? 0) then (4,[0;3;0;3;0;0])
  else (4,[0;0;0;0;0;0]).
Theorem http_binary_profiles : forall v a t d,
  binary v -> binary a -> binary t -> binary d ->
  profile v a t d = expected_profile v a t d.
Proof.
  intros v a t d Hv Ha Ht Hd.
  unfold binary in Hv, Ha, Ht, Hd.
  destruct Hv as [Hv | Hv]; destruct Ha as [Ha | Ha];
    destruct Ht as [Ht | Ht]; destruct Hd as [Hd | Hd];
    subst v; subst a; subst t; subst d; vm_compute; reflexivity.
Qed.
Print Assumptions http_step_iff.
Print Assumptions http_deterministic.
Print Assumptions http_binary_stops.
Print Assumptions http_binary_path_bound.
Print Assumptions http_binary_profiles.
