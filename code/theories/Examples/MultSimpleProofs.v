Require Import code.theories.Prelude.
Require Import code.theories.ProgramGraph.
Require Import code.theories.TransitionSystem.
Require Import code.theories.ParallelComp.
Require Import code.theories.Examples.Mult.
Require Import code.theories.Examples.MultMonitor.
Require Import code.theories.Examples.MultProofs.

(*Iterative Multiplication Proof with no Parallel composition*)
(* Multiplication transition system *)
Definition mult_ts (m n : nat) :=
      TS_of_PG (mult_pg_simple m n) mult_loc_eqb (mult_init_eval m n).

(* Safety invariant for positive integer multiplication *)
Definition mult_safe (init_m init_n : nat) (s : MultLoc * Eval) : Prop :=
match s with
| (MStop, e) => e var_y = init_n * init_m /\ e var_x = 0 /\ e var_n = init_n 
| (MLoop, e) => e var_y = init_n * (init_m - e var_x) /\ e var_n = init_n /\ e var_x <= init_m
| _ => True
end.

(* Safety proof for multiplication program *)
Lemma invariant_initial :
  forall init_m init_n s,
    TS_init (mult_ts init_m init_n) s ->
    mult_safe init_m init_n s.
Proof.
  intros init_m init_n s Hinit.
  destruct s as [l e].
  unfold mult_ts, TS_of_PG in Hinit.
  simpl in Hinit.
  destruct Hinit as [Hpinit Hmoninit].
  unfold mult_safe.
  destruct l.
  all: try trivial.
  all: discriminate.
Qed.
Lemma mult_safe_preservation :
  forall init_m init_n s a s',
    TS_reachable (mult_ts init_m init_n) s ->
    TS_trans (mult_ts init_m init_n) s a s' ->
    mult_safe init_m init_n s ->
    mult_safe init_m init_n s'.
Proof.
  intros init_m init_n [l e] a [l' e'] Hreach Htrans Hinv.
  
  (*Separates the problem into subproofs for each Action*)
  unfold TS_trans in Htrans.
  destruct a; simpl in Htrans.

  (* --- CASE: ActInit --- *)
  - simpl in *.
    destruct Htrans as [He [Hin [Hsrc [Hact [Hguard [Htgt Heff]]]]]]. 
    subst l'.
    destruct Hin as [Heq1 | [Heq2 | [Heq3 | Hfalse]]].
    (*gets rid of any edge that doesn't have a matching action *)
    all: try subst He;  try discriminate Hact; try contradiction. 
    + simpl in*.
      subst e'.
      unfold edge_effect; simpl.
      unfold mult_effect_init, mult_init_eval, update_eval.
      simpl.
      rewrite Nat.sub_diag.
      split.
      * trivial.
      * split.
        all: reflexivity. 

  (* --- CASE: ActAdd --- *)
  - simpl in *.
    destruct Htrans as [He [Hin [Hsrc [Hact [Hguard [Htgt Heff]]]]]].
    subst  l'. 
    destruct Hin as [Heq1 | [Heq2 | [Heq3 | Hfalse]]].
    (*gets rid of any edge that doesn't have a matching action *)
    all: try subst He; try discriminate Hact; try contradiction.
    + subst l. simpl in *.
      subst e'.
      unfold edge_effect; simpl.
      destruct Hinv as [Hinv_math [Hinv_n Hinv_x]].
      split.
      * unfold mult_effect_step, update_eval. simpl.
        rewrite Hinv_n.
        rewrite Hinv_math.
        unfold eval_cond, edge_guard, guard_x_gt_0 in Hguard; simpl in Hguard.
        apply Nat.ltb_lt in Hguard.
        rewrite Nat.mul_sub_distr_l.
        rewrite Nat.mul_sub_distr_l.
        rewrite Nat.mul_sub_distr_l.
        rewrite Nat.mul_1_r.
        rewrite Nat.sub_sub_distr.
        lia.
        {
          assert (H_x_ge_1 : 1 <= e var_x) by lia.
          apply Nat.mul_le_mono_l with (p := init_n) in H_x_ge_1.
          rewrite Nat.mul_1_r in H_x_ge_1.
          exact H_x_ge_1.
        }
        {
          apply Nat.mul_le_mono_l with (p := init_n) in Hinv_x.
          exact Hinv_x.
        }
      * split.
        {
          unfold mult_effect_step, update_eval; simpl.
          exact Hinv_n.
        }
        {
          unfold mult_effect_step, update_eval; simpl.
          lia.
        }

  (* --- CASE: ActDone --- *)
  - simpl in *.
    destruct Htrans as [He [Hin [Hsrc [Hact [Hguard [Htgt Heff]]]]]].
    subst l'. 
    destruct Hin as [Heq1 | [Heq2 | [Heq3 | Hfalse]]].
    (*gets rid of any edge that doesn't have a matching action *)
    all: try subst He; try discriminate Hact; try contradiction.
    + subst l.
      simpl in *. 
      rewrite Heff.
      unfold edge_effect, mult_effect_done; simpl.
      destruct Hinv as [Hinv_math [Hinv_n Hinv_x]].
      unfold eval_cond, edge_guard, guard_x_eq_0 in Hguard; simpl in Hguard.
      apply Nat.eqb_eq in Hguard.
      split.
      * rewrite Hguard in Hinv_math.
        rewrite Nat.sub_0_r in Hinv_math.
        exact Hinv_math.
      * split.
        {
          exact Hguard.
        }
        {
          exact Hinv_n.
        }
Qed.

Theorem program_safety :
  forall init_m init_n s,
    TS_reachable (mult_ts init_m init_n) s ->
    mult_safe init_m init_n s.
Proof.
  intros init_m init_n s Hreach.
  induction Hreach as [s Hinit | s a s' Hreach IH Htrans].
  (* Case: Initial *)
  - apply invariant_initial.
    exact Hinit.
  (* Case: Preserved *)
  - apply mult_safe_preservation with (s := s) (a := a).
    + exact Hreach.
    + exact Htrans.
    + exact IH.
Qed.






