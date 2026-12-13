Require Import code.theories.Prelude.
Require Import code.theories.ProgramGraph.
Require Import code.theories.TransitionSystem.
Require Import code.theories.ParallelComp.
Require Import code.theories.Examples.Mult.
Require Import code.theories.Examples.MultMonitor.

(*_________________Single Trace verification section:_________________________ *)
(* single monitor trace stuff here - if doing multiple monitors you'd pass a list of monitor entries instead *)
Record RPMStep := mkRPMStep {
  step_loc   : MultLoc;
  step_monq  : OverflowMonQ;
  step_act   : MultPAct;
  step_x     : nat;
  step_y     : nat;
  step_res   : nat;
}.
Definition show_rpm_step (s : MultLoc * OverflowMonQ * MultPAct * Eval) : RPMStep :=
  match s with
  | (loc, monq, act, e) =>
      mkRPMStep loc monq act (e var_x) (e var_y) (e var_res)
  end.
 
Definition show_rpm_trace (trace : list (MultLoc * OverflowMonQ * MultPAct * Eval))
  : list RPMStep :=
  map show_rpm_step trace.

(* runs trace with just one monitor (overflow monitor) for 50 steps *)
Definition run_rpm_test (m n : nat) :=
  generate_synchronized_trace 
    (* Inject Program Graph *)
    (prog_bridge mult_loc_eqb (rpm_pg_simple m n))

    (* Inject Monitor Graph (with its action matcher) *)
    (fun q act => mon_bridge overflow_mon_loc_eqb (mult_overflow_monitor_pg m n) mult_p_act_eqb q act)

    (* Fuel, Init Prog Loc, Init Mon Loc, Init Env *)
    50 
    MStart 
    OFValidQ 
    (mult_init_eval m n).
(* checks if the single monitor ever hits OFInvalidQ (this is different when using multiple monitors) *)
Fixpoint verify_trace_safe {Q1 Act Eval : Type} 
  (trace : list (Q1 * OverflowMonQ * Act * Eval)) : bool :=
  match trace with
  | [] => true (* Safe *)
  | (_, OFInvalidQ, _, _) :: _ => false (* Found a violation *)
  | (_, OFValidQ, _, _) :: rest => verify_trace_safe rest (* State is valid *)
  end.


Definition test_trace := run_rpm_test 2000 50.
Time Eval compute in (show_rpm_trace test_trace).
Time Eval compute in (verify_trace_safe test_trace).

(*_________________Proof Section with parallel composition with the_________________*)
Definition mult_combined_of_ts (m n : nat) :=
 
    TS_parallel_sync
      (TS_of_PG (rpm_pg_simple m n) mult_loc_eqb (mult_init_eval m n))
      (TS_of_PG (mult_overflow_monitor_pg m n) overflow_mon_loc_eqb (mult_init_eval m n))
      [PActAdd;PActDouble]
      mult_p_act_eqb.

Definition mult_overflow_safe (init_m init_n : nat) (s : (MultLoc * OverflowMonQ) * Eval) : Prop :=
  match s with
  | ((MStop, OFValidQ), e) => Nat.leb (e var_res) MAX_UINT16 = true /\ Nat.leb (e var_y) MAX_UINT16 = true
  | ((MLoop, OFValidQ), e) => Nat.leb (e var_res) MAX_UINT16 = true /\ Nat.leb (e var_y) MAX_UINT16 = true
  | _                      => True
  end.

Lemma invariant_overflow_initial :
  forall init_m init_n s,
    TS_init (mult_combined_of_ts init_m init_n) s ->
    mult_overflow_safe init_m init_n s.
Proof.
  intros init_m init_n s Hinit.
  destruct s as [[l e] mon].
  unfold TS_parallel_sync, TS_of_PG in Hinit.
  simpl in Hinit.
  destruct Hinit as [Hpinit Hmoninit].
  destruct Hpinit as [Hloc Hguard].
  unfold mult_overflow_safe.
  destruct l.
  all: try trivial.
  all: try simpl in Hloc.
  all: discriminate.
Qed.

Lemma mult_safe_overflow_preservation :
  forall init_m init_n s a s',
    Nat.leb (init_n) MAX_UINT16 = true ->
    TS_reachable (mult_combined_of_ts init_m init_n) s ->
    TS_trans (mult_combined_of_ts init_m init_n) s a s' ->
    mult_overflow_safe init_m init_n s ->
    mult_overflow_safe init_m init_n s'.
Proof.
  intros init_m init_n [[l mon] e] a [[l' mon'] e'] n Hreach Htrans Hinv.
  
  (*Separates the problem into subproofs for each action*)
  unfold TS_trans, TS_parallel_sync in Htrans.
  destruct a; simpl in Htrans.

(* --- CASE: ActInit (Not Shared) --- *)
  - simpl in *.
    destruct Htrans as [Hmult Hmon_eq].
    destruct Hmult as [ep [Hinp [Hsrcp [Hactp [Hguardp [Htgtp Heffp]]]]]].

    destruct Hinp as [Heq1 | [Heq2 | [Heq3 |[Heq4 | Hfalse]]]].
    (*gets rid of any edge that doesn't have a matching action *)
    all: try subst ep; try discriminate Hactp.
    + simpl in*.
      subst l'.
      destruct mon'.
      * subst.
        unfold edge_effect,rpm_effect_init in *; simpl.
        split.
        trivial.
        unfold update_eval.
        simpl.
        unfold eval_cond, edge_guard in *. simpl in *.
        exact n.
      * trivial.
    + contradiction.
 
  (* --- CASE: ActAdd (Shared) --- *)
  - simpl in *.
    destruct Htrans as [Hmult Hmon].
    destruct Hmult as [ep [Hinp [Hsrcp [Hactp [Hguardp [Htgtp Heffp]]]]]].
    subst  l'. 
    destruct Hinp as [Heq1 | [Heq2 | [Heq3 |[ Heq4 |Hfalse]]]].
    (*gets rid of any edge that doesn't have a matching action *)
    all: try subst ep; try discriminate Hactp; try contradiction.
    destruct Hmon as [em [Hinm [Hsrcm [Hactm [Hguardm [Htgtm Heffm]]]]]].
    destruct Hinm as [Heqm1 | [Heqm2 | [ Heqm3 | [Heqm4 |Hfalse]]]].
    all: try subst em; try discriminate Hactm ; try contradiction.
    + subst l. simpl in *.
      destruct mon'.
      rewrite Heffp.
      unfold edge_effect; simpl.
      * 
        unfold eval_cond, edge_guard, guard_x_gt_0 in Hguardp; simpl in Hguardp.
        unfold eval_cond, edge_guard in Hguardm.
        simpl in Hguardm.
        unfold mult_inv_overflow, rpm_get_effect in Hguardm. simpl in *. 
        apply andb_true_iff in Hguardm.
        exact Hguardm.
      * trivial.
    + unfold edge_tgt. simpl.
      subst mon'.
      unfold edge_tgt. simpl.
      trivial.


  (* --- CASE: ActDone (Not-Shared) --- *)
  - simpl in *.
    destruct Htrans as [Hmult Hmon].
    destruct Hmult as [ep [Hinp [Hsrcp [Hactp [Hguardp [Htgtp Heffp]]]]]].
    subst l'. 
    destruct Hinp as [Heq1 | [Heq2 | [Heq3 |[ Heq4 |Hfalse]]]].
    (*gets rid of any edge that doesn't have a matching action *)
    all: try subst ep; try discriminate Hactp.
    destruct Hmon as [em [Hinm [Hsrcm [Hactm [Hguardm [Htgtm Heffm]]]]]].
    destruct Hinm as [Heqm1 | [Heqm2 | [ Heqm3 | [Heqm4 |Hfalse]]]].
    all: try subst em; try discriminate Hactm ; try contradiction.
    + simpl in*.
        destruct mon'.
        * subst.
          unfold edge_effect,edge_guard, eval_cond ,mult_inv_overflow,update_eval in *; simpl in *.
        apply andb_true_iff in Hguardm.
        exact Hguardm.
      * trivial.

   + simpl in*.
     subst mon'.
     trivial.
   
   - simpl in *.
    destruct Htrans as [Hmult Hmon_eq].
    destruct Hmult as [ep [Hinp [Hsrcp [Hactp [Hguardp [Htgtp Heffp]]]]]].
    subst l' l. 
    destruct Hinp as [Heq1 | [Heq2 | [Heq3 |[ Heq4 |Hfalse]]]].
    all: try subst ep; try discriminate Hactp ; try contradiction.
    unfold edge_tgt, edge_src in *.
    simpl in *.
    subst mon.
    destruct mon'.
    + subst e'.
      unfold edge_effect.
      simpl.
      unfold rpm_effect_done.
      exact Hinv.
    + trivial.
Qed.
Theorem program_overflow_safety :
  forall init_m init_n s,
    Nat.leb (init_n) MAX_UINT16 = true ->
    TS_reachable (mult_combined_of_ts init_m init_n) s ->
    mult_overflow_safe init_m init_n s.
Proof.
  intros init_m init_n s n Hreach.
  induction Hreach as [s Hinit | s a s' Hreach IH Htrans].
  (* Case: Initial *)
  - apply invariant_overflow_initial.
    exact Hinit.
  (* Case: Preserved *)
  - apply mult_safe_overflow_preservation with (s := s) (a := a).
    + exact n.
    + exact Hreach.
    + exact Htrans.
    + exact IH.
Qed.




















