Require Import code.theories.Prelude.
Require Import code.theories.ProgramGraph.
Require Import code.theories.TransitionSystem.
Require Import code.theories.ParallelComp.
Require Import code.theories.SafetyFormula.
Require Import code.theories.PassiveComp.
Require Import code.theories.Examples.Mult.

Definition rpm_ts m n := TS_of_PG (rpm_pg_simple m n) mult_loc_eqb (mult_init_eval m n).
Definition rpm_obs := (TS_State MultLoc * MultPAct * TS_State MultLoc)%type.
Definition rpm_range (s : TS_State MultLoc) : bool :=
 (snd s var_res <=? MAX_UINT16) && (snd s var_y <=? MAX_UINT16).
Definition rpm_pred (o : rpm_obs) : bool :=
 let '(_,a,s') := o in
 match a with PActAdd | PActDouble => rpm_range s' | _ => true end.
Definition rpm_formula := Always rpm_pred.
Definition rpm_entry : MonEntry MultPAct rpm_obs := formula_to_monitor rpm_formula.
Definition rpm_update (r : Residual rpm_obs) s a s' := advance r (s,a,s').
Definition rpm_passive m n := passive_comp (rpm_ts m n) (Pending rpm_formula) rpm_update.

(* A reachable accepting state retains the original Always obligation. *)
Lemma rpm_residual_shape m n c : TS_reachable (rpm_passive m n) c ->
 snd c = Pending rpm_formula \/ snd c = Bad.
Proof.
 intro H; induction H as [c Hi | c a c' Hr IH Ht].
 - left. exact (proj2 Hi).
 - destruct Ht as [_ Hu]. rewrite Hu. unfold rpm_update.
   destruct IH as [IH|IH]; rewrite IH.
   + change ((if rpm_pred (fst c,a,fst c') then Pending rpm_formula else Bad) = Pending rpm_formula \/
             (if rpm_pred (fst c,a,fst c') then Pending rpm_formula else Bad) = Bad).
     destruct (rpm_pred (fst c,a,fst c')); [left|right]; reflexivity.
   + right. reflexivity.
Qed.

(* Range guarantee conditional on monitor acceptance, NOT absence of overflow. *)
Definition rpm_invariant (c : TS_State MultLoc * Residual rpm_obs) : Prop :=
 accepting (snd c) = true ->
 match fst (fst c) with MStart => True | _ => rpm_range (fst c) = true end.

Theorem rpm_passive_range m n c : n <= MAX_UINT16 ->
 TS_reachable (rpm_passive m n) c -> rpm_invariant c.
Proof.
 intros Hn Hr. induction Hr as [c Hi | c a c' Hr IH Ht].
 - destruct c as [[l e] r]. destruct Hi as [[Hl Hg] Hm].
   unfold rpm_invariant; simpl in *. destruct l; try discriminate; auto.
 - destruct c as [[l e] r], c' as [[l' e'] r'].
   destruct Ht as [Hp Hu]. change (r' = rpm_update r (l,e) a (l',e')) in Hu.
   subst r'. unfold rpm_invariant in IH |- *. cbn [fst snd] in IH |- *.
   pose proof (rpm_residual_shape m n ((l,e),r) Hr) as Hshape.
   simpl in Hshape. destruct Hshape as [Hs|Hs]; subst r.
   + change (accepting (if rpm_pred ((l,e),a,(l',e')) then Pending rpm_formula else Bad) = true ->
             match l' with MStart => True | _ => rpm_range (l',e') = true end).
     destruct (rpm_pred ((l,e),a,(l',e'))) eqn:Hpred; cbn [accepting]; try discriminate.
     intros Haccept. destruct a.
     * destruct Hp as [ed [Hin [Hsrc [Ha [Hg [Ht He]]]]]].
       simpl in Hin. destruct Hin as [<-|[<-|[<-|[<-|[]]]]]; try discriminate Ha.
       simpl in Ht,He. subst l' e'.
       change ((0 <=? MAX_UINT16) && (n <=? MAX_UINT16) = true).
       change ((n <=? MAX_UINT16) = true).
       apply Nat.leb_le. exact Hn.
     * change (rpm_range (l',e') = true) in Hpred.
       destruct l'; try exact I; exact Hpred.
     * change (rpm_range (l',e') = true) in Hpred.
       destruct l'; try exact I; exact Hpred.
     * destruct Hp as [ed [Hin [Hsrc [Ha [Hg [Ht He]]]]]].
       simpl in Hin. destruct Hin as [<-|[<-|[<-|[<-|[]]]]]; try discriminate Ha.
       simpl in Hsrc,Ht,He. subst l l' e'. apply IH. reflexivity.
   + simpl. discriminate.
Qed.

Print Assumptions passive_projection.
Print Assumptions passive_lift.
Print Assumptions rpm_passive_range.

(* R2: reuse the existing proved program invariant, and lift it to the
   generated Always monitor over the passive transition system. *)
Require Import code.theories.Examples.MultSimpleProofs.
Definition mult_obs := (TS_State MultLoc * MultAct * TS_State MultLoc)%type.
Definition mult_pred (m n : nat) (o : mult_obs) : bool :=
 let '(_,_,(l,e)) := o in
 match l with MStop => Nat.eqb (e var_y) (m*n) | _ => true end.
Definition mult_formula m n := Always (mult_pred m n).
Definition mult_entry m n : MonEntry MultAct mult_obs :=
 formula_to_monitor (mult_formula m n).
Definition mult_update (r : Residual mult_obs) s a s' := advance r (s,a,s').
Definition mult_passive m n :=
 passive_comp (mult_ts m n) (Pending (mult_formula m n)) mult_update.

Lemma mult_pred_safe m n s a s' : mult_safe m n s' ->
 mult_pred m n (s,a,s') = true.
Proof.
 destruct s as [ls es], s' as [l e]. destruct l; simpl; auto.
 intros [H _]. apply Nat.eqb_eq. rewrite H. apply Nat.mul_comm.
Qed.

Theorem mult_passive_invariant m n c :
 TS_reachable (mult_passive m n) c ->
 mult_safe m n (fst c) /\ snd c = Pending (mult_formula m n).
Proof.
 intro H. induction H as [c Hi | c a c' Hr IH Ht].
 - split.
   + apply invariant_initial. exact (proj1 Hi).
   + exact (proj2 Hi).
 - destruct IH as [Hs Hm].
   destruct Ht as [Hp Hu].
   assert (Hsafe : mult_safe m n (fst c')).
   { eapply mult_safe_preservation.
     - eapply passive_projection. exact Hr.
     - exact Hp.
     - exact Hs. }
   split; [exact Hsafe|].
   rewrite Hu, Hm. unfold mult_update. change ((if mult_pred m n (fst c,a,fst c') then Pending (mult_formula m n) else Bad) = Pending (mult_formula m n)).
   assert (Hstep : forall (b : bool), b = true ->
     (if b then Pending (mult_formula m n) else Bad) = Pending (mult_formula m n)).
   { intros b Hb. subst b. reflexivity. }
   exact (Hstep (mult_pred m n (fst c,a,fst c'))
     (mult_pred_safe m n (fst c) a (fst c') Hsafe)).
Qed.

Theorem mult_passive_accepting m n c :
 TS_reachable (mult_passive m n) c -> accepting (snd c) = true.
Proof.
 intro H. rewrite (proj2 (mult_passive_invariant m n c H)). reflexivity.
Qed.
Print Assumptions mult_passive_invariant.
Print Assumptions mult_passive_accepting.
