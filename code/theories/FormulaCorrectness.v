Require Import code.theories.SafetyFormula.
Require Import code.theories.Prelude.
Fixpoint residual_ok {E} (s : Residual E) (xs : list E) : bool :=
 match s with Good => true | Bad => false | Pending f => satisfies f xs
 | Pair a b => residual_ok a xs && residual_ok b xs end.
Lemma join_ok : forall E (a b : Residual E) xs,
 residual_ok (join a b) xs = (residual_ok a xs && residual_ok b xs).
Proof. intros; destruct a; destruct b; simpl; try rewrite andb_true_r; try rewrite andb_false_r; reflexivity. Qed.
Lemma progress_ok : forall E (f : SafetyFormula E) x xs,
 residual_ok (progress f x) xs = satisfies f (x::xs).
Proof.
 intros E f; induction f as [p|p q|r p q|f1 IHf1 f2 IHf2]; intros x xs; simpl.
 - destruct (p x); reflexivity.
 - destruct (q x), (p x); reflexivity.
 - destruct (r x); simpl; reflexivity.
 - rewrite join_ok, IHf1, IHf2. reflexivity.
Qed.
Lemma advance_ok : forall E (s : Residual E) x xs,
 residual_ok (advance s x) xs = residual_ok s (x::xs).
Proof. intros E s; induction s; intros; simpl; try reflexivity.
 - apply progress_ok.
 - rewrite join_ok, IHs1, IHs2. reflexivity.
Qed.
Lemma empty_ok : forall E (f : SafetyFormula E), satisfies f [] = true.
Proof. intros E f; induction f; simpl; try reflexivity. rewrite IHf1, IHf2. reflexivity. Qed.
Lemma accepting_ok : forall E (s : Residual E), accepting s = residual_ok s [].
Proof. intros E s; induction s; simpl; try reflexivity.
 - symmetry; apply empty_ok.
 - rewrite IHs1, IHs2. reflexivity.
Qed.
Fixpoint execute {E} (s : Residual E) (xs : list E) : Residual E :=
 match xs with [] => s | x::tl => execute (advance s x) tl end.
Theorem residual_correct : forall E (xs : list E) (s : Residual E),
 accepting (execute s xs) = residual_ok s xs.
Proof. intros E xs; induction xs; intros; simpl. apply accepting_ok.
 rewrite IHxs, advance_ok. reflexivity. Qed.
Theorem formula_correct : forall E (f : SafetyFormula E) xs,
 accepting (execute (Pending f) xs) = satisfies f xs.
Proof. intros; apply residual_correct. Qed.
Print Assumptions formula_correct.
