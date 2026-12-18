Require Import code.theories.Prelude.
Require Import code.theories.Monitor.
Require Import code.theories.ParallelComp.

(* Safety fragment: globally, weak until, triggered next weak until,
   and conjunction. Atoms are decidable predicates on observations. *)
Inductive SafetyFormula (E : Type) : Type :=
| Always : (E -> bool) -> SafetyFormula E
| WeakUntil : (E -> bool) -> (E -> bool) -> SafetyFormula E
| AfterUntil : (E -> bool) -> (E -> bool) -> (E -> bool) -> SafetyFormula E
| Both : SafetyFormula E -> SafetyFormula E -> SafetyFormula E.
Arguments Always {E} _.
Arguments WeakUntil {E} _ _.
Arguments AfterUntil {E} _ _ _.
Arguments Both {E} _ _.

(* Independent finite-prefix semantics. Pending obligations are not failures. *)
Fixpoint weak_ok {E} (p q : E -> bool) (xs : list E) : bool :=
 match xs with [] => true | x::tl => q x || (p x && weak_ok p q tl) end.
Fixpoint after_ok {E} (r p q : E -> bool) (xs : list E) : bool :=
 match xs with [] => true | x::tl =>
 (negb (r x) || weak_ok p q tl) && after_ok r p q tl end.
Fixpoint satisfies {E} (f : SafetyFormula E) (xs : list E) : bool :=
 match f with
 | Always p => forallb p xs
 | WeakUntil p q => weak_ok p q xs
 | AfterUntil r p q => after_ok r p q xs
 | Both a b => satisfies a xs && satisfies b xs
 end.

(* Formula progression: residual obligations after one observation. *)
Inductive Residual (E : Type) : Type :=
| Good : Residual E | Bad : Residual E
| Pending : SafetyFormula E -> Residual E
| Pair : Residual E -> Residual E -> Residual E.
Arguments Good {E}.
Arguments Bad {E}.
Arguments Pending {E} _.
Arguments Pair {E} _ _.
Definition join {E} (a b : Residual E) : Residual E :=
 match a,b with Bad,_ | _,Bad => Bad | Good,x | x,Good => x | _,_ => Pair a b end.
Fixpoint progress {E} (f : SafetyFormula E) (x : E) : Residual E :=
 match f with
 | Always p => if p x then Pending f else Bad
 | WeakUntil p q => if q x then Good else if p x then Pending f else Bad
 | AfterUntil r p q => if r x then Pair (Pending (WeakUntil p q)) (Pending f) else Pending f
 | Both a b => join (progress a x) (progress b x)
 end.
Fixpoint advance {E} (s : Residual E) (x : E) : Residual E :=
 match s with Good => Good | Bad => Bad | Pending f => progress f x
 | Pair a b => join (advance a x) (advance b x) end.
Fixpoint accepting {E} (s : Residual E) : bool :=
 match s with Bad => false | Pair a b => accepting a && accepting b | _ => true end.
Definition formula_to_monitor {A E} (f : SafetyFormula E) : MonEntry A E :=
 mk_entry (Pending f) (fun s (_ : A) x => advance s x)
 (fun s => if accepting s then MonValid else MonInvalid).
