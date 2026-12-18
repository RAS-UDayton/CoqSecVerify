Require Import code.theories.Examples.HTTPSecurityExtended.
Set Printing Width 100000.
Require Import code.theories.Prelude.
Fixpoint bench (n fuel fault v a t d mask : nat) : nat := match n with 0 => 0 | S m => length (experiment fuel fault v a t d mask) + bench m fuel fault v a t d mask end.
Time Eval vm_compute in (bench 100 16 3 0 0 0 1 63).
