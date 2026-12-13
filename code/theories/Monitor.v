Require Import code.theories.Prelude.
(* Code is used in Parallel composition for trace generation*)
Inductive MonitorStatus := MonValid | MonInvalid.
 
Definition monitor_status_eqb (s1 s2 : MonitorStatus) : bool :=
  match s1, s2 with
  | MonValid,   MonValid   => true
  | MonInvalid, MonInvalid => true
  | _,          _          => false
  end.
