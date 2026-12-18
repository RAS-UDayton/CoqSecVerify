# CoqSecVerify — Verification artifact

This package supports the manuscript *A Coq-Based Framework for Compositional
Verification of Software Security and Safety Properties*. The active formalization
uses generated formula-progression monitors and passive program–monitor
composition. Legacy case-specific predicted-effect monitors and their proofs
are retained under `historical/` for archival reference only;
they are excluded from the active build and are not evidence for the paper.

## Requirements

- Rocq Prover 9.1.x, on the PATH. The original HTTP measurements used 9.1.0.
  The internal reviewer independently rebuilt the previous artifact on 9.1.1.
- Python 3.10+ for the build and benchmark scripts.
- `psutil` for the HTTP benchmark only (`python -m pip install psutil`).

## Clean full build and assumption checks

Extract the ZIP, open a terminal in its root (the directory containing this
README), and run:

```sh
python run_full_build.py
```

On systems where Python 3 is invoked as `python3`, use that command instead.
On Windows the command also works with `py -3`. If Rocq is not on PATH,
use `--rocq /path/to/rocq` (quote a path containing spaces).

The script removes stale Rocq build outputs from the active source tree,
compiles every file listed in `code/_CoqProject` in
dependency order, captures the Rocq version, and records the stack limit where
available. It does not change the stack size. The legacy `Time Eval compute`
on a large unary-natural RPM trace is excluded.

The expected result is a final `PASS` line and
`Closed under the global context` for every listed `Print Assumptions` command.
A compilation error or a missing closed-assumption report causes a nonzero
exit code. The script generates:

- `evidence/r4_full_build.log`
- `evidence/r4_full_compile_times.csv`

The supplied build log records validation of the original candidate package. Repository paths have been adjusted for this public layout; rerun the build to independently validate it.

## Formal and executable evidence

- `FormulaCorrectness.v`: formula progression correctness.
- `PassiveComp.v` and `PassiveArithmetic.v`: passive projection/lift,
  repeated-addition invariants and the conditional RPM range guarantee.
- `PassiveChecks.v`: the five repeated-addition configurations, three RPM
  configurations, generated-monitor violation localization at transition 12,
  and the additional (1, 40000) example distinguishing strict arithmetic
  range checking from final-product representability.
- `HTTPSecurityExtended.v`: generated HTTP monitors and checked examples of
  the original and controlled variants.
- `HTTPUniversal.v`: original HTTP model relational step agreement,
  determinism, binary-input stopping and prefix bounds, and executable
  violation profiles.

The RPM specification is deliberately unchanged: all addition/doubling outputs
must satisfy the 16-bit range for both the accumulator and doubled operand.
Arithmetic models use natural numbers, not fixed-width machine arithmetic.

## HTTP benchmark

The original HTTP timing and validation data are preserved without modification
in `evidence/security_results.zip` (converted losslessly from the previous RAR).
It contains the original environment metadata, three CSV tables, and evaluation
logs. The expected archive contains 1,114 configurations, 506 with violations,
608 without violations, and 11,140 timing measurements.

To independently verify the configurations without collecting new timings:

```sh
python benchmark_security.py --validate-only
```

To rerun the full timing and validation experiment:

```sh
python benchmark_security.py
```

The default performs ten repetitions of each configuration, each evaluating
a batch of 100 executions. It starts a Rocq process per timing run, so a full
run can take substantial time depending on hardware. Use
`python benchmark_security.py --pilot` for a small preliminary run. Set a new
results directory with `--output security_results_new` to avoid overwriting
earlier generated outputs. The benchmark writes temporary Rocq source files
under the active code directory and removes them on normal completion; it
does not overwrite the committed `SecurityBench.v`. Peak-memory fields are
platform-dependent and are not used as manuscript results.

The existing timings concern the unchanged HTTP program and monitor algorithms.
No new arithmetic execution timings are claimed. This artifact accompanies the manuscript prepared for journal submission.

## Installation resources

- [Rocq installation guide](https://rocq-prover.org/install)
- [Rocq releases](https://rocq-prover.org/releases)
