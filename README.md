# Artifact: From Program Graphs to Proofs: Automating Security Verification with Coq

## Dependencies and Version

* **Rocq Version:** Rocq 9.0 (tested with Rocq Platform `2025.08`).
* **Extra Packages:** None. Only standard Rocq / Coq standard library modules are required.
* **Shell Environment:**
  * **Linux / macOS:** Bash and `rocq` (or `coqc`) on `PATH`.
  * **Windows:** Git Bash (included with Git for Windows) plus a Rocq installation.

## Installing Dependencies

* **Rocq:** Download and install from the [Rocq Installation Guide](https://rocq-prover.org/install), browse [Rocq Prover and Rocq Platform releases](https://rocq-prover.org/releases), or view [Rocq Platform 2025.08.0 Release Notes](https://rocq-prover.org/releases/2025.08.0).
* **Git Bash (Windows):** Install from [Git for Windows](https://gitforwindows.org/) or [Git Install for Windows](https://git-scm.com/install/windows).

## Building and Cleaning

Run all build and clean commands from the `code/` directory in Bash (or Git Bash on Windows):

```bash
cd code
chmod +x build.sh clean.sh
./build.sh
```
To remove generated build files run:
```bash
cd code
./clean.sh
```

# Extending the Framework with New Case Studies

To add a new case study (`<Case>`) to the project, add shared definitions to `theories/Prelude.v`, create three files under `theories/Examples/`, and append them in dependency order to `code/_CoqProject`.

## 1. Extend `theories/Prelude.v`

Put shared types, environment/state definitions, and reusable helpers in `theories/Prelude.v` so later modules can import them without duplication.

* **Add shared domain constructs:** Introduce new variable types, state fields, value domains, or environment structures if the new case study requires distinct variable kinds or additional state information.
* **Add reusable helpers:** Place common guards, decidable checks, or general helper lemmas used across multiple case studies or shared between a program graph and its monitor.
* **Keep case-specific logic out:** Keep transitions, monitor rules, and case-specific theorems inside `theories/Examples/` rather than `Prelude.v`.

## 2. Adding a New Case Study

To extend the framework with a new case study (`<Case>`):

1. **Extend `theories/Prelude.v` (if needed):** Add shared types, variable/state definitions, or reusable helper lemmas needed across modules while keeping case-specific logic in `theories/Examples/`.
2. **Add the three case study files under `theories/Examples/`:**
   * `theories/Examples/<Case>.v` — Program graph definitions and transition system setup.
   * `theories/Examples/<Case>Monitor.v` — Monitor program graph and guard/status definitions.
   * `theories/Examples/<Case>Proofs.v` — Single-trace evaluation helpers (`Eval compute`) and transition-system safety proofs (`Lemma` / `Theorem`). Case-specific step records, monitor lists, and environment lookups may remain explicit per case study.
3. **Update `code/_CoqProject` in dependency order:** Append the new files at the end of `code/_CoqProject` in order:

```text
theories/Examples/<Case>.v
theories/Examples/<Case>Monitor.v
theories/Examples/<Case>Proofs.v
```

1. **Rebuild and verify:** Run `./clean.sh` followed by `./build.sh` in `code/`.