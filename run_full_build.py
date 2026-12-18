#!/usr/bin/env python3
"""Clean, sequential build of EVERY source in _CoqProject, with evidence."""
import argparse
import csv
import os
import platform
import re
import shlex
import shutil
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rocq", default="rocq", help="Rocq executable or full path")
    parser.add_argument("--output", type=Path, default=None,
                        help="Evidence directory (default: artifact/evidence)")
    args = parser.parse_args()
    exe = shutil.which(args.rocq)
    if not exe:
        parser.error("Rocq not found. Add Rocq 9.1.x to PATH or pass --rocq.")
    root = Path(__file__).resolve().parent
    code = root / "code"
    output = (args.output or root / "evidence").resolve()
    output.mkdir(parents=True, exist_ok=True)
    log_path = output / "r4_full_build.log"
    csv_path = output / "r4_full_compile_times.csv"

    # The manifest is intentionally in dependency order. Translate its
    # makefile-specific -arg wrappers into ordinary rocq compile arguments.
    options, sources = [], []
    for line in (code / "_CoqProject").read_text(encoding="utf-8").splitlines():
        tokens = shlex.split(line, comments=True)
        if not tokens:
            continue
        if len(tokens) == 1 and tokens[0].endswith(".v"):
            sources.append(tokens[0])
        elif any(t.endswith(".v") for t in tokens):
            raise ValueError("Expected one source per _CoqProject line")
        else:
            options.extend(t for t in tokens if t != "-arg")
    if not sources or len(set(sources)) != len(sources):
        raise ValueError("Empty or duplicate source manifest")
    for src in sources:
        if not (code / src).is_file():
            raise FileNotFoundError(code / src)

    with log_path.open("w", encoding="utf-8") as log, csv_path.open("w", newline="", encoding="utf-8") as timings:
        def report(message):
            print(message, flush=True)
            log.write(message + "\n")
            log.flush()

        report(f"UTC started: {datetime.now(timezone.utc).isoformat()}")
        report(f"Platform: {platform.platform()}")
        version = subprocess.run([exe, "--version"], capture_output=True,
                                 text=True, errors="replace")
        report((version.stdout + version.stderr).strip())
        if version.returncode:
            report("FAILED: could not determine Rocq version")
            return 1
        try:
            import resource
            report(f"Stack limits (soft, hard): {resource.getrlimit(resource.RLIMIT_STACK)}")
        except (ImportError, AttributeError, OSError):
            report("Stack limit unavailable on this platform; no stack setting changed.")
        report("No stack-size adjustment requested.")
        report(f"Source manifest ({len(sources)} files):\n" + "\n".join(sources))

        # Avoid stale compiled dependencies and preserve every .v source.
        removed = 0
        for path in code.rglob("*"):
            if path.is_file() and (path.suffix in {".vo", ".vos", ".vok", ".glob", ".aux"}
                    or path.name in {".lia.cache", ".nia.cache"}):
                path.unlink()
                removed += 1
        for name in ("Makefile", "Makefile.conf"):
            # Do not need a generated makefile for this build.
            if (code / name).exists():
                report(f"Existing {name} not used.")
        report(f"Clean: removed {removed} generated compiler files.")

        writer = csv.writer(timings)
        writer.writerow(["file", "elapsed_seconds", "returncode",
                         "assumption_checks_expected", "closed_assumption_checks"])
        total_expected = total_closed = 0
        start = time.perf_counter()
        for src in sources:
            names = re.findall(r"(?m)^\s*Print Assumptions\s+([\w.]+)\s*\.",
                               (code / src).read_text(encoding="utf-8"))
            report(f"\n=== {src} ===")
            if names:
                report("Assumption checks (source order): " + ", ".join(names))
            t = time.perf_counter()
            p = subprocess.run([exe, "compile", *options, src], cwd=code,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                               text=True, errors="replace")
            elapsed = time.perf_counter() - t
            report(p.stdout.rstrip())
            closed = p.stdout.count("Closed under the global context")
            writer.writerow([src, f"{elapsed:.6f}", p.returncode, len(names), closed])
            timings.flush()
            total_expected += len(names); total_closed += closed
            if p.returncode or closed != len(names):
                report(f"FAILED: {src}; return code {p.returncode}; "
                       f"closed checks {closed}/{len(names)}. "
                       "Send the log and CSV for diagnosis.")
                return 1
        report(f"PASS: {len(sources)}/{len(sources)} source files compiled; "
               f"{total_closed}/{total_expected} assumption checks closed; "
               f"wall time {time.perf_counter()-start:.3f} s.")
        report(f"Evidence: {log_path.name}, {csv_path.name}")
    return 0

if __name__ == "__main__":
    sys.exit(main())
