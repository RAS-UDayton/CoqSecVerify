#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

if ! command -v rocq >/dev/null 2>&1; then
  candidates=()
  if [[ -n "${ROCQ_BIN:-}" ]]; then
    candidates+=("$ROCQ_BIN")
  fi
  for root in /c /d /e /opt /usr/local "$HOME"; do
    [[ -d "$root" ]] || continue
    for dir in "$root"/Rocq-Platform* "$root"/Coq-Platform* "$root"/rocq-platform* "$root"/coq-platform*; do
      if [[ -d "$dir/bin" ]]; then
        candidates+=("$dir/bin")
      fi
    done
  done
  for bin_dir in "${candidates[@]}"; do
    if [[ -x "$bin_dir/rocq.exe" || -x "$bin_dir/rocq" ]]; then
      export PATH="$bin_dir:$PATH"
      install_root="$(dirname "$bin_dir")"
      if [[ -d "$install_root/lib/coq" ]]; then
        export ROCQLIB="$install_root/lib/coq"
        export COQLIB="$install_root/lib/coq"
      fi
      break
    fi
  done
fi

if ! command -v rocq >/dev/null 2>&1; then
  echo "rocq not found on PATH. Install Rocq, add its bin folder to PATH, or set ROCQ_BIN=/path/to/bin." >&2
  exit 1
fi

if [[ ! -f _CoqProject ]]; then
  echo "_CoqProject not found in $(pwd)" >&2
  exit 1
fi

args=()
sources=()

while IFS= read -r line || [[ -n "$line" ]]; do
  line="${line%%#*}"
  line="$(echo "$line" | sed -e 's/^[[:space:]]*//' -e 's/[[:space:]]*$//')"
  [[ -z "$line" ]] && continue

  if [[ "$line" == *.v ]]; then
    sources+=("$line")
  else
    read -ra parts <<< "$line"
    for part in "${parts[@]}"; do
      if [[ "$part" != "-arg" ]]; then
        args+=("$part")
      fi
    done
  fi
done < _CoqProject

for src in "${sources[@]}"; do
  if [[ ! -f "$src" ]]; then
    echo "Listed source file not found: $src" >&2
    exit 1
  fi
  echo "Compiling $src..."
  rocq compile "${args[@]}" "$src"
done