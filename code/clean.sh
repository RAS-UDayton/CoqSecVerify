#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

if [[ -f Makefile ]] && command -v make >/dev/null 2>&1; then
  make clean
fi

rm -f Makefile Makefile.conf
find . -type f \( -name "*.vo" -o -name "*.vos" -o -name "*.vok" -o -name "*.aux" -o -name "*.glob" -o -name ".lia.cache" \) -delete

echo "Clean complete."