#!/usr/bin/env bash
# Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
set -euo pipefail
cd "$(dirname "$0")"
mode=${1:-certificate}
case "$mode" in
  certificate)
    python3 -B generate_blocks.py
    lake build LongCertificate
    targets=(dp_exact six_exact long_results)
    ;;
  stronger-c)
    lake build +AuditCE
    targets=(stronger_c)
    ;;
  analytical|analytical-export)
    lake build LongAnalytical
    targets=(analytical)
    ;;
  *)
    echo "Usage: bash verify.sh [certificate|analytical|analytical-export|stronger-c]" >&2
    exit 2
    ;;
esac
extra=(Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)
for setname in "${targets[@]}"; do
  input="$PWD/replay/$setname"
  output="$PWD/.recheck/$setname"
  mkdir -p "$output"
  cp "$input/config.json" "$output/"
  mapfile -t roots < <(python3 -c 'import json,sys; print(*json.load(open(sys.argv[1]))["theorem_names"],sep="\n")' "$input/config.json")
  for m in Challenge Solution; do
    if [[ "$setname" == analytical && "$m" == Solution ]]; then
      lake env leanexport LiteratureChecked -- "${roots[@]}" "${extra[@]}" > "$output/$m.ndjson"
    else
      lake env lean -j2 -R "$input" -o "$output/$m.olean" "$input/$m.lean" > "$output/$m.log" 2>&1 || {
        tail -40 "$output/$m.log" >&2
        exit 1
      }
      lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec leanexport "$@"' -- "$output" "$m" -- "${roots[@]}" "${extra[@]}" > "$output/$m.ndjson"
    fi
  done
  if [[ "$mode" == analytical-export ]]; then
    (cd "$output" && sha256sum --check "$input/exports.sha256")
    python3 -B "$input/inspect_export.py" "$output/Solution.ndjson"
    echo "Both exports match the historical run. No kernel replay requested."
    exit 0
  fi
  lake check --paranoid --from-export "$output/Solution.ndjson" --json > "$output/check.json"
  lake comparator --paranoid --config "$output/config.json" --challenge-from-export "$output/Challenge.ndjson" --solution-from-export "$output/Solution.ndjson" --json > "$output/comparison.json"
  python3 -B - "$output" <<'PY'
import sys
from pathlib import Path
from audit import verify_report
for name in ['check.json','comparison.json']:
    verify_report(Path(sys.argv[1])/name)
print('Accepted', Path(sys.argv[1]).name)
PY
done
