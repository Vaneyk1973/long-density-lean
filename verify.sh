#!/usr/bin/env bash
# Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
set -euo pipefail
cd "$(dirname "$0")"
python3 -B generate_blocks.py
lake build LongCertificate
extra=(Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)
for setname in dp_exact six_exact long_results; do
  input="$PWD/replay/$setname"
  output="$PWD/.recheck/$setname"
  mkdir -p "$output"
  cp "$input/config.json" "$output/"
  mapfile -t roots < <(python3 -c 'import json,sys; print(*json.load(open(sys.argv[1]))["theorem_names"],sep="\n")' "$input/config.json")
  for m in Challenge Solution; do
    lake env lean -j2 -R "$input" -o "$output/$m.olean" "$input/$m.lean" > "$output/$m.log"
    lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec leanexport "$@"' -- "$output" "$m" -- "${roots[@]}" "${extra[@]}" > "$output/$m.ndjson"
  done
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
