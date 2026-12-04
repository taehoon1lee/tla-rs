#!/usr/bin/env bash
set -euo pipefail

BIN="${1:?usage: pgo_train.sh <path-to-tlc-rs>}"
DIR="$(cd "$(dirname "$0")/pgo_train" && pwd)"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

"$BIN" sany -error-codes "$DIR/TrainSafety.tla" > /dev/null
"$BIN" sany -error-codes "$DIR/TrainLive.tla" > /dev/null
"$BIN" tlc -workers 1 -noGenerateSpecTE -metadir "$WORK/s1" -config "$DIR/TrainSafety.cfg" "$DIR/TrainSafety.tla" > /dev/null
"$BIN" tlc -workers 4 -noGenerateSpecTE -metadir "$WORK/s4" -config "$DIR/TrainSafety.cfg" "$DIR/TrainSafety.tla" > /dev/null
"$BIN" tlc -workers 1 -lncheck final -noGenerateSpecTE -metadir "$WORK/l1" -config "$DIR/TrainLive.cfg" "$DIR/TrainLive.tla" > /dev/null
