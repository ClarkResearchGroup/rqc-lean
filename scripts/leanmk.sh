#!/bin/bash
# Compile one module to .lake/build/lib/lean without lake (lake 5.0.0-src crashes with SIGTRAP on macOS 27).
# usage: scripts/leanmk.sh <path/to/File.lean> [srcDir]   e.g. scripts/leanmk.sh SecondMoment/StrongDesign/Statement.lean SecondMoment
# Dependencies must already be compiled (run this in import order). Without srcDir the root is the repo.
set -e
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
SRC="$1"; ROOT="${2:-.}"
REL="${SRC#$ROOT/}"; REL="${REL%.lean}"
OUT=.lake/build/lib/lean/$REL
mkdir -p "$(dirname "$OUT")"
LP=$(ls -d $PWD/.lake/packages/*/.lake/build/lib/lean | tr '\n' ':')$PWD/.lake/build/lib/lean
LEAN_PATH=$LP lean -R "$ROOT" -o "$OUT.olean" -i "$OUT.ilean" "$SRC"
