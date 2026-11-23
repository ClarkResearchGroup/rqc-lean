#!/bin/bash
# Elaborate a Lean file (e.g. a scratch file) without lake and without writing an olean.
# usage: scripts/leancheck.sh <file.lean>     (lake 5.0.0-src crashes with SIGTRAP on macOS 27)
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
LP=$(ls -d $PWD/.lake/packages/*/.lake/build/lib/lean | tr '\n' ':')$PWD/.lake/build/lib/lean
LEAN_PATH=$LP lean "$@"
