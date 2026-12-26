#!/bin/bash
# Builds the two outside proof checkers at the exact commits used for the checks in this repository.
#   drat-trim / lrat-check (Marijn Heule):    commit 2e3b2dc0ecf938addbd779d42877b6ed69d9a985
#   cake_lpr (Tan, Heule, Myreen; verified in CakeML): commit 2f20b1486c7c22d9e78417c6e956004b3f0bf1f2
# Usage: bash tools/build_tools.sh   (puts them in tools/drat-trim and tools/cake_lpr)
set -e
cd "$(dirname "$0")"
[ -d drat-trim ] || git clone https://github.com/marijnheule/drat-trim.git
git -C drat-trim checkout -q 2e3b2dc0ecf938addbd779d42877b6ed69d9a985
make -C drat-trim drat-trim lrat-check
[ -d cake_lpr ] || git clone https://github.com/tanyongkiam/cake_lpr.git
git -C cake_lpr checkout -q 2f20b1486c7c22d9e78417c6e956004b3f0bf1f2
make -C cake_lpr cake_lpr
echo "tools built in $(pwd)"
