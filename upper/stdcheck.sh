#!/bin/bash
# Standard-checker pass: drat-trim (DRUP -> LRAT), then lrat-check and cake_lpr (verified CakeML checker) on the LRAT.
# Usage: bash stdcheck.sh base [proof]   (base = path without extension; proof defaults to base.cd19.drup)
b=$1; p=${2:-$b.cd19.drup}; T=${TOOLS:-$(cd "$(dirname "$0")/../tools" && pwd)}; L=${TMPDIR:-/tmp}/$(basename $b).$$.lrat
r1=$($T/drat-trim/drat-trim $b.cnf $p -L $L 2>&1 | tr '\r' '\n' | grep -E "^s " | head -1)
r2=$($T/drat-trim/lrat-check $b.cnf $L 2>&1 | grep -E "VERIFIED|FAIL|rror" | head -1)
r3=$($T/cake_lpr/cake_lpr $b.cnf $L 2>&1 | grep -E "^s |rror" | head -1)
echo "$(basename $b) | drat-trim: $r1 | lrat-check: $r2 | cake_lpr: $r3"
rm -f $L
