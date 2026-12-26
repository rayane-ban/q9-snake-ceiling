#!/bin/bash
# Re-runs every check behind the bounds s(9) <= 239, 238, 237, 236 (edges).
# Needs: python3 (numpy, scipy, python-sat), node, xz, gcc/make/git (for tools/build_tools.sh).
# Usage: bash verify_all.sh [all|certs|lp|snakes]   (default: all). Logs go to logs/.
# WORK (default /tmp/q9work) holds one decompressed certificate at a time; the largest needs about 1 GB.
set -u
R="$(cd "$(dirname "$0")" && pwd)"; U=$R/upper; L=$R/logs; W=${WORK:-/tmp/q9work}; what=${1:-all}
export TOOLS=${TOOLS:-$R/tools}
mkdir -p $L $W
[ -x $TOOLS/drat-trim/drat-trim ] && [ -x $TOOLS/cake_lpr/cake_lpr ] || bash $R/tools/build_tools.sh

if [ $what = all ] || [ $what = lp ]; then
  echo "== Exact certificates (Farkas), independent JavaScript checker" | tee $L/lp.log
  cd $U/bounds
  node ../indep/check.js s241_239edges/farkas_239final.json s241_239edges/spec239.json | tee -a $L/lp.log
  node ../indep/check.js s240_238edges/farkas_238final.json s240_238edges/spec238.json | tee -a $L/lp.log
  node ../indep/check.js s239_237edges/farkas_239.json s239_237edges/spec.json | tee -a $L/lp.log
  node ../indep/check.js s238_236edges/farkas_238.json s238_236edges/spec.json | tee -a $L/lp.log
  echo "== Exact certificates rebuilt from scratch by farkas.py (exact integer re-check)" | tee -a $L/lp.log
  cd $U; export NOPURE=1 DROP="G1;G2;G4;G5;J2,6;J3,2;J3,9;J7,5;J8,3"
  for sr in 241:rules_final239.json 240:rules_min_240.json 239:rules_min_239.json 238:rules_min_238.json; do
    python3 farkas.py ${sr%%:*} ${sr#*:} 2>&1 | grep -E "CERTIFICATE" | tee -a $L/lp.log
  done
fi

if [ $what = all ] || [ $what = certs ]; then
  echo "== SAT proofs: cuts (cutcheck.py), drat-trim, lrat-check, cake_lpr" | tee $L/certs.log
  for d in lemmas star hostcap; do
    for c in $U/certs/$d/*.cnf.xz; do
      b=$(basename $c .cnf.xz); o=$W/$b
      xz -dc $c > $o.cnf
      for ext in cd19.drup g4.drup cuts.json; do [ -f $U/certs/$d/$b.$ext.xz ] && xz -dc $U/certs/$d/$b.$ext.xz > $o.$ext; done
      p=$o.cd19.drup; [ -f $p ] || p=$o.g4.drup
      cut="no cuts file"; [ -f $o.cuts.json ] && cut=$(python3 $U/cutcheck.py $o 2>&1 | tail -1)
      echo "$d | $(bash $U/stdcheck.sh $o $p) | cuts: $cut" | tee -a $L/certs.log
      rm -f $o.*
    done
  done
  echo "lines with a failure (should be none):" | tee -a $L/certs.log
  grep -v -E "s VERIFIED.*VERIFIED.*s VERIFIED.*(sound and present|no cuts file)" $L/certs.log | grep "^[lsh][a-z]* |" | tee -a $L/certs.log
fi

if [ $what = all ] || [ $what = snakes ]; then
  echo "== Every rule against 224,025 real snakes" | tee $L/snakes.log
  S=$W/snakes; mkdir -p $S; for f in $R/data/snakes/*.xz; do xz -dc $f > $S/$(basename $f .xz); done
  cd $U
  for d in s239_237edges s238_236edges; do
    python3 validate_host.py bounds/$d/spec.json $S/known191.txt $S/len186.txt $S/len187.txt $S/len188.txt $S/len189.txt $S/len190.txt $S/len191.txt 2>&1 | tail -1 | sed "s/^/$d: /" | tee -a $L/snakes.log
  done
fi
