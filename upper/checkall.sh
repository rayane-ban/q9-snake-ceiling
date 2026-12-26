#!/bin/bash
# Standard checks for every lemma / star certificate listed on stdin (one base path per line).
cd "$(dirname "$0")"
while read -r b; do
  p=$b.cd19.drup; [ -f $p ] || p=$b.g4.drup
  c=$(python3 cutcheck.py $b 2>&1 | tail -1)
  echo "$(bash stdcheck.sh $b $p) | cuts: $c"
done
