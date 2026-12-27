#!/bin/bash
# Theorem 3.3 (ii), large p: alternatives (A) and (B) only.  Each range is followed by the tail p >= upper end.
cd "$(dirname "$0")"
PY=${PYTHON:-python3}
echo "### ranges"
"$PY" adm_ab.py 4 25/4 20 1/60 1/8;  "$PY" adm_ab.py 5 9 30 1/50 1/8;  "$PY" adm_ab.py 6 12 40 1/40 1/8
"$PY" adm_ab.py 7 29/2 50 1/60 1/8;  "$PY" adm_ab.py 8 17 60 1/100 1/8
echo "### slightly smaller p, small eta"
"$PY" adm_ab.py 4 121/20 7 1/5000 1/64;  "$PY" adm_ab.py 5 173/20 10 1/5000 1/64; "$PY" adm_ab.py 6 113/10 13 1/5000 1/64
"$PY" adm_ab.py 7 14 15 1/5000 1/64;     "$PY" adm_ab.py 8 333/20 18 1/5000 1/64
echo "### negative controls: must FAIL"
"$PY" adm_ab.py 4 6 7 1/1000000 1/64; "$PY" adm_ab.py 8 83/5 18 1/1000000 1/64
