#!/bin/bash
# Theorem 3.3 (ii), the remaining p, down to the thresholds 3.89, 5.11, 6.62, 8.17, 9.73: alternatives (A), (B), (C), eta = 1/1000.
cd "$(dirname "$0")"
PY=${PYTHON:-python3}
echo "### ranges"
"$PY" adm_abc.py 4 389/100 4 1/1000 1/64;  "$PY" adm_abc.py 4 98/25 25/4 1/1000 1/16
"$PY" adm_abc.py 5 511/100 21/4 1/1000 1/64; "$PY" adm_abc.py 5 26/5 9 1/1000 1/16
"$PY" adm_abc.py 6 331/50 7 1/1000 1/64; "$PY" adm_abc.py 6 69/10 12 1/1000 1/16
"$PY" adm_abc.py 7 817/100 29/2 1/1000 1/16; "$PY" adm_abc.py 8 973/100 17 1/1000 1/16
echo "### negative controls: must FAIL"
"$PY" adm_abc.py 4 388/100 4 1/1000 1/64; "$PY" adm_abc.py 5 51/10 6 1/1000 1/64; "$PY" adm_abc.py 6 661/100 7 1/1000 1/64
