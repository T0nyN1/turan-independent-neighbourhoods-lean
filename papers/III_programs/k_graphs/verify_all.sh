#!/bin/sh
# all programs of this folder and of second_check/, one after the other (about one and a half minutes); ends with ALL PASS
cd "$(dirname "$0")" || exit 1
PY=${PYTHON:-python3}; export PYTHON="$PY"; bad=0
TMP=$(mktemp -d); trap 'rm -rf "$TMP"' EXIT
run() {   # run "text expected in the output" command...
  want=$1; shift; echo "== $*"
  if "$@" > "$TMP/out" 2>&1; then st=0; else st=1; fi
  tail -2 "$TMP/out"
  if [ $st -ne 0 ] || ! grep -qF -- "$want" "$TMP/out"; then echo "FAILED"; bad=1; fi
}
count() {  # count n "text": the last output contains exactly n lines with the text
  c=$(grep -cF -- "$2" "$TMP/out"); if [ "$c" -ne "$1" ]; then echo "FAILED: $c lines with $2, expected $1"; bad=1; fi
}
run "PASS" "$PY" -B check_adm.py; count 1 "PASS"
run "CERTIFIED TAIL" sh run_adm_ab.sh; count 10 "all real p in"; count 20 "CERTIFIED"; count 2 "FAIL (A)"
run "CERTIFIED" sh run_adm_abc.sh; count 8 "CERTIFIED"; count 3 "FAIL (A)/(C)"
run "CERTIFIED FAILURE" "$PY" -B adm_limits.py; count 10 "CERTIFIED FAILURE"
run "PASS" "$PY" -B hinge4.py
run "FAIL (as it must)" "$PY" -B hinge4.py controls
run "PASS" "$PY" -B hinge4_bernstein.py
run "ALL CERTIFIED" "$PY" -B small_exponents.py; count 0 "NOT "
run "rho^2 > 1/2: True" "$PY" -B four_parts_k15.py
run "contiguous: True" "$PY" -B exponent_k6.py; count 2 "CERTIFIED part"
cd second_check || exit 1
run "mu_15^2 = 0.5041666616571825  >1/2: True" "$PY" -B small_exponents_check.py
run "uniform margin >= 0.004" "$PY" -B exponent_k6_check.py
run "KR checks passed" "$PY" -B brute_kr.py
if [ $bad = 0 ]; then echo "ALL PASS"; else echo "NOT ALL PASS"; exit 1; fi
