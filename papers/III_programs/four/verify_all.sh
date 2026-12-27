#!/bin/sh
# both programs for Lemma 7.8 and the controls; ends with ALL PASS
cd "$(dirname "$0")" || exit 1
PY=${PYTHON:-python3}
"$PY" -B check_cells.py && "$PY" -B check_cells.py controls && "$PY" -B second_check/cells_check.py || { echo "NOT ALL PASS"; exit 1; }
echo "ALL PASS"
