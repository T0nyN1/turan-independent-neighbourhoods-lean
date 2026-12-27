# Programs for `PowersFive`

These programs find the certificates and write the generated Lean files. They are not trusted: Lean's kernel checks every certificate. Python 3 with numpy, scipy and mpmath.
Run them in the main folder of the Lean project unless something else is said.

| Program | Lean files |
|---|---|
| `easy_table.py` | the tables in `PowersFive/Easy/` (writes `lo.txt`, `hi.txt`, `lo_wit.txt`, `hi_wit.txt`) |
| `low_const.py`, `low_check.py` (run in `gen5/`) | `PowersFive/Low/Const.lean`, `PowersFive/Low/Check.lean` |
| `low_plan.py` (search), then `low_emit.py` | `PowersFive/Low/Q0L_*.lean`, `Q0R_0.lean`, `L*.lean`, `R*.lean` |
| `corner_files.py`, data in `corner/` | `PowersFive/Low/Corner/R1.lean` to `R6.lean` |
| `band_files.py a2 a3 a4 b2 b3 b4 m2 m3 m4`, data in `band/` | `PowersFive/Low/Band/A2.lean` to `M4.lean` |
| `band_outer.py` | `PowersFive/Low/Band/Outer.lean` |
| `high/` (see `high/README.md`) | `PowersFive/High/` |

`low_corner.py` finds the corner data and `band/fb.py` the band data by linear programming; `low_cell.py`, `low_q0.py`, `low_bern.py`, `low_leafx.py`, `low_exact.py`, `low_ev.py` are used by the others.

The cells found by `low_plan.py` depend on time limits, and `band_files.py` may choose slightly different constants (`par`, sizes of the boxes) than in the present files. A new run can therefore
give different certificates; they have to be compiled again.
