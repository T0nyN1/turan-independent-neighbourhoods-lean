# Programs for `PowersFive/High/`

These Python programs found the certificates for `1.05 <= p <= 5.11` and wrote them as Lean files. They are not trusted: a mistake in them can only
produce a Lean file that does not compile. What is proved is what the kernel checks in `PowersFive/High/*.lean`.

Python 3 with numpy, scipy and mpmath. Some programs also use the files `gen5/low_*.py` and read two tables in `PowersFive/Easy/Defs.lean`.
All numbers `P0 P1` are `100 p`. A run writes to `PowersFive/High/`; set the environment variable `HIGH_OUT` to write to another folder.

## 1. From the saved data to the Lean files

The data are in `cells/` (`p >= 1.40`), `band/` (around the maximiser, `p <= 1.40`) and `low/` (cells in the format of `PowersFive/Low/Cell.lean`).
Run these commands in this folder. The order matters only for Lean, not for Python.

```sh
python horner_proof.py                                             # Horner.lean
for s in cells/*.json; do s=$(basename $s .json); python emit.py ${s%_*} ${s#*_}; done      # Strip140.lean ... Strip450.lean
python main_lean.py                                                # Main.lean
python emit5.py far 110 115 115 120 120 125 125 130 130 135 135 140                         # Far110.lean ... Far135.lean
python emit5.py strip 110 111 111 112 112 113 113 114 114 115 115 116 116 117 117 118 118 119 119 120 120 122 122 123 \
  123 124 124 125 125 127 127 129 129 130 130 132 132 134 134 135 135 137 137 139 139 140   # Strip110.lean ... Strip139.lean
python mkdown.py 125 PowersFive.High.Down all140 125 127 129 130 132 134 135 137 139        # Down125.lean
python mkdown.py 110 PowersFive.High.Down125 all125 110 111 112 113 114 115 116 117 118 119 120 122 123 124               # Down110.lean
python emit5.py band 105 106 106 107 107 108 108 109 109 110       # Band105.lean ... Band109.lean
```

This takes less than a minute.

Source files, not written by these programs: `Bits`, `Box`, `Cell`, `Cert`, `Dom`, `End`, `Fin`, `Join`, `Leaf`, `Mix`, `Pack`, `Power`, `Row`, `Sharp`,
`Target`, `Two`, `Down` and `BandB`.

## 2. How the data were found

These programs solve linear programs in floating point, round the solution and accept a leaf only after a check with integers. They continue from the
saved files and skip what is finished, so delete a data file first to compute it again. A repeated run
can give other certificates, so the Lean files are then not the same byte for byte; for example `strip.py 450 511` gave 13 leaves instead of 12, and Lean
accepted them too. A linear program that takes more than 40 seconds counts as failed (`piece.py`), because the solver can loop.

| Program | Result |
|---|---|
| `strip.py P0 P1 [seconds]` | all cells of a strip with `P0 >= 140`, in `cells/`; repeat it until it prints `DONE` |
| `audit.py P0_P1` | second check of such a strip: no gaps, all boxes and integers again |
| `lowfar.py q0 q1 [L or R]` | cells far from the maximiser, in `low/`; `q0 = 10 (P0 - 100)`, `q1 = 10 (P1 - 100) + 1` |
| `near.py P0 P1` | cells between these and the band, in `low/` |
| `band.py P0 P1` | cells around the maximiser with equality, in `band/`; `audit4.py` checks each one again |

The other files are modules: `plan4` (strips and their ends), `lowrun`, `lowgen` (cells in the format of part Low), `gen`, `gen2`, `gen4` (leaves and trees),
`exact` (the check with integers), `piece`, `marg`, `mtree`, `bern`, `tree`, `tz`, `eleaf`, `cap1`, `core`, `lp5`, `boot` (linear programs and bounds on boxes),
`leancell` (Lean text of one cell), `paths` (folders).
