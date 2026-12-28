# Ancillary files for "Powers of codegrees in hypergraphs with independent neighbourhoods" (Yi Ni, Yuhao Guo and Shuang Liang)

This directory contains the programs for the computer-assisted parts of the paper.

For every computer-assisted statement there is a *main program*, on which the proof relies, and at least one other program that verifies the same statement. The other programs are in the folders `second_check/` or are named in the tables; they do not use code of the main program.

For Lemma 7.8 the data are the numbers of Table 3, which are repeated in `four/cells.json`. For the other statements the programs find a suitable subdivision themselves.

Requirements: Python 3.9 or later. The two main programs on which the results for k = 4 depend, `four/check_cells.py` and `k_graphs/hinge4.py`, use rational arithmetic; `four/check_cells.py` needs only the standard library. The programs in `k_graphs` need `mpmath`, `sympy` (`hinge4.py`, `hinge4_bernstein.py`) and `scipy` (some of the search programs).

The scripts can be started from any directory. The variable `PYTHON` (default `python3`) selects the interpreter. A script returns an error status if anything fails.

## k = 4

| Statement | Main program | Second program | Data |
|---|---|---|---|
| Lemma 7.8, and with it Proposition 7.5 | `four/check_cells.py` | `four/second_check/cells_check.py` | `four/cells.json` (Table 3) |
| Lemma 6.4 | `k_graphs/hinge4.py` | `k_graphs/hinge4_bernstein.py` | none |

Theorems 7.1, 8.6 and 8.1 depend on these two lemmas and on no other computation.

| Command | Last line | Time |
|---|---|---|
| `sh four/verify_all.sh` (both programs for Lemma 7.8 and the controls) | `ALL PASS` | a few seconds |
| `python3 four/check_cells.py` | `PASS`, after the smallest coefficients for each of the 24 rectangles | 1 s |
| `python3 four/check_cells.py controls` | altered data; every line must end with `FAILS, as it must` | 1 s |

## General k

| Statement | Programs | Role |
|---|---|---|
| Theorem 3.3 (ii) | `k_graphs/check_adm.py`; `k_graphs/run_adm_ab.sh` and `k_graphs/run_adm_abc.sh` (`adm_ab.py`, `adm_abc.py`) | needed for the proof; main programs before the semicolon, second programs after it |
| end of the proof of Theorem 3.3 (the lower ends in (ii) cannot be lowered much) | `k_graphs/adm_limits.py` | remark |
| Lemma 5.2 (small cases) | `k_graphs/second_check/brute_kr.py` | check by brute force |
| Proposition 5.3, all statements except p = k/6 for k >= 13 | `k_graphs/small_exponents.py`, `k_graphs/four_parts_k15.py`; `k_graphs/second_check/small_exponents_check.py` | needed for the proof; main programs before the semicolon, second programs after it |
| Proposition 5.3, p = k/6 for k >= 13 | `k_graphs/exponent_k6.py`; `k_graphs/second_check/exponent_k6_check.py` | needed for the proof; main programs before the semicolon, second programs after it |
| Lemma 6.4 | `k_graphs/hinge4.py`; `k_graphs/hinge4_bernstein.py` | needed for the proof; main programs before the semicolon, second programs after it |
| Remark 6.6 | `k_graphs/hinge4.py controls` | remark |

All programs of the folder are run by `sh k_graphs/verify_all.sh` (last line `ALL PASS`, 80 s), except for `check_adm.py controls`. The single commands, to be started in the folder of the program:

| Command | Expected end of the output |
|---|---|
| `python3 check_adm.py` | `PASS` |
| `python3 check_adm.py controls` | comparison with 70-digit arithmetic, and exponents just below the lower ends in (ii), for which the failure of the three conditions is certified (1.5 min) |
| `bash run_adm_ab.sh`, `bash run_adm_abc.sh` | `CERTIFIED` for every range; the last lines are negative controls and must begin with `FAIL` |
| `python3 adm_limits.py` | ten lines `CERTIFIED FAILURE` |
| `python3 hinge4.py` | `PASS`, with 2008 boxes in the final subdivision |
| `python3 hinge4.py controls` | both polynomials are negative at the point of Remark 6.6; the test fails, as it must |
| `python3 hinge4_bernstein.py` | `PASS`: the lemma is proved with 11 boxes, the altered inequality fails |
| `python3 small_exponents.py`, `python3 four_parts_k15.py` | `ALL CERTIFIED`; `rho^2 > 1/2: True` |
| `python3 exponent_k6.py` | `CERTIFIED` for part 1 and part 2 |
| `python3 small_exponents_check.py`, `python3 exponent_k6_check.py` (in `k_graphs/second_check`) | `mu_15^2 ... >1/2: True`; the margins of the chosen constructions and the uniform margin are positive |

## What the output of the programs means

- `four/check_cells.py`: for every rectangle the smallest coefficient c_ijk of the polynomials of Lemma 7.8 that belong to (I) and (II) of Proposition 7.5, to h, and to (III). For (III) the smallest coefficient is 0.
- `check_adm.py` uses only the standard library. The two programs `hinge4*.py` use rational arithmetic. The other programs in `k_graphs` were written independently of `check_adm.py` and use the interval arithmetic of `mpmath`; `ivlib.py` contains the common functions. `float_explore.py` and `adm_abc_float.py` only choose points in floating-point arithmetic. The programs in `k_graphs/second_check` were written from the text of Section 5; `lib.py` contains their common functions.

`SHA256SUMS` contains the checksums. Times are for a laptop with an Apple M1 Max processor, Python 3.11.
