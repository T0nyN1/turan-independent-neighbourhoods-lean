# Turán problems for hypergraphs with independent neighbourhoods in Lean 4

This repository contains Lean proofs of the main theorems of the preprint

> Yi Ni, *Codegree powers in hypergraphs with independent neighbourhoods*, version 3, Zenodo, https://doi.org/10.5281/zenodo.25667475

A k-graph has independent neighbourhoods if no edge lies inside the neighbourhood of a set of k − 1 vertices. An odd k-graph consists of all k-sets that
meet a fixed set in an odd number of vertices, less than k. The sum of the p-th powers of the codegrees is denoted by S_p. The main results are:

- For k ≥ 3, odd k-graphs asymptotically maximise S_p for every real p ≥ 1 if and only if k ≤ 5 (`PowersFive.final_classification`).
- For k = 4 and k = 5, every real p ≥ 1 and all large n, only odd k-graphs attain the maximum of S_p (`Powers.final_fourExact`, `PowersFive.final_fiveExact`).
- For k = 5 the Turán density is 40/81, and for large n the maximum number of edges is known exactly (`Turan5.densityLimit`, `Turan5.exactMaximumFull`).
- For k = 3 the upper bound of Theorem 1.5 holds for every n ≥ 2 and all convex nondecreasing functions φ of the codegrees with φ(0) = 0 (`Three.convexBound`). If φ is strictly convex, then for large n only odd 3-graphs attain the maximum (`Three.exactMaximum`).

All theorems listed below are proved without further assumptions. They depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
Lean 4.36.0, Mathlib v4.36.0.

## Contents

| Folder | Content |
|---|---|
| `Turan5/` | number of edges of 5-graphs (p = 1) |
| `Three/` | convex functions of the codegrees of 3-graphs |
| `Powers/` | power sums of codegrees in k-graphs, and 4-graphs for all p ≥ 1 |
| `PowersFive/` | power sums of codegrees in 5-graphs for all p ≥ 1 |
| `verify/` | lists of axioms, and the check with a second kernel |
| `gen/`, `gen3/`, `gen4/`, `gen5/` | Python programs that wrote the generated Lean files and, except for the certificates in `certificates/`, also found the certificates |
| `certificates/` | certificate files of the preprint that `gen/` and `gen3/` read |
| `papers/` | the four papers that developed from the preprint (PDF files; preprints, not peer-reviewed), and the programs of paper III |

To know what is proved it is enough to read the definitions and statements. `PowersFive` also uses the definitions of `Powers`.

| Library | Definitions and statements | Main theorems |
|---|---|---|
| `Turan5` | `Turan5/Defs.lean`, `Stable.lean`, `Full.lean` | `Turan5/Main.lean`; also `Density.lean`, `Local.lean`, `Exact.lean` |
| `Three` | `Three/Defs.lean`, `Steps.lean` | `Three/Main.lean`, `Bounds.lean`, `Sizes.lean`; also `Dens.lean`, `Exact.lean`, `Sizes/` |
| `Powers` | `Powers/Defs.lean`, `Base.lean` (`typ`), `More.lean`, `Steps.lean`, `LocalFull.lean` | `Powers/FinalK.lean`, `FinalFour.lean` |
| `PowersFive` | `PowersFive/Defs.lean`, `Steps.lean`, `More.lean` | `PowersFive/Final.lean` |

## Theorems

The second column gives the numbers in version 3 of the preprint. The third column gives the numbers in the four papers I to IV
in the folder `papers/`, which developed from the preprint. A dash means that the statement is not in version 3.

The comments in the Lean files also use the numbers of papers I to IV. For paper III they refer to the version before its Sections 7 and 8 were revised:
Lemma 8.12, Theorem 8.13, Corollary 8.14, Proposition 8.15 and Corollary 8.16 in the comments are now Lemma 8.10, Theorem 8.11, Corollary 8.12,
Proposition 8.13 and Corollary 8.14, and (7.1) is now the case p = 1 of Theorem 7.1. The table below has the new numbers.

### 5-graphs, p = 1: `Turan5`

| Lean name (`Turan5.…`) | Version 3 | Paper I |
|---|---|---|
| `densityBound`, `densityLimit` | Theorems 1.3 and 13.1 | Theorem 1.1 |
| `exactMaximumFull` | Theorem 1.4 | Theorem 1.2 |
| `stability` | Theorem 19.1 | Theorem 4.1 |
| `linearStability` | Theorem 19.2 | Theorem 4.2 |
| `localComparison` | Theorem 17.3 for p = 1, without its last sentence (see `PowersFive.final_localFive`) | Theorem 4.3 |
| `optimalSplit` | Lemma 19.7 | Lemma 4.8 |

### 3-graphs: `Three`

| Lean name (`Three.…`) | Version 3 | Paper II |
|---|---|---|
| `convexBound`, `sharp` | Theorem 1.5 | Theorem 1.1 |
| `fixedCodegree` | Theorem 1.6 | Theorem 1.2 |
| `exactMaximum`, `exactPowers`, `sumOdd` | Theorem 1.7; Theorem 1.2 for k = 3 and p > 1 | Theorem 1.3 |
| `exactSquares` | Theorem 5.1 | Theorem 6.1 |
| `weighted` | Theorem 2.1 | Theorem 2.1 |
| `density` | Lemma 2.3, the density theorem of Füredi, Pikhurko and Simonovits, with a new proof by a certificate | Lemma 2.3 |
| `stability` | Theorem 4.1 | Theorem 4.1 |
| `splitUnique`, `splitMonotone`, `sizes` | – | Lemmas 5.1, 5.2, Theorem 5.3 |
| `ties` | Proposition 5.2 | Proposition 6.2 |

### k-graphs and 4-graphs: `Powers`

| Lean name (`Powers.…`) | Version 3 | Paper III |
|---|---|---|
| `final_thresholdUpper`, `final_thresholdLower`, `final_notOptimal` | Theorem 1.8 | Theorem 1.1 |
| `final_fourBound`, `final_fourExact` | Theorems 1.1 and 1.2 for k = 4, Theorems 11.1 and 21.1 | Theorem 1.2, Theorems 7.1 and 8.1 |
| `final_oddValue`, `final_mainIneq` | (6.5), two inequalities of Proposition 6.7 | (2.5), Proposition 2.7 |
| `final_admHand`, `final_admSmall` | Theorem 7.3 | Theorem 3.3 |
| `final_largeExponents` | Theorem 8.1 | Theorem 4.1 |
| `final_bound`, `final_bound_sharp`, `final_stab`, `final_exact` | Theorems 8.2, 8.3, 8.4 | Theorems 4.2, 4.3, 4.5 |
| `final_count` | – | Remark 4.4 |
| `final_notOptimalLinear` | Theorem 9.1, Proposition 9.3 | Theorem 5.1, Proposition 5.3 |
| `final_hinge`, `final_convexFour`, `final_powersFour` | Proposition 10.1, Theorem 10.2 | Proposition 6.1, Theorem 6.2 |
| `final_edgeDensity` | (11.1), the density theorem of Füredi, Mubayi and Pikhurko, with a short direct proof | Theorem 7.1 for p = 1 |
| `final_splitFour`, `final_lam_gt` | Lemma 21.2; that α_p is analytic with positive derivative for p > 1 is not in version 3 | Lemmas 8.2 and 8.10 |
| `final_localFour`, `final_stableFour`, `final_stableLinear` | Theorems 21.3 and 21.6 | Theorems 8.3 and 8.6 |
| `final_sizes`, `final_sizes_consecutive`, `final_uniqueFour` | – | Theorem 8.11, Corollary 8.12 |
| `final_squaresOdd`, `final_squaresFour` | Proposition 16.2, exact value for p = 2 in Theorem 16.1 | Proposition 8.13, Corollary 8.14 |

### 5-graphs, all p ≥ 1: `PowersFive`

In Lean `F 5 p` is F_{5,p} and `lam 5 p` is λ_{5,p}. The comments also use F_p = 24 F_{5,p} and L(p) = 24 λ_{5,p}, as the preprint does.

| Lean name (`PowersFive.…`) | Version 3 | Paper IV |
|---|---|---|
| `final_fiveBound`, `final_bound`, `final_fiveBest` | Theorem 1.1 for k = 5, Theorems 12.1 and 14.1 | Theorem 1.1, Theorems 3.1 and 6.1 |
| `final_fiveExact` | Theorem 1.2 for k = 5, second part of Theorem 20.2, Corollary 18.3 | Theorem 1.2, Theorem 7.2, Corollary 4.3 |
| `final_classification` | Theorem 1.1 | Theorem 1.3 |
| `final_splitFive`, `final_splitFiveFull` | Lemma 17.1 | Lemma 2.3 |
| `final_grid`, `final_sizesFive`, `final_sizesExpansion` | (17.2), first equality for parts with at least three vertices; Lemma 17.2 | (2.5), Lemma 2.4 |
| `final_localFive` | Theorem 17.3 | Theorem 2.5 |
| `final_stableFive` | Theorems 19.1 and 20.1, first part of Theorem 20.2 | Theorems 2.6 and 7.1, Theorem 7.2 |
| `final_stableRate` | no counterpart: stability with a rate for every largest neighbourhood, for P₀ ≤ p ≤ 5.11, P₀ > 1 | – |
| `final_uniqueFive` | – | Corollary 7.3 |

## Proofs that differ from the preprint

The main differences are:

- 4-graphs, 1 ≤ p ≤ 3.89 and n/2 ≤ D ≤ 0.722 n, where D is the largest codegree (`Powers.rangeFour`): the box certificates of Section 11 are replaced by an
  argument with equal contributions over a neighbourhood and small polynomial certificates. Paper III now contains this argument, with other rectangles;
  for 1 ≤ p ≤ 1.6 the Lean proof uses other inequalities than paper III.
- 5-graphs, 1 < p ≤ 5.11: the Lean proof uses equal contributions, a largest neighbourhood A and one or two selected 4-sets for all these p; for small and large |A|/n a weighted count of the edges is enough. The linear
  programming certificates belong to boxes of (p, |A|/n) and of the position of the neighbourhood of the selected 4-set. The preprint starts from a largest
  neighbourhood only for p ≥ 1.58, with other certificates; for p < 1.58 it starts from an independent set of maximum weight.
- In both ranges stability is proved from the same new bounds.
- k-graphs, p₀(k) ≥ k/6 for k ≥ 13 (Theorem 9.1): other constructions, listed in `Powers/Threshold.lean`.
- 4-graphs, convex functions (Theorem 10.2): another polynomial inequality, without subdivision (`Powers/Hinge/Poly.lean`).
- Theorem 7.3 (ii): the same method with other boxes (`Powers/Adm/Cert.lean`).
- 3-graphs and 4-graphs: the density theorems `Three.density` and `Powers.final_edgeDensity` are quoted in the preprint and proved here.

For the second item `PowersFive/Dual/Defs.lean` has the conditions, `Dual/Sound.lean` the proof that they suffice, and `PowersFive.rangeFive` joins the ranges:

| p | Files |
|---|---|
| p = 1 | library `Turan5` |
| 1 < p < 1.01 | `Low/Q0*.lean`, `Low/Corner/` near \|A\|/n = 2/3 |
| 1.01 ≤ p ≤ 1.10 | `Low/L*.lean`, `Low/R*.lean`; near the critical \|A\|/n: `Low/Band/` (p < 1.05), `High/Band*.lean` (p ≥ 1.05) |
| 1.10 ≤ p ≤ 5.11 | `High/` |
| small and large \|A\|/n, p ≤ 5.11 | `Easy.lean`, `Easy/` |
| p ≥ 5.11 | library `Powers` |

For 4-graphs with 1 ≤ p ≤ 3.89 and 5-graphs with 1 < p ≤ 5.11 Lean confirms the theorems, not the certificates of the preprint. For p = 1 the certificates in `Turan5` are made from those of the preprint.

## Statements of version 3 without a Lean version

- Theorem 1.2 for k = 3 and p = 1, which is due to Füredi, Pikhurko and Simonovits;
- weighted 5-graphs for p > 1: Proposition 14.2, Theorem 18.1, and the weighted inequality of Section 12;
- the rate of Theorem 18.1 and Lemma 18.2; `final_stableRate` gives a weaker rate for p ≤ 5.11;
- Corollary 17.4, and the corresponding remark on 4-graphs in Section 21;
- Theorem 16.1 (i), stability for k = 4 and p = 2 with an explicit rate;
- Remarks 9.4, 9.6 and 19.8, and the table of 3-graphs with few vertices;
- the certificates and intermediate lemmas of Sections 11, 12 and 14 and of the appendix.

## Build

    lake exe cache get
    lake build

About three CPU hours without Mathlib. The certificates are checked by the kernel with `decide +kernel`; `native_decide` is not used. To print the axioms:

    lake env lean verify/axioms.lean
    lake env lean verify/axioms_three.lean
    lake env lean verify/axioms_powers.lean
    lake env lean verify/axioms_five.lean

## Second kernel

`leanexport` and `nanoda_bin` come with the Lean 4.36.0 toolchain; the script also needs Python 3. `verify/external_check.sh Turan5`, and the same with `Three`, `Powers` and `PowersFive`, exports the theorems with all their dependencies and checks them with nanoda, a
type checker for Lean written independently in Rust. It accepts all four libraries with the same three axioms. With 4 threads the check takes 15 minutes for `Turan5`, 2 h 20 min for
`Three`, 2 minutes for `Powers` and 2 h 29 min for `PowersFive`, and needs about 11 GB of memory.

## Certificates and programs

`gen/certs.py` writes `Turan5/Cert/*.lean` and `gen/emit_leaf.py pats` writes `Turan5/Pats.lean`, both from `certificates/five_one/`; `gen/small.py` writes the data for the case that no independent set has weight larger than 0.52 (`Turan5/Small/Data.lean`),
and `gen/model.py` repeats the check of the certificates in `Turan5/Cert/` in Python. `gen3/` belongs to `Three`, `gen4/` to `Powers`, `gen5/` to `PowersFive` (see `gen5/README.md`). The programs are not trusted: only their output is
checked, by the kernel.

## Use of AI

The author used Claude (Anthropic) and ChatGPT and Codex (OpenAI) to assist with the proofs and with the implementation of the programs, including the Lean code.

## Citation

Version 1.0 is archived at https://doi.org/10.5281/zenodo.25695226. The folder `papers/` was added later; the papers, with their programs and certificates, are archived at https://doi.org/10.5281/zenodo.25704356. Please cite version 1.0 together with the preprint; see `CITATION.cff`.

## Licence

The Lean files, the programs and their data files are under the MIT licence. The files in `certificates/` are under CC BY 4.0, as in the preprint.
The papers in `papers/` are not covered by these licences; they are licensed under CC BY-NC-ND 4.0.
