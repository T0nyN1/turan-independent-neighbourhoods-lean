# Specification: two-coloured certificates on 5 vertices for convex codegree sums

Certificate files: `convex_tight.json`, `convex_strict.json`.
This document contains the definitions, the file formats and the conditions to be checked. It is
meant to be sufficient for writing a checker without seeing the programs.
The statements that the conditions imply, and their proofs, are in Section 3 of the paper.

All numbers in the files are exact. A rational is a string `"a/b"` or `"a"`; integers are JSON
integers.

## 1. Coloured 3-graphs

- A *structure* on the positions 0,…,n−1 is a pair (col, mask): col is a list of n colours, 0 (= A)
  or 1 (= B), and mask is a set of triples, stored as an integer: the triple x<y<z is bit number
  x + C(y,2) + C(z,3). In the files a structure is the JSON list `[col, mask]`.
- A structure is *admissible* if (i) no edge has three vertices of colour A, and (ii) for no pair
  of positions i ≠ j the set N(ij) = {v : ijv is an edge} contains an edge. (For n ≤ 4 condition
  (ii) is empty.)
- The structure *induced* on a sequence of positions (v_1,…,v_m) has colours col[v_1],…,col[v_m]
  and the edge xyz whenever v_x v_y v_z is an edge.
- Structures are ordered by (col, mask): first the colour lists lexicographically, then the masks
  as integers. For 0 ≤ k ≤ n the *k-canonical form* of a structure is the smallest structure
  induced on (0,…,k−1, π(k),…,π(n−1)) over all orderings π of the positions k,…,n−1.
- 𝓗 is the set of 0-canonical forms of the admissible structures on 5 positions. (243 classes;
  14559 admissible structures.) For H ∈ 𝓗, i(H) is the number of positions of colour A.
- For i = 0,…,5, H*_i ∈ 𝓗 is the class of the structure with i positions of colour A whose edges
  are exactly the triples with two positions of colour A and one of colour B (*split classes*).

## 2. Types, flags, the matrices P

- A *type* is (k, σ) with k ∈ {1, 3} and σ an admissible structure on k positions. Put
  f = (5 + k)/2 (so f = 3 or 4).
- A *flag* of the type is a k-canonical admissible structure on f positions whose first k
  positions induce σ. The flags of a type are ordered as structures (Section 1); this is the order
  of the rows and columns of all matrices of the type. The files list the flags in this order.
- For H ∈ 𝓗 and flags F, F′ of a type, P_σ(H)[F,F′] is the probability, for a uniformly random
  ordering (x_1,…,x_5) of the positions of H, that: the structure induced on (x_1,…,x_k) is σ;
  the k-canonical form of the structure induced on (x_1,…,x_f) is F; and the k-canonical form of
  the structure induced on (x_1,…,x_k, x_{f+1},…,x_5) is F′.
- For a symmetric matrix Q: ⟨Q, P⟩ = Σ_{F,F′} Q[F,F′] P[F,F′].

## 3. Degree flags

- A *degree flag* is a 2-canonical admissible structure on 4 positions (positions 0 and 1 are
  labelled, in this order).
- For H ∈ 𝓗 and a degree flag F, for a uniformly random ordering (x_1,…,x_5) of the positions of H:
  p_F(H) is the probability that the 2-canonical form of the structure induced on (x_1,x_2,x_3,x_4)
  is F, and e_F(H) is the probability that this holds and in addition x_1 x_2 x_5 is an edge of H.

## 4. Codegree statistics

For H ∈ 𝓗 and a pair of positions {x,y}, d(x,y) is the number of edges containing both, and the
*colour type* s of the pair is AA, AB or BB. For k = 0,…,3:

  C_{s,k}(H) = (1/10) Σ over the pairs {x,y} of colour type s of C(d(x,y), k) / C(3, k).

dens(H) = (number of edges of H)/10.

## 5. Files and conditions

Both files have the keys

| key | meaning |
|---|---|
| `format` | `"convex-onecert-tight-1"` or `"convex-onecert-strict-1"` |
| `a_range` | two rationals [a_min, a_max] |
| `types` | list of types `{"k", "col", "mask", "flags"}` (σ = [col, mask]; `flags` = all flags of the type, in order); in the tight file also `"basis"` |
| `degree_flags` | list of degree flags (not all of them; any two are different) |
| `L`, `H` | lists of boxes, ordered by a |

A box has `"a": [a_lo, a_hi]`, `"den"` (a positive integer), one integer matrix per type in the
order of `types` (key `"R"` in the tight file, `"Q"` in the strict file; the lower triangle of a
symmetric matrix, row by row, row i with i+1 entries), and `"lam"`: an object whose keys are
indices (as decimal strings, 0-based) into `degree_flags` and whose values are rationals λ_F;
multipliers that are not listed are 0.

**Coverage (both files, both lists).** The first box has a_lo = a_min, the last has a_hi = a_max,
and a_hi of each box is a_lo of the next.

### 5.1 The tight file

`basis` of a type is a list of columns; a column is an object whose keys are flag indices (decimal
strings, 0-based, in the order of `flags`) and whose values are lists [c_0] or [c_0, c_1] of
integers, meaning the polynomial c_0 + c_1·a; entries not listed are 0. The columns form the
matrix N_σ(a) (rows = flags of the type). With the box matrix R_σ put

  Q_σ(a) = N_σ(a) · (R_σ / den) · N_σ(a)ᵀ.

A box of the list `H` has in addition `"r": [r_0, r_1, r_2]` and `"q": [q_0, q_1, q_2]`
(rationals); r(s) = r_0 + r_1 s + r_2 s², q(t) = q_0 + q_1 t + q_2 t². Define the polynomials in t

  g_AB(t) = t − (1 − a) + (a − t)·r(a − t) = Σ_{k=0..3} γ_k(a) t^k,  g_BB(t) = t·q(t).

For H ∈ 𝓗 and real a:

  f^L_H = dens(H),
  f^H_H(a) = Σ_{k=0..3} γ_k(a) C_{AB,k}(H) + Σ_{m=0..2} q_m C_{BB,m+1}(H),
  Φ_H(a) = f_H(a) + Σ_σ ⟨Q_σ(a), P_σ(H)⟩ + Σ_F λ_F (a·p_F(H) − e_F(H)),

with f = f^L for the boxes of `L` and f = f^H for the boxes of `H`. Each Φ_H is a polynomial in a
with rational coefficients. Targets: T^L(a) = 3a²(1−a), T^H(a) = 2a(1−a)(2a−1).

Conditions:

- **(E)** 23·a_max − 13 > 0 and (23·a_max − 13)² > 8 (that is, a_max > (13 + 2√2)/23).
- For every box (of `L` and of `H`): 1/2 < a_lo < a_hi < 1 and
  - **(T1)** every R_σ is positive semidefinite (in the files: positive definite);
  - **(T2)** every λ_F is ≥ 0;
  - **(T3)** for every H ∈ 𝓗 and every real a with a_lo ≤ a ≤ a_hi: Φ_H(a) ≤ Φ_{H*_{i(H)}}(a);
    for the boxes of `L`, if H is not a split class, even Φ_H(a) ≤ Φ_{H*_{i(H)}}(a) − 1/100;
  - **(T4)** Σ_{i=0..5} C(5,i) a^i (1−a)^{5−i} Φ_{H*_i}(a) = T(a) as polynomials in a;
  - **(T5)** (boxes of `H` only) r(s) ≥ 0 for 0 ≤ s ≤ a_hi; s·r(s) ≥ s − (2a_lo − 1) for
    2a_lo − 1 ≤ s ≤ a_hi; q(t) ≥ 0 for 0 ≤ t ≤ a_hi; t·q(t) ≥ t − (1 − a_hi) for 1 − a_hi ≤ t ≤ a_hi.
    (In the files all four hold strictly.)

(T3) and (T5) are statements for all real numbers in an interval, about polynomials with rational
coefficients of degree at most 3; they must be decided exactly, not on a grid.

### 5.2 The strict file

Additional key `"a1"`: a rational a_1; b_1 = 1 − a_1. The matrices are Q_σ = (integer matrix)/den.
A box of the list `H` has in addition `"g": [g_AA, g_AB, g_BB]`, each a list of four rationals
[g_0, g_1, g_2, g_3], g_s(t) = g_0 + g_1 t + g_2 t² + g_3 t³. For H ∈ 𝓗 and real a:

  f^L_H = dens(H),  f^H_H = Σ_{s ∈ {AA,AB,BB}} Σ_{k=0..3} g_{s,k} C_{s,k}(H),
  Φ_H(a) = f_H + Σ_σ ⟨Q_σ, P_σ(H)⟩ + Σ_F λ_F (a·p_F(H) − e_F(H)).

Targets: T^L = 3a_1²b_1, T^H = 2a_1b_1(a_1 − b_1).

Conditions: 1/2 ≤ a_min < a_max ≤ a_1 < 1, and for every box:

- **(S1)** every Q_σ is positive semidefinite (in the files: positive definite);
- **(S2)** every λ_F is ≥ 0;
- **(S3)** (boxes of `H` only) g_AA(t) ≥ max(t − b_1, 0) for 0 ≤ t ≤ 1 − a_lo, and g_AB(t), g_BB(t) ≥
  max(t − b_1, 0) for 0 ≤ t ≤ a_hi;
- **(S4)** with M_i = max of Φ_H(a_hi) over the classes H with i(H) = i (i = 0,…,5):
  Σ_{i=0..5} C(5,i) a^i (1−a)^{5−i} M_i < T for every real a with a_lo ≤ a ≤ a_hi.

A checker should report, for each box, which conditions hold, and for orientation the smallest
value of Φ_{H*_{i(H)}}(a) − Φ_H(a) over the classes other than the split classes (tight file) and
of T − Σ_i C(5,i) a^i (1−a)^{5−i} M_i (strict file) at the two ends and the middle of the box.

Remark for implementers. The matrix entries in the files are below 10^13 in absolute value;
`check_convex.py` refuses larger ones because it uses 64-bit integers for the sums ⟨R, 120·NᵀPN⟩.
This is a limit of that program, not a condition.
