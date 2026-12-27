# Certificates for k = 5, p = 1

`low.json` (Lemma 3.12), `uc0.json`, ..., `uc6.json` (Lemma 3.13), `front0.json`, ..., `front14.json` (Lemma 3.15).
This file describes only how to read the data; the inequalities to be verified are in the paper. All numbers are integers.

## Order of the atoms and of the quadruples

The atoms are numbered 0, 1, 2, 3 = A \ I, A n I, B \ I, B n I. The 35 multisets of four atoms have the order of Python's
`itertools.combinations_with_replacement(range(4), 4)`.

## uc*.json and front*.json

A file contains one tree.

| | coordinates | root box |
|---|---|---|
| `uc`i | (a, zeta, r, f) | [g_i, g_(i+1)] x [0, 0.244] x [0, 0.12] x [0, 1] with g = .52, .55, .58, .61, .63, .64, .65, .655 |
| `front`i | (a, e, r, f) | [g_i, g_(i+1)] x [0, 2 g_(i+1) - 1] x [0, 0.12] x [0, 1] with g = .52, .53, .54, .55, .56, .57, .58, .59, .60, .61, .62, .63, .64, .645, .65, .655 |

A node has one of three forms.

- `[j, L, H]` with j = 0, 1, 2, 3: the box is halved in the coordinate j; L belongs to the lower half, H to the upper half.
- `[4, L, H]` (only in `front` files, for boxes that contain r = 0 and r > 0): L belongs to the part r = 0; H belongs to the part r > 0.
  The box of H is the old one, but the information r > 0 is kept for all its descendants.
- A list of 223 integers: a final box. The empty list `[]` is a final box that contains no parameters because of e_- > 2 a_+ - 1; it occurs twice, in `front0.json`.

The subdivision refers to the boxes themselves. The smaller ends that the paper uses in a final box (the replacement of zeta_+, r_+, e_+
and a_-) are applied only in the final boxes.

The 223 integers have the denominator 10^9 and are, in this order,

1. for the left projection: omega_0, ..., omega_3 (any sign), then xi >= 0 for the 35 quadruples and the first row, the
   second row, the third row (3 x 35 numbers);
2. for the right projection: 4 + 105 numbers in the same order;
3. the prices pi_1, ..., pi_5 (any sign). The left projection has the coefficients 1 + pi_j, the right one 1 - pi_j.

The three rows are those of the paper; the first one is x + y <= a.

## low.json

A list of two sections `[lo, hi, k, trees]`; a' belongs to [lo/1000, hi/1000], and the slope of the supporting line is k/1000. `trees` contains
six trees, one for each simplex w(tau^0), ..., w(tau^3) of the paper. Here tau^0 = (0,0,0), and tau^1, tau^2, tau^3 are obtained by changing the coordinates of
tau from 0 to 1 one after the other, in the order given by the permutations of (0,1,2) in the order of `itertools.permutations(range(3))`.

- `{"ij": [i,j], "children": [T, T']}`: the edge between the vertices i < j is halved. In T the vertex i is replaced by the midpoint,
  in T' the vertex j.
- A list of 74 integers with the denominator 10^7: omega_0, ..., omega_3, then xi >= 0 for the 35 quadruples and the first
  row, and for the 35 quadruples and the second row.
