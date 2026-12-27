import PowersFive.Dual.Easy

/-!
# Part Dual: soundness of the certificates for `RangeOn`

* `Dual/Defs.lean`: the certificate conditions and all statements.
* `Dual/Tuple.lean`, `Dual/Weak.lean`: weak duality for any finite partition of the vertices (`weak`), exact except for the error of the equal contributions.
* `Dual/Types.lean`, `Dual/Select.lean`: words and types, the four atoms of a selected 4-set, the polytopes.
* `Dual/Sound.lean`: `sound : Sound`, `special : Special`.
* `Dual/Reduce.lean`: `validOfMajorant`, `validOfDom`, `chordsCover`, `covers_of_pieces`, `line_ok`, `rh_ok`, `unitOk`, `targetE`, `targetS`.
* `Dual/Easy.lean`: the linear form `Lin` with `Lin.certS`, `Lin.certE`; `covers_nodes`; the regions `easy` and `half` (`a ≤ 1/2`).
-/
