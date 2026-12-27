import Powers.Sizes.Unique

/-!
# Part Sizes of paper III

* `splitFour : SplitFour` is in `Powers/Sizes/Mono.lean` (with `Powers/Sizes/Split.lean`),
* `sizes : Sizes` is proved in `Powers/Sizes/Rate.lean` (with `Diff`, `Hat`, `Rule`),
* `squaresFour_of : FourExact → SquaresFour` is in `Powers/Sizes/Squares.lean`,
* `uniqueFour_of : FourExact → Sizes → UniqueFour` is in `Powers/Sizes/Unique.lean`.
-/

namespace Powers

/-- The theorem on the sizes of the parts (`thm:sizes`). -/
theorem sizes : Sizes := Sz.sizes_aux

end Powers
