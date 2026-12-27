import PowersFive.Glue
import PowersFive.Transfer
import PowersFive.Sizes
import PowersFive.Local
import PowersFive.NearOne

/-!
# Paper IV: the main theorems from the range statements for `1 < p ≤ 5.11`

`p = 1` is paper I, `p ≥ 5.11` is `largeFive` (paper III). The interval between is divided at `79/50`. For `p ≤ 79/50` the constants may depend on a lower bound
`P₀ > 1` for `p` (`PowersFive.NearOne`).
-/

namespace PowersFive

open Finset Powers

/-- What part Low has to prove. -/
def LowStrips : Prop := ∀ P₀ : ℝ, 1 < P₀ → P₀ ≤ 79 / 50 → RangeOn (Strip P₀ (79 / 50))

/-- What part High has to prove. -/
def HighStrip : Prop := RangeOn (Strip (79 / 50) (511 / 100))

/-- The bound for all exponents. -/
theorem fiveBound_of_parts (hL : LowStrips) (hH : HighStrip) : FiveBound := by
  refine fiveBound_of fun p hp => ?_
  rcases le_total p (79 / 50) with h | h
  · exact bound_of_strips hL hp h
  · rcases le_total p (511 / 100) with h' | h'
    · exact boundOf p _ hp hH fun a h1 h2 => ⟨h, h', h1, h2⟩
    · exact largeFive.1 p h'

/-- Stability for all exponents. -/
theorem stableFive_of_parts (hL : LowStrips) (hH : HighStrip) : StableFive := by
  intro P _
  have h2 : StableOn (Set.Icc (79 / 50) (511 / 100)) := stableOf _ _ _ (by norm_num) hH fun p a h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩
  refine (((stable_of_strips hL).union h2).union (largeFive.2 P)).mono fun p hp => ?_
  rcases le_total p (79 / 50) with h | h
  · exact Or.inl (Or.inl ⟨hp.1, h⟩)
  · rcases le_total p (511 / 100) with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr ⟨h', hp.2⟩

/-- The classification. -/
theorem classification_of_parts (hL : LowStrips) (hH : HighStrip) : Classification := classOf (fiveBound_of_parts hL hH)

/-- The exact theorem. -/
theorem fiveExact_of_parts (hL : LowStrips) (hH : HighStrip) : FiveExact := exactOf (stableFive_of_parts hL hH) localFive

/-- Corollary 7.3. -/
theorem uniqueFive_of_parts (hL : LowStrips) (hH : HighStrip) : UniqueFive := uniqueFive_of (fiveExact_of_parts hL hH) splitFive sizes

end PowersFive
