import PowersFive.Transfer.One
import PowersFive.Transfer.Large
import PowersFive.Transfer.Sharp
import PowersFive.Transfer.Grid
import PowersFive.Sizes.Mono

/-!
# Part Transfer: the results of papers I, II and III in the form that is used for 5-graphs

The helper files are in the namespace `PowersFive.Tr`; there also `Tr.near_max` (points where `F_{5,p}` is close to its maximum are close to the maximiser,
uniformly in `p`), `Tr.stab_uniform` (linear stability for admissible pairs, all `k`, uniformly in `p`) and `Tr.stableOn_of_adm`.
-/

namespace PowersFive

open Finset Powers

/-- Theorem 1.1 for `p = 1`. -/
theorem boundOne : BoundOne := Tr.boundOne

/-- Theorem 2.6: stability for `p = 1`. -/
theorem stableOne : StableOne := Tr.stableOne

/-- Linear stability for `p = 1`; `s` is any upper bound for `S_1` of the odd 5-graphs. -/
theorem linearOne_sup : ∃ (n₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ n ≥ n₀, ∀ G : KGraph 5 (Fin n), G.IndepNbhds →
    ∃ A : Finset (Fin n), ∀ s : ℝ, (∀ A' : Finset (Fin n), (odd 5 A').S 1 ≤ s) → (dist G (odd 5 A) : ℝ) ≤ C * (s - G.S 1) := Tr.linearOne_sup

/-- Linear stability for `p = 1`, with the asymptotic value of the maximum. -/
theorem linearOne : ∃ (n₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ n ≥ n₀, ∀ G : KGraph 5 (Fin n), G.IndepNbhds →
    ∃ A : Finset (Fin n), (dist G (odd 5 A) : ℝ) ≤ C * (lam 5 1 * (n : ℝ) ^ 5 - G.S 1) := Tr.linearOne

/-- Linear stability for `p = 1`, with the exact maximum. -/
theorem linearOne_best : ∃ (n₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ n ≥ n₀, ∀ G : KGraph 5 (Fin n), G.IndepNbhds →
    ∃ A : Finset (Fin n), ∀ A' : Finset (Fin n), (∀ A'' : Finset (Fin n), (odd 5 A'').S 1 ≤ (odd 5 A').S 1) →
      (dist G (odd 5 A) : ℝ) ≤ C * ((odd 5 A').S 1 - G.S 1) := Tr.linearOne_best

/-- Theorem 1.1 and stability for `p ≥ 5.11`; the stability is uniform on `[5.11, P]`. -/
theorem largeFive : LargeFive := Tr.largeFive_of splitFive

/-- Second half of Theorem 1.1, for large `n`. -/
theorem fiveBest : FiveBest := Tr.fiveBest

/-- Second half of Theorem 1.1. -/
theorem constant_sharp : ∀ p : ℝ, 1 ≤ p → ∀ c : ℝ,
    (∀ (n : ℕ) (G : KGraph 5 (Fin n)), G.IndepNbhds → G.S p ≤ c * (n : ℝ) ^ (4 + p)) → lam 5 p ≤ c := Tr.constant_sharp

/-- Theorem 1.1 from the upper bound. -/
theorem fiveBound_of (h : ∀ p : ℝ, 1 ≤ p → FiveBoundAt p) : FiveBound := Tr.fiveBound_of h

/-- (2.5) -/
theorem grid : Grid := Tr.grid

/-- Theorem 1.3 from Theorem 1.1. -/
theorem classOf : ClassOf := Tr.classOf

end PowersFive
