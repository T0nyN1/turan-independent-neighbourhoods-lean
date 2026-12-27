import PowersFive.Low.Q0
import PowersFive.Low.Outside
import PowersFive.NearOne

/-!
# Part Low: `1 < P₀ ≤ p ≤ 11/10`

`Low.q0` is the strip `p < 101/100`, `Low.outside` is `101/100 ≤ p ≤ 11/10` without the band around the critical `a`. `low_of_band` joins them; the only input is the
band `101/100 ≤ p ≤ 11/10`, `83/125 ≤ a ≤ 2/3 + 3/20 (p - 1) + 3/500`.
-/

namespace PowersFive.Low

/-- The strip up to `11/10` from the band. -/
theorem low_of_band (hB : RangeOn {x : ℝ × ℝ | 101 / 100 ≤ x.1 ∧ x.1 ≤ 11 / 10 ∧ 83 / 125 ≤ x.2 ∧ x.2 ≤ 2 / 3 + 3 / 20 * (x.1 - 1) + 3 / 500}) {P₀ : ℝ} (h : 1 < P₀) :
    RangeOn (Strip P₀ (11 / 10)) := by
  refine (((q0 h).union outside).union hB).mono fun x hx => ?_
  obtain ⟨g1, g2, g3, g4⟩ := hx
  rcases lt_or_ge x.1 (101 / 100) with a | a
  · exact Or.inl (Or.inl ⟨g1, by push_cast; linarith, by push_cast; linarith, g3, g4⟩)
  rcases lt_or_ge x.2 (83 / 125) with b | b
  · exact Or.inl (Or.inr ⟨a, g2, g3, g4, Or.inl b⟩)
  rcases le_total x.2 (2 / 3 + 3 / 20 * (x.1 - 1) + 3 / 500) with c | c
  · exact Or.inr ⟨a, g2, b, c⟩
  · exact Or.inl (Or.inr ⟨a, g2, g3, g4, Or.inr c⟩)

end PowersFive.Low
