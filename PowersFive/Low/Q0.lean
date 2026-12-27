import PowersFive.Low.Q0L_0
import PowersFive.Low.Q0L_1
import PowersFive.Low.Q0L_2
import PowersFive.Low.Q0L_3
import PowersFive.Low.Q0R_0
import PowersFive.Low.Corner.Main

/-!
# All `a` for `1 < P₀ ≤ p < 101/100`
-/

namespace PowersFive.Low

/-- The corner as a cell. -/
theorem corner_cell {P₀ : ℝ} (h : 1 < P₀) : RangeOn (cset P₀ 0 10 662 676) := by
  refine (Corner.corner h).mono fun x hx => ?_
  obtain ⟨h0, h1, h2, h3, h4⟩ := hx
  push_cast at h1 h2 h3 h4
  exact ⟨h0, by linarith, by linarith, by linarith⟩

/-- **The strip `P₀ ≤ p < 101/100`** for every `P₀ > 1`. -/
theorem q0 {P₀ : ℝ} (h : 1 < P₀) : RangeOn (qStrip P₀ 0 10) :=
  qstrip_ok 0 1 (joinA (joinA (joinA (joinA (joinA (Q0L_0.range h) (Q0L_1.range h)) (Q0L_2.range h)) (Q0L_3.range h)) (corner_cell h)) (Q0R_0.range h)) h
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end PowersFive.Low
