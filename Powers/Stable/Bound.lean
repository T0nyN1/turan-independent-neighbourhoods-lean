import Powers.Stable.Range
import Powers.Stable.EqualThm

/-!
# The bound for all exponents (Theorem 7.1)
-/

namespace Powers

open Finset

theorem fourBoundAt_of {I : Set ℝ} (h : RangeBound I Set.univ) {p : ℝ} (hpI : p ∈ I) (hp : 1 ≤ p) : FourBoundAt p := by
  obtain ⟨c, C, hc, hC, n₀, h⟩ := h
  refine boundM_iff.1 (boundM_of hp hC.le n₀ fun n hn₀ hn G hG e he hX => ?_)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  have he1 : 0 ≤ C * (e + 1 / (n : ℝ)) := by positivity
  rcases G.edges.eq_empty_or_nonempty with h0 | hne
  · have : Sn G p = 0 := by
      refine sum_eq_zero fun T _ => ?_
      have : G.nbhd T = ∅ := by simp [KGraph.nbhd, h0]
      rw [this]; simp [Real.zero_rpow (show p ≠ 0 by linarith)]
    rw [this, mul_zero]
    have := lam_pos (k := 4) (by norm_num) hp
    positivity
  · obtain ⟨A, hA⟩ := exists_setup_four (by norm_num) G hG hne
    have h1 := h p hpI n hn₀ G A hA (Set.mem_univ _) e he hX
    rw [six_S_div hn, missing_div hn, ← mul_div_assoc, ← add_div, div_le_iff₀ hn3] at h1
    have := mul_nonneg hc.le (gap_nonneg hA)
    linarith

theorem asympOptimal_four {p : ℝ} (hp : 1 ≤ p) (h : FourBoundAt p) : AsympOptimal 4 p := by
  rw [asympOptimal_iff (by norm_num) hp]
  intro ε hε
  refine ⟨0, fun n _ G hG => ?_⟩
  have h1 := h n G hG
  rw [show ((4 : ℕ) : ℝ) - 1 + p = 3 + p by norm_num]
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Theorem 1.2 (i). The hypotheses are the certificates, the hinge inequality and, for `p ≥ 3.89`, the results for admissible pairs. -/
theorem fourBound_of (hR : RangeFour) (hH : Hinge) (hC : Crude) (hM : MainIneq) (hA : AdmSmall) : FourBound := by
  have h : ∀ p : ℝ, 1 ≤ p → FourBoundAt p := fun p hp => fourBoundAt_of (range_all hR hH ⟨hC, hM, hA⟩ p) ⟨hp, le_rfl⟩ hp
  refine ⟨h, ?_⟩
  unfold p₀
  refine IsLeast.csInf_eq ⟨⟨le_rfl, fun p hp => asympOptimal_four hp (h p hp)⟩, fun q hq => hq.1⟩

end Powers
