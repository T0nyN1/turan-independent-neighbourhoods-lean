import PowersFive.Glue.Equal
import PowersFive.Glue.Range

/-!
# The bound without error term from the bound on a set of pairs `(p, a)`
-/

namespace PowersFive

open Finset Powers

theorem S_empty {n : ℕ} {G : KGraph 5 (Fin n)} (h0 : G.edges = ∅) {p : ℝ} (hp : 1 ≤ p) : G.S p = 0 := by
  refine sum_eq_zero fun T _ => ?_
  have : G.nbhd T = ∅ := by simp [KGraph.nbhd, h0]
  rw [this]; simp [Real.zero_rpow (show p ≠ 0 by linarith)]

theorem boundOf : BoundOf := by
  intro p Q hp h hQ
  obtain ⟨c, C, hc, hC, n₀, h⟩ := h
  refine boundM_iff.1 (boundM_of hp hC.le n₀ fun n hn₀ hn G hG e he hX => ?_)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn4 : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
  have he1 : 0 ≤ C * (e + 1 / (n : ℝ)) := by positivity
  rcases G.edges.eq_empty_or_nonempty with h0 | hne
  · have h1 := Sn_mul hn G p
    rw [S_empty h0 hp] at h1
    have : Sn G p = 0 := (mul_eq_zero.1 h1).resolve_right (by positivity)
    rw [this, mul_zero]
    have := lam_pos (k := 5) (by norm_num) hp
    positivity
  · obtain ⟨A, hA⟩ := exists_setup_four (by norm_num) G hG hne
    have h1 := h p n hn₀ G A hA (hQ _ (ratio_pos hA) (ratio_mem_unit hn A).2) e he hX
    rw [S_div hn] at h1
    have h2 : 0 ≤ c * (missing G A / (n : ℝ) ^ 5) := mul_nonneg hc.le (div_nonneg (missing_nonneg hA) (by positivity))
    rw [← div_le_iff₀ hn4]
    linarith

end PowersFive
