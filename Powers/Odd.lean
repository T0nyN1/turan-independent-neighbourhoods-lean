import Powers.Base
import Powers.More

/-!
# `λ_{k,p}` is the constant of the odd `k`-graphs
-/

namespace Powers

open Finset

theorem oddValue : OddValue := by
  intro k p hk hp
  refine ⟨fun n A hn => ?_, ?_⟩
  · have h1 := S_odd_le (k := k) (by omega) hp A (by rw [Fintype.card_fin]; omega)
    rw [Fintype.card_fin] at h1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hA : ((A.card : ℝ) / n) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_le_one hn0).2 ?_⟩
      exact_mod_cast (card_le_univ A).trans (Fintype.card_fin n).le
    exact h1.trans (mul_le_mul_of_nonneg_right (F_le_lam (by linarith) hA) (by positivity))
  · obtain ⟨C, _, hC⟩ := exists_odd_ge hk p
    exact ⟨C, hC p hp le_rfl⟩

end Powers
