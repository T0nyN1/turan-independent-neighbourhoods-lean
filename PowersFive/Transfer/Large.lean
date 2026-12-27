import PowersFive.Transfer.NearMax
import PowersFive.Transfer.Uniform

/-!
# Large exponents: the bound and stability for `p ≥ 5.11`

The pairs `(5, p)` with `p ≥ 5.11` are admissible with the margin `1/1000` (`Powers.admSmall`), so the constants of the stability theorem are uniform on
`[5.11, P]`. The position of `a` needs the uniqueness of the maximiser of `F_{5,p}`.
-/

namespace PowersFive.Tr

open Finset Powers

theorem adm_five {p : ℝ} (hp : 511 / 100 ≤ p) : Adm 5 p (1 / 1000) := admSmall 5 p (Or.inr (Or.inl ⟨rfl, hp⟩))

theorem expo_five (p : ℝ) : ((5 : ℕ) : ℝ) - 1 + p = 4 + p := by push_cast; ring

/-- Theorem 1.1 for `p ≥ 5.11`. -/
theorem boundLarge {p : ℝ} (hp : 511 / 100 ≤ p) : FiveBoundAt p := by
  intro n G hG
  have h := S_le_lam (k := 5) (by norm_num) (by linarith) (by norm_num) (adm_five hp) hG
  rwa [Fintype.card_fin, expo_five] at h

/-- Stability from the uniform linear stability, for any interval on which the pairs `(5, p)` are admissible. -/
theorem stableOn_of_adm {P₀ P η : ℝ} (hP₀ : 1 ≤ P₀) (hη : 0 < η) (hη1 : η ≤ 1) (hadm : ∀ p : ℝ, P₀ ≤ p → p ≤ P → Adm 5 p η) (hU : UniqueOn P₀ P) :
    StableOn (Set.Icc P₀ P) := by
  rcases lt_or_ge P P₀ with hP | hP
  · exact fun ε _ => ⟨1, 0, one_pos, fun p hp => absurd (hp.1.trans hp.2) (not_le.2 hP)⟩
  intro ε hε
  have hP1 : 1 ≤ P := hP₀.trans hP
  have hlP := lam_pos (k := 5) (by norm_num) hP1
  obtain ⟨C, n₁, hC, h⟩ := stab_uniform (k := 5) (by norm_num) hP₀ hη hP hadm
  obtain ⟨ζ, hζ, hnear⟩ := near_max hP₀ hU hε
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (100 / ζ)
  obtain ⟨n₃, hn₃⟩ := exists_nat_gt (C / (ε / 2))
  refine ⟨min (12 * η * lam 5 P) (min (12 * ζ) (12 * ε / (C + 1))), max (max n₁ n₂) (max n₃ 1), by positivity, fun p hp n hn G hG hS => ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (12 * η * lam 5 P) (min (12 * ζ) (12 * ε / (C + 1))) := ⟨_, rfl⟩
  rw [← hδ] at hS
  have d1 : δ ≤ 12 * η * lam 5 P := hδ ▸ min_le_left _ _
  have d2 : δ ≤ 12 * ζ := hδ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ 12 * ε / (C + 1) := hδ ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hp1 : 1 ≤ p := hP₀.trans hp.1
  have hlam := lam_pos (k := 5) (by norm_num) hp1
  have hlam' : lam 5 P ≤ lam 5 p := lam_anti hp1 hp.2
  have hn1 : 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hnn₁ : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnn₂ : (n₂ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hnn₃ : (n₃ : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hq2 := hn₂.trans_le hnn₂
  have hq3 := hn₃.trans_le hnn₃
  rw [div_lt_iff₀ (by positivity)] at hq2 hq3
  have hE : 0 < (n : ℝ) ^ (4 + p) := Real.rpow_pos_of_pos hn0 _
  have hS1 : (1 - η / 2) * lam 5 p * (n : ℝ) ^ (((5 : ℕ) : ℝ) - 1 + p) ≤ G.S p := by
    rw [expo_five]
    have e1 : 24 * ((1 - η / 2) * lam 5 p) ≤ 24 * lam 5 p - δ := by
      have : η * lam 5 P ≤ η * lam 5 p := by gcongr
      linarith
    have e2 := mul_le_mul_of_nonneg_right e1 hE.le
    linarith
  have hne : G.edges.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h0
    rw [Stab.S_eq_zero (by linarith) h0] at hS1
    have : 0 < (1 - η / 2) * lam 5 p * (n : ℝ) ^ (((5 : ℕ) : ℝ) - 1 + p) :=
      mul_pos (mul_pos (by linarith) hlam) (Real.rpow_pos_of_pos hn0 _)
    linarith
  obtain ⟨A, hA⟩ := Stab.exists_setup (by norm_num) hG hne
  obtain ⟨-, -, h1, h2⟩ := h n hnn₁ p hp.1 hp.2 G A hA hS1
  rw [expo_five] at h1 h2
  have hS2 : lam 5 p - G.S p / (n : ℝ) ^ (4 + p) ≤ δ / 24 := by
    have : lam 5 p - δ / 24 ≤ G.S p / (n : ℝ) ^ (4 + p) := by rw [le_div_iff₀ hE]; linarith
    linarith
  refine ⟨A, h2.trans ?_, fun α hα hα' => ?_⟩
  · have hν : 0 ≤ (n : ℝ) ^ (1 - p) := Real.rpow_nonneg hn0.le _
    have e0 : (n : ℝ) ^ (4 + p) * (n : ℝ) ^ (1 - p) = (n : ℝ) ^ 5 := by
      rw [← Real.rpow_add hn0, ← Real.rpow_natCast]; congr 1; push_cast; ring
    have e1 : max (lam 5 p * (n : ℝ) ^ (4 + p) - G.S p) 0 * (n : ℝ) ^ (1 - p) ≤ δ / 24 * (n : ℝ) ^ 5 := by
      rw [← e0, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (max_le (by linarith) (by positivity)) hν
    have e2 : C * (δ / 24) ≤ ε / 2 := by
      rw [le_div_iff₀ (by positivity)] at d3
      have : δ * C ≤ δ * (C + 1) := by gcongr; linarith
      linarith
    have e3 : (n : ℝ) ^ 5 = (n : ℝ) ^ (5 - 1) * n := by norm_num; ring
    have e4 : 0 ≤ (n : ℝ) ^ (5 - 1) := by positivity
    have e5 := mul_le_mul_of_nonneg_right hq3.le e4
    have e6 := mul_le_mul_of_nonneg_left e1 hC
    have e7 := mul_le_mul_of_nonneg_right e2 (show 0 ≤ (n : ℝ) ^ 5 by positivity)
    rw [mul_add]
    rw [e3] at e6 e7 ⊢
    generalize max (lam 5 p * (n : ℝ) ^ (4 + p) - G.S p) 0 * (n : ℝ) ^ (1 - p) = M at e6 ⊢
    generalize (n : ℝ) ^ (5 - 1) = N at e5 e6 e7 ⊢
    linarith
  · refine hnear p hp.1 hp.2 _ (Stab.ratio_mem hn1 A) (h1.trans ?_) α hα hα'
    have e1 : 2 * ((5 : ℕ) : ℝ) ^ 2 / n ≤ ζ / 2 := by rw [div_le_iff₀ hn0]; push_cast; linarith
    linarith

/-- All exponents `p ≥ 5.11`, from the uniqueness of the best proportion. -/
theorem largeFive_of (h : SplitFive) : LargeFive :=
  ⟨fun _ hp => boundLarge hp, fun _ => stableOn_of_adm (by norm_num) (by norm_num) (by norm_num) (fun _ hp _ => adm_five hp) (uniqueOn_of h (by norm_num))⟩

end PowersFive.Tr
