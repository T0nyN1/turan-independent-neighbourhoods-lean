import PowersFive.Glue.Core
import PowersFive.More

/-!
# Stability with a rate for every largest neighbourhood
-/

namespace PowersFive

open Finset Powers

theorem F_five_half {p : ℝ} (hp : 1 ≤ p) : 24 * F 5 p (1 / 2) = 15 / 16 * (1 / 2 : ℝ) ^ p := by
  rw [F_five hp, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  ring

theorem half_le_lam {p : ℝ} (hp : 1 ≤ p) : 15 / 16 * (1 / 2 : ℝ) ^ p ≤ 24 * lam 5 p := by
  rw [← F_five_half hp]
  have := F_le_lam (k := 5) (show 0 < p by linarith) (show (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num)
  linarith

variable {n : ℕ} {G : KGraph 5 (Fin n)} {A : Finset (Fin n)}

/-- If the value is close to the bound, the largest codegree is at least `9 n / 20`. -/
theorem ratio_ge (h : Setup G A) {p P : ℝ} (hp : 1 ≤ p) (hpP : p ≤ P) (hδ : 24 * lam 5 p - 24 * Sn G p / (n : ℝ) ^ 4 ≤ 3 / 80 * ell P) :
    9 / 20 ≤ ratio A := by
  have hn := h.one_le
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ha0 := (ratio_mem_unit hn A).1
  by_contra hc
  push Not at hc
  have h1 : Sn G p ≤ (((univ : Finset (Fin n)).powersetCard 4).card : ℝ) * ratio A ^ p := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun T hT =>
      Real.rpow_le_rpow (codeg_div_mem hn _).1 (codeg_le_a h (mem_powersetCard.1 hT).2) (by linarith)
  have h2 := mul_le_mul_of_nonneg_right (card_quads n) (show 0 ≤ ratio A ^ p from Real.rpow_nonneg ha0 _)
  have h3 : 24 * Sn G p / (n : ℝ) ^ 4 ≤ ratio A ^ p := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h4 : ratio A ^ p < (9 / 10 : ℝ) ^ p * (1 / 2) ^ p := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    exact Real.rpow_lt_rpow ha0 (by linarith) (by linarith)
  have h5 : (9 / 10 : ℝ) ^ p ≤ 9 / 10 := by
    calc (9 / 10 : ℝ) ^ p ≤ (9 / 10) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp
      _ = 9 / 10 := Real.rpow_one _
  have h6 : (0 : ℝ) < (1 / 2 : ℝ) ^ p := by positivity
  have h7 := mul_le_mul_of_nonneg_right h5 h6.le
  have h8 : ell P ≤ (1 / 2 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hpP
  have h9 := half_le_lam hp
  linarith

/-- The two inequalities with a rate. -/
theorem stab_core {P₀ P : ℝ} {Q : Set (ℝ × ℝ)} (hP₀ : 1 ≤ P₀) (hP : P₀ ≤ P) (hR : RangeOn Q)
    (hQ : ∀ p a : ℝ, P₀ ≤ p → p ≤ P → 0 < a → a ≤ 1 → (p, a) ∈ Q) :
    ∃ η₀ C : ℝ, 0 < η₀ ∧ 0 < C ∧ ∀ (n : ℕ) (G : KGraph 5 (Fin n)) (A : Finset (Fin n)), Setup G A → ∀ p ∈ Set.Icc P₀ P, epsn G p ≤ η₀ →
      (dist G (odd 5 A) : ℝ) ≤ C * epsn G p * (n : ℝ) ^ 5 ∧ 24 * lam 5 p - 24 * F 5 p (ratio A) ≤ C * epsn G p := by
  have hP1 : 1 ≤ P := hP₀.trans hP
  have hF : ∀ p ∈ Set.Icc P₀ P, FiveBoundAt p := fun p hp => boundOf p Q (hP₀.trans hp.1) hR fun a h0 h1 => hQ p a hp.1 hp.2 h0 h1
  obtain ⟨c, C₁, hc, hC₁, n₀, hR⟩ := hR
  obtain ⟨C₂, hC₂, hE⟩ := equalNear P hP1
  have hl := ell_pos P
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : ℝ, α₀ = (9 / 20) ^ P := ⟨_, rfl⟩
  have hα₀0 : 0 < α₀ := by rw [hα₀]; positivity
  have hα₀1 : α₀ ≤ 1 := by rw [hα₀]; exact Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = α₀ / 5 / (P + 2) := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by rw [hc₀]; positivity
  have hc₀1 : (P + 2) * c₀ = α₀ / 5 := by rw [hc₀]; field_simp
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 / c₀ ^ 4 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  have hK1 : K * c₀ ^ 4 = 1 := by rw [hK]; field_simp
  obtain ⟨C₃, hC₃⟩ : ∃ C₃, C₃ = (1 + C₁ * C₂ + C₁) / c := ⟨_, rfl⟩
  have hC₃0 : 0 < C₃ := by rw [hC₃]; positivity
  obtain ⟨C₄, hC₄⟩ : ∃ C₄, C₄ = 24 * C₃ + 16 := ⟨_, rfl⟩
  have hC₄0 : 0 < C₄ := by rw [hC₄]; positivity
  obtain ⟨C₅, hC₅⟩ : ∃ C₅, C₅ = 1 + ((P + 1) * K + 28 * P) * C₄ := ⟨_, rfl⟩
  have hC₅0 : 0 < C₅ := by rw [hC₅]; positivity
  obtain ⟨η₀, hη₀⟩ : ∃ η₀, η₀ = min (min (1 / 800) (1 / ((n₀ : ℝ) + 1))) (3 / 80 * ell P) := ⟨_, rfl⟩
  refine ⟨η₀, 24 * C₅ + ((K + 7) * C₄ + 3 * (5 * C₅ / α₀)), by rw [hη₀]; positivity, by positivity, ?_⟩
  intro n G A h p hpI hε
  have hp : 1 ≤ p := hP₀.trans hpI.1
  have hpP : p ≤ P := hpI.2
  have hn := h.one_le
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn4 : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
  have hn5 : (0 : ℝ) < (n : ℝ) ^ 5 := by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 24 * lam 5 p - 24 * G.S p / (n : ℝ) ^ (4 + p) := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by
    rw [hδ, sub_nonneg, div_le_iff₀ (by positivity)]
    have := hF p hpI n G h.indep
    linarith
  obtain ⟨ε, hεd⟩ : ∃ ε, ε = epsn G p := ⟨_, rfl⟩
  have hεe : ε = √δ + 1 / n := by rw [hεd, epsn, ← hδ]
  rw [← hεd] at hε ⊢
  have hs0 := Real.sqrt_nonneg δ
  have hi0 : 0 < 1 / (n : ℝ) := by positivity
  have hε0 : 0 < ε := by rw [hεe]; positivity
  have hε1 : ε ≤ 1 / 800 := hε.trans (by rw [hη₀]; exact (min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε ≤ 1 / ((n₀ : ℝ) + 1) := hε.trans (by rw [hη₀]; exact (min_le_left _ _).trans (min_le_right _ _))
  have hε3 : ε ≤ 3 / 80 * ell P := hε.trans (by rw [hη₀]; exact min_le_right _ _)
  have hsq : √δ * √δ = δ := Real.mul_self_sqrt hδ0
  have hδs : δ ≤ √δ := by nlinarith
  have hδε : δ ≤ ε := by rw [hεe]; linarith
  have hνε : 1 / (n : ℝ) ≤ ε := by rw [hεe]; linarith
  have hn₀ : n ≥ n₀ := by
    have h1 : 1 / (n : ℝ) ≤ 1 / ((n₀ : ℝ) + 1) := hνε.trans hε2
    rw [one_div_le_one_div hnR (by positivity)] at h1
    have : (n₀ : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have ha := ratio_mem_unit hn A
  have hr := hR p n hn₀ G A h (hQ _ _ hpI.1 hpP (ratio_pos h) ha.2) (C₂ * √δ) (by positivity)
    (hE p hp hpP (hF p hpI) n hn G h.indep δ hδ.symm (by linarith))
  have hm0 : 0 ≤ missing G A / (n : ℝ) ^ 5 := div_nonneg (missing_nonneg h) hn5.le
  have hm : missing G A / (n : ℝ) ^ 5 ≤ C₃ * ε := by
    rw [hC₃, div_mul_eq_mul_div, le_div_iff₀ hc]
    have h1 : C₁ * (C₂ * √δ + 1 / n) ≤ (C₁ * C₂ + C₁) * ε := by
      rw [hεe]
      have : 0 ≤ C₁ * √δ + C₁ * C₂ * (1 / n) := by positivity
      linarith
    linarith
  have hω : omega G A ≤ C₄ * ε := by
    unfold omega
    rw [hC₄]
    linarith
  have hω0 : 0 ≤ omega G A := by unfold omega; positivity
  have hSn : 24 * lam 5 p - 24 * Sn G p / (n : ℝ) ^ 4 = δ := by rw [hδ, S_div hn]
  have ha9 := ratio_ge h hp hpP (by rw [hSn]; linarith)
  have hα : α₀ ≤ ratio A ^ (p - 1) := by
    rw [hα₀]
    exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)).trans (Real.rpow_le_rpow (by norm_num) ha9 (by linarith))
  obtain ⟨μ, hμ0, h1, h2⟩ := core h hp ha9 hα₀0 hα₀1 hα hc₀0
    (by rw [← hc₀1]; exact mul_le_mul_of_nonneg_right (by linarith) hc₀0.le) hK1 (by linarith)
  have hFl := F_le_lam (k := 5) (show 0 < p by linarith) ha
  have h3 : ((p + 1) * K + 28 * p) * omega G A ≤ ((P + 1) * K + 28 * P) * (C₄ * ε) := by
    refine mul_le_mul ?_ hω hω0 (by positivity)
    have := mul_le_mul_of_nonneg_right hpP hK0.le
    linarith
  have h4 : α₀ / 5 * μ + (lam 5 p - F 5 p (ratio A)) ≤ C₅ * ε := by
    have e : 24 * Sn G p / (n : ℝ) ^ 4 = 24 * (Sn G p / (n : ℝ) ^ 4) := by ring
    rw [e] at hSn
    rw [hC₅]
    linarith
  have h5 : μ ≤ 5 * C₅ / α₀ * ε := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hα₀0]
    linarith
  have h6 : 0 ≤ α₀ / 5 * μ := by positivity
  constructor
  · rw [div_le_iff₀ hn5] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ hn5.le)
    have h7 := mul_le_mul_of_nonneg_left hω (show 0 ≤ K + 7 by positivity)
    have h8 : 0 ≤ C₅ * ε := by positivity
    linarith
  · have h7 : 0 ≤ ((K + 7) * C₄ + 3 * (5 * C₅ / α₀)) * ε := by positivity
    linarith

theorem stableLinearOf : StableLinearOf := by
  intro P₀ P Q hP₀ hR hQ
  rcases le_or_gt P₀ P with hP | hP
  · obtain ⟨η₀, C, hη₀, -, h⟩ := stab_core hP₀ hP hR hQ
    exact ⟨η₀, C, hη₀, h⟩
  · exact ⟨1, 1, one_pos, fun n G A _ p hp => absurd (hp.1.trans hp.2) (not_le.2 hP)⟩

end PowersFive
