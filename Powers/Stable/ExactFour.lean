import Powers.Stable.Near

/-!
# The exact result for 4-graphs from stability and the local comparison (Theorem thm:exact4)
-/

namespace Powers

open Finset

theorem eq_of_dist_zero {k n : ℕ} {G H : KGraph k (Fin n)} (h : dist G H = 0) : G = H := by
  rw [dist, card_eq_zero, symmDiff_eq_empty] at h
  exact KGraph.ext h

theorem dist_le_pow {n : ℕ} (G H : KGraph 4 (Fin n)) : (dist G H : ℝ) ≤ (n : ℝ) ^ 4 := by
  have h1 : symmDiff G.edges H.edges ⊆ (univ : Finset (Fin n)).powersetCard 4 := by
    intro e he
    refine mem_powersetCard.2 ⟨subset_univ _, ?_⟩
    rcases mem_symmDiff.1 he with ⟨h, -⟩ | ⟨h, -⟩
    · exact G.card_eq e h
    · exact H.card_eq e h
  have h2 := card_le_card h1
  rw [card_powersetCard, card_univ, Fintype.card_fin] at h2
  have h3 := choose_le n 4
  have h4 : (dist G H : ℝ) ≤ (n.choose 4 : ℝ) := by exact_mod_cast h2
  refine h4.trans (h3.trans (div_le_self (by positivity) ?_))
  norm_num [Nat.factorial]

/-- The comparison with the best odd 4-graph. -/
theorem compare_best (hSt : StableFour) (hL : LocalFour) {P : ℝ} (hP : 1 ≤ P) : ∃ (n₀ : ℕ) (c : ℝ), 0 < c ∧ ∀ n ≥ n₀, 1 ≤ n → ∀ p : ℝ, 1 ≤ p → p ≤ P →
    ∀ G : KGraph 4 (Fin n), G.IndepNbhds → ∃ R : Finset (Fin n), ∀ A' : Finset (Fin n), (∀ A'' : Finset (Fin n), (odd 4 A'').S p ≤ (odd 4 A').S p) →
      c * (n : ℝ) ^ (p - 1) * (dist G (odd 4 R) : ℝ) ≤ (odd 4 A').S p - G.S p := by
  obtain ⟨ε, c, n₁, hε, hc, hloc⟩ := hL P hP
  obtain ⟨δ₀, n₂, hδ₀, hst⟩ := hSt P hP ε hε
  obtain ⟨C, hC, hodd⟩ := exists_odd_ge (k := 4) (by norm_num) P
  obtain ⟨n₃, hn₃⟩ := exists_nat_ge (12 * C / δ₀)
  refine ⟨max (max n₁ n₂) n₃, min c (δ₀ / 12), by positivity, fun n hn hn1 p hp hpP G hG => ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn₁ : n ≥ n₁ := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn₂ : n ≥ n₂ := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn₃' : 12 * C / δ₀ ≤ n := hn₃.trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hP1 : (0 : ℝ) < (n : ℝ) ^ (p - 1) := by positivity
  rcases le_or_gt ((6 * lam 4 p - δ₀) * (n : ℝ) ^ (3 + p)) (6 * G.S p) with h | h
  · obtain ⟨A, -, hd, hα⟩ := hst p hp hpP n hn₂ G hG h
    obtain ⟨R, hR⟩ := hloc p hp hpP n hn₁ G A hG hα hd
    refine ⟨R, fun A' hA' => ?_⟩
    have h1 : min c (δ₀ / 12) * (n : ℝ) ^ (p - 1) * (dist G (odd 4 R) : ℝ) ≤ c * (n : ℝ) ^ (p - 1) * (dist G (odd 4 R) : ℝ) := by
      gcongr
      exact min_le_left _ _
    linarith [hA' R]
  · refine ⟨∅, fun A' hA' => ?_⟩
    obtain ⟨A, hA⟩ := hodd p hp hpP n hn1
    rw [show ((4 : ℕ) : ℝ) - 1 + p = 3 + p by norm_num, show ((4 : ℕ) : ℝ) - 2 + p = 2 + p by norm_num] at hA
    have h1 := hA' A
    have e1 : (n : ℝ) ^ (3 + p) = n * (n : ℝ) ^ (2 + p) := by
      rw [show 3 + p = (2 + p) + 1 by ring, Real.rpow_add_one hnR.ne']; ring
    have e2 : (n : ℝ) ^ (3 + p) = (n : ℝ) ^ (p - 1) * (n : ℝ) ^ 4 := by
      rw [show 3 + p = (p - 1) + ((4 : ℕ) : ℝ) by push_cast; ring, Real.rpow_add hnR, Real.rpow_natCast]
    have h2 : C * (n : ℝ) ^ (2 + p) ≤ δ₀ / 12 * (n : ℝ) ^ (3 + p) := by
      rw [e1, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ hδ₀] at hn₃'
      linarith
    have h3 : min c (δ₀ / 12) * (n : ℝ) ^ (p - 1) * (dist G (odd 4 ∅) : ℝ) ≤ δ₀ / 12 * (n : ℝ) ^ (3 + p) := by
      rw [e2, ← mul_assoc]
      have := dist_le_pow G (odd 4 ∅)
      gcongr
      exact min_le_right _ _
    linarith

theorem fourExact_of (hSt : StableFour) (hL : LocalFour) : FourExact := by
  intro P hP
  obtain ⟨n₀, c, hc, h⟩ := compare_best hSt hL hP
  refine ⟨max n₀ 1, 1 / c, fun n hn p hp hpP => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hP1 : (0 : ℝ) < (n : ℝ) ^ (p - 1) := by positivity
  have h := h n ((le_max_left _ _).trans hn) hn1 p hp hpP
  obtain ⟨Am, -, hAm⟩ := exists_max_image (univ : Finset (Finset (Fin n))) (fun A => (odd 4 A).S p) ⟨∅, mem_univ _⟩
  have hAm' : ∀ A'' : Finset (Fin n), (odd 4 A'').S p ≤ (odd 4 Am).S p := fun A'' => hAm A'' (mem_univ _)
  refine ⟨fun G => ⟨fun hG => ?_, ?_⟩, fun G hG => ?_⟩
  · obtain ⟨R, hR⟩ := h G hG.1
    have h1 := (hR Am hAm').trans (sub_nonpos.2 (hG.2 (odd 4 Am) (odd_indep 4 Am)))
    have h2 : (dist G (odd 4 R) : ℝ) ≤ 0 := by
      by_contra h3
      push Not at h3
      exact absurd h1 (not_le.2 (by positivity))
    have h3 : dist G (odd 4 R) = 0 := by exact_mod_cast le_antisymm h2 (Nat.cast_nonneg _)
    have h4 := eq_of_dist_zero h3
    exact ⟨R, h4, fun A' => h4 ▸ hG.2 (odd 4 A') (odd_indep 4 A')⟩
  · rintro ⟨A, rfl, hA⟩
    refine ⟨odd_indep 4 A, fun H hH => ?_⟩
    obtain ⟨R, hR⟩ := h H hH
    have h1 := hR A hA
    have h2 : 0 ≤ c * (n : ℝ) ^ (p - 1) * (dist H (odd 4 R) : ℝ) := by positivity
    linarith
  · obtain ⟨R, hR⟩ := h G hG
    refine ⟨R, fun A' hA' => ?_⟩
    have h1 := hR A' hA'
    have e : (n : ℝ) ^ (1 - p) = 1 / (n : ℝ) ^ (p - 1) := by
      rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg hnR.le, one_div]
    rw [e]
    have h2 : (dist G (odd 4 R) : ℝ) = 1 / c * (1 / (n : ℝ) ^ (p - 1)) * (c * (n : ℝ) ^ (p - 1) * (dist G (odd 4 R) : ℝ)) := by
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)

end Powers
