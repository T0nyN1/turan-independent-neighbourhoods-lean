import Powers.Stab.Count

/-! # Linear stability (Theorem 4.3) -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Powers.Stab

open Finset

variable {k n : ℕ}

theorem setup_ratio_pos {G : KGraph k (Fin n)} {A : Finset (Fin n)} (h : Setup G A) (hn : 1 ≤ n) : 0 < ratio A := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : (0 : ℝ) < A.card := by exact_mod_cast h.pos.card_pos
  unfold ratio; rw [Fintype.card_fin]; positivity

theorem setup_ratio_lt {G : KGraph k (Fin n)} {A : Finset (Fin n)} (h : Setup G A) (hk : 2 ≤ k) (hn : 1 ≤ n) : ratio A < 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨T, hT, hA⟩ := h.nbhd
  obtain ⟨v, hv⟩ : T.Nonempty := card_pos.1 (by omega)
  have hvA : v ∉ A := fun h => notMem_of_mem_nbhd hT (hA ▸ h) hv
  have : A.card < n := by
    have := card_lt_card (ssubset_univ_iff.2 (show A ≠ univ from fun h => hvA (by rw [h]; exact mem_univ v)))
    rwa [card_univ, Fintype.card_fin] at this
  unfold ratio; rw [Fintype.card_fin, div_lt_one hn0]; exact_mod_cast this

theorem absurd_of {lamE S lam η E' n c : ℝ} (hE : 0 < E') (hl : lamE = lam * (n * E')) (hn : c < η / 2 * lam * n)
    (h1 : (1 - η / 2) * lamE ≤ S) (h2 : S ≤ (1 - η) * lamE + c * E') : False := by
  have h3 : η / 2 * lamE ≤ c * E' := by linarith
  have h4 : c * E' < η / 2 * lam * n * E' := mul_lt_mul_of_pos_right hn hE
  rw [hl] at h3
  linarith

theorem stab_of (h1 : Crude) (h2 : MainIneq) (h3 : CountStep) : StabStep := by
  intro k p η hk hp hη hadm
  have hlam := lam_pos hk hp
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hf : (0 : ℝ) < ((k - 1).factorial : ℝ) := by exact_mod_cast (k - 1).factorial_pos
  have hβ : 0 < ((k - 1).factorial : ℝ) * lam k p / (2 * k) := by positivity
  obtain ⟨C, n₁, h3⟩ := h3 k p η _ hk hp hη hβ
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (2 * (k : ℝ) ^ 2 / (η / 2 * lam k p))
  obtain ⟨n₃, hn₃⟩ := exists_nat_gt (2 * (k : ℝ) ^ 2 / (1 / 4 * lam k p))
  refine ⟨C, max (max n₁ n₂) (max n₃ 1), fun n hn G A hS hG => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hnn₁ : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnn₂ : (n₂ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hnn₃ : (n₃ : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hq2 := hn₂.trans_le hnn₂
  have hq3 := hn₃.trans_le hnn₃
  rw [div_lt_iff₀ (by positivity)] at hq2 hq3
  have hE' : 0 < (n : ℝ) ^ ((k : ℝ) - 2 + p) := Real.rpow_pos_of_pos hn0 _
  have hE : 0 < (n : ℝ) ^ ((k : ℝ) - 1 + p) := Real.rpow_pos_of_pos hn0 _
  have hstep := pow_step (k := k) hn1 p
  have ha := ratio_mem hn1 A
  have hl : lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) = lam k p * (n * (n : ℝ) ^ ((k : ℝ) - 2 + p)) := by rw [hstep]
  rw [mul_assoc] at hG
  have hB : CondB k p η (ratio A) := by
    rcases hadm (ratio A) (setup_ratio_pos hS hn1) (setup_ratio_lt hS (by omega) hn1) with hA | hB | hC
    · exfalso
      have e1 := h1 k n p hk hp G A hS
      have e2 := mul_le_mul_of_nonneg_right hA hE.le
      refine absurd_of (c := (k : ℝ) ^ 2) hE' hl (by nlinarith) hG (e1.trans ?_)
      linarith
    · exact hB
    · exfalso
      obtain ⟨ha2, ξ, hξ1, hξ2, hC⟩ := hC
      have e1 := (h2 k n p ξ hk hp G A hS ha2 hξ1 hξ2).1
      have e2 := mul_le_mul_of_nonneg_right hC hE.le
      refine absurd_of (c := 2 * (k : ℝ) ^ 2) hE' hl (by linarith) hG (e1.trans ?_)
      linarith
  have hb : ((k - 1).factorial : ℝ) * lam k p / (2 * k) ≤ 1 - ratio A := by
    refine b_ge hk hp ha ?_
    obtain ⟨ha2, ξ, hξ1, hξ2, hξ3, hξ4, hθ⟩ := hB
    have hη2 : η ≤ 1 / 2 := by linarith [ha.2]
    have e1 := (h2 k n p ξ hk hp G A hS ha2 hξ1 hξ2).2 (by linarith)
    have hL := loss_nonneg hS (by omega) (show 0 ≤ p by linarith)
    have hF := deficit_nonneg G A p
    have e2 : 0 ≤ (1 - θ k p (ratio A) ξ) * loss G A p := mul_nonneg (by linarith) hL
    by_contra hcon
    rw [not_le] at hcon
    have e3 := mul_lt_mul_of_pos_right hcon hE
    have e4 : 2 * (k : ℝ) ^ 2 * (n : ℝ) ^ ((k : ℝ) - 2 + p) < 1 / 4 * lam k p * (n * (n : ℝ) ^ ((k : ℝ) - 2 + p)) := by
      have := mul_lt_mul_of_pos_right hq3 hE'
      linarith
    have e5 : η / 2 * (lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p)) ≤ 1 / 4 * (lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [← hstep] at e4
    linarith
  exact ⟨hB, hb, h3 n hnn₁ G A hS hB hb⟩

end Powers.Stab
