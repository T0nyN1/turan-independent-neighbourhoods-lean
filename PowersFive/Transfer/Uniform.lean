import PowersFive.Steps
import Powers.Stab

/-!
# Linear stability for admissible pairs, with constants that do not depend on the exponent in `[1, P]`

`count_uniform` repeats the proof of `Powers.Stab.count_of`: there the exponent enters only by `(1/2) ^ (p - 1)` and `β ^ (p - 1)`, which are replaced here by
their smallest values. `stab_uniform` is `Powers.Stab.stab_of` with `λ_{k,P} ≤ λ_{k,p}` in all smallness conditions.
-/

namespace PowersFive.Tr

open Finset Powers Powers.Stab

/-- `CountStep` with constants that do not depend on `p ∈ [1, P]`. -/
theorem count_uniform {k : ℕ} {P η β : ℝ} (hk : 3 ≤ k) (hη : 0 < η) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ (C : ℝ) (n₁ : ℕ), 0 ≤ C ∧ ∀ n ≥ n₁, ∀ p : ℝ, 1 ≤ p → p ≤ P → ∀ (G : KGraph k (Fin n)) (A : Finset (Fin n)),
      Setup G A → CondB k p η (ratio A) → β ≤ 1 - ratio A →
        (dist G (odd k A) : ℝ) ≤
          C * (max (lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) - G.S p) 0 * (n : ℝ) ^ (1 - p) + (n : ℝ) ^ (k - 1)) := by
  obtain ⟨c₁, hc₁, m₁, hm₁⟩ := choose_lower (k - 2) hη
  obtain ⟨c₃, hc₃, m₃, hm₃⟩ := choose_lower (k - 1) (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨h2p, hh2p⟩ : ∃ x : ℝ, x = (1 / 2 : ℝ) ^ (P - 1) := ⟨_, rfl⟩
  have h2p0 : 0 < h2p := hh2p ▸ Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨βp, hβp⟩ : ∃ x : ℝ, x = β ^ (P - 1) := ⟨_, rfl⟩
  have hβp0 : 0 < βp := hβp ▸ Real.rpow_pos_of_pos hβ _
  refine ⟨(2 * (1 / h2p + 1 / (c₁ * (h2p * η))) + 1 / (c₃ * βp) + 1 / βp) * (1 / η + 1) * (2 * (k : ℝ) ^ 2), max (max m₁ m₃) 1,
    by positivity, fun n hn p hp hpP G A hS hB hb => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hnm₁ : m₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnm₃ : m₃ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨ha, ξ, hξ1, hξ2, hξ3, hξ4, hθ⟩ := hB
  have hD : ratio A * n = A.card := ratio_mul hn1 A
  have ha01 := ratio_mem hn1 A
  have hBc : (((univ \ A).card : ℕ) : ℝ) = (1 - ratio A) * n := by rw [card_compl_cast, ← hD]; ring
  have hD2 : 1 / 2 * (n : ℝ) ≤ A.card := by rw [← hD]; gcongr
  have hD0 : (0 : ℝ) < A.card := lt_of_lt_of_le (by positivity) hD2
  have hBn : β * n ≤ (((univ \ A).card : ℕ) : ℝ) := by rw [hBc]; gcongr
  have hB0 : (0 : ℝ) < (((univ \ A).card : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hBn
  have hBne : (univ \ A).Nonempty := card_pos.1 (by exact_mod_cast hB0)
  have hθ1 : θ k p (ratio A) ξ ≤ 1 := by linarith
  have hθ2 : θ₂ k p (ratio A) ξ ≤ 1 := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hθ1
  have hmain := (mainIneq k n p ξ hk hp G A hS ha hξ1 hξ2).2 hθ1
  obtain ⟨BL, Z, -, -, hX1, hX2, hZ1, hZ2⟩ := mainParts k n p ξ hk hp G A hS ha hξ1 hξ2 hθ2
  have hL0 := loss_nonneg hS (by omega) (show 0 ≤ p by linarith)
  have hF0 := Powers.deficit_nonneg G A p
  have hdist := dist_le hS (by omega) hp hBne hZ2
  have hE := evenA_le (A := A) (BL := BL) (G := G) hk
  rw [Fintype.card_fin] at hdist
  -- powers of `n`
  have hu0 : 0 < (n : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos hn0 _
  have hnp : (n : ℝ) ^ p = n * (n : ℝ) ^ (p - 1) := (mul_rpow_sub_one hn0.le hp).symm
  have hν : (n : ℝ) ^ (1 - p) = 1 / (n : ℝ) ^ (p - 1) := by rw [one_div, ← Real.rpow_neg hn0.le]; congr 1; ring
  have hDu : h2p * (n : ℝ) ^ (p - 1) ≤ (A.card : ℝ) ^ (p - 1) := by
    have h0 : h2p ≤ (1 / 2 : ℝ) ^ (p - 1) := by
      rw [hh2p]; exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    refine (mul_le_mul_of_nonneg_right h0 hu0.le).trans ?_
    rw [← Real.mul_rpow (by norm_num) hn0.le]
    exact Real.rpow_le_rpow (by positivity) hD2 (by linarith)
  have hBu : βp * (n : ℝ) ^ (p - 1) ≤ (((univ \ A).card : ℕ) : ℝ) ^ (p - 1) := by
    have h0 : βp ≤ β ^ (p - 1) := by
      rw [hβp]; exact Real.rpow_le_rpow_of_exponent_ge hβ hβ1 (by linarith)
    refine (mul_le_mul_of_nonneg_right h0 hu0.le).trans ?_
    rw [← Real.mul_rpow hβ.le hn0.le]
    exact Real.rpow_le_rpow (by positivity) hBn (by linarith)
  have hk1 : (n : ℝ) ^ (k - 1) = (n : ℝ) ^ (k - 2) * n := by
    rw [← pow_succ]; congr 1; omega
  have hξ1' : ξ ≤ 1 := by linarith [ha01.2]
  have b1 := part_one hD0 hB0.le (sum_nonneg fun _ _ => Nat.cast_nonneg _) hL0 hu0 hp h2p0 hDu hX1
  have hξn : η * n ≤ ⌈ξ * n⌉₊ := le_trans (mul_le_mul_of_nonneg_right (by linarith [ha01.2]) hn0.le) (Nat.le_ceil _)
  have b2 := part_two hn0 hD hc₁ hη (Nat.cast_nonneg BL.card) (Nat.cast_nonneg _) hu0 hp h2p0 hDu hξ3 hξ1'
    (hm₁ n hnm₁ _ hξn) hX2
  have b3 : (Z.card : ℝ) * (n : ℝ) ^ (k - 1) ≤ 1 / (c₃ * βp) * (loss G A p / (n : ℝ) ^ (p - 1)) := by
    have e1 := hm₃ n hnm₃ _ hD2
    have e2 : c₃ * (n : ℝ) ^ (k - 1) * Z.card * (βp * (n : ℝ) ^ (p - 1)) ≤ loss G A p := by
      refine le_trans ?_ hZ1
      gcongr
    rw [div_mul_div_comm, one_mul, le_div_iff₀ (by positivity)]
    calc _ = c₃ * (n : ℝ) ^ (k - 1) * Z.card * (βp * (n : ℝ) ^ (p - 1)) := by ring
      _ ≤ _ := e2
  have b4 : (loss G A p + deficit G A p) / (((univ \ A).card : ℕ) : ℝ) ^ (p - 1) ≤
      1 / βp * ((loss G A p + deficit G A p) / (n : ℝ) ^ (p - 1)) := by
    rw [div_mul_div_comm, one_mul]
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) hBu
  have b5 := part_sum (dst := (dist G (odd k A) : ℝ)) (hdist.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hE two_pos.le) le_rfl) b4))
    hF0 hu0 (by positivity) (by positivity) (by positivity) b1 b2 b3
  have b6 : η * loss G A p + deficit G A p ≤ max (lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) - G.S p) 0 +
      2 * (k : ℝ) ^ 2 * ((n : ℝ) ^ (k - 1) * (n : ℝ) ^ (p - 1)) := by
    have e1 : (n : ℝ) ^ ((k : ℝ) - 2 + p) = (n : ℝ) ^ (k - 1) * (n : ℝ) ^ (p - 1) := by
      rw [pow_split_two (by omega) hn1, hnp, hk1]; ring
    rw [e1] at hmain
    have e2 : F k p (ratio A) * (n : ℝ) ^ ((k : ℝ) - 1 + p) ≤ lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) :=
      mul_le_mul_of_nonneg_right (F_le_lam (by linarith) ha01) (Real.rpow_nonneg hn0.le _)
    have e3 : η * loss G A p ≤ (1 - θ k p (ratio A) ξ) * loss G A p := mul_le_mul_of_nonneg_right (by linarith) hL0
    have e4 := le_max_left (lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) - G.S p) 0
    linarith
  have hk2 : (1 : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have := one_le_pow₀ (n := 2) this
    linarith
  rw [hν]
  exact budget hη hL0 hF0 hu0 (le_max_right _ _) hk2 (by positivity) b6 b5

/-- `StabStep` with constants that do not depend on `p ∈ [P₀, P]`; the pairs are admissible with the same margin. -/
theorem stab_uniform {k : ℕ} {P₀ P η : ℝ} (hk : 3 ≤ k) (hP₀ : 1 ≤ P₀) (hη : 0 < η) (hP : P₀ ≤ P) (hadm : ∀ p : ℝ, P₀ ≤ p → p ≤ P → Adm k p η) :
    ∃ (C : ℝ) (n₁ : ℕ), 0 ≤ C ∧ ∀ n ≥ n₁, ∀ p : ℝ, P₀ ≤ p → p ≤ P → ∀ (G : KGraph k (Fin n)) (A : Finset (Fin n)),
      Setup G A → (1 - η / 2) * lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) ≤ G.S p →
        CondB k p η (ratio A) ∧ ((k - 1).factorial : ℝ) * lam k p / (2 * k) ≤ 1 - ratio A ∧
        lam k p - F k p (ratio A) ≤ (lam k p - G.S p / (n : ℝ) ^ ((k : ℝ) - 1 + p)) + 2 * (k : ℝ) ^ 2 / n ∧
        (dist G (odd k A) : ℝ) ≤
          C * (max (lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) - G.S p) 0 * (n : ℝ) ^ (1 - p) + (n : ℝ) ^ (k - 1)) := by
  have hP1 : 1 ≤ P := hP₀.trans hP
  have hlP := lam_pos hk hP1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hf : (0 : ℝ) < ((k - 1).factorial : ℝ) := by exact_mod_cast (k - 1).factorial_pos
  obtain ⟨β, hβe⟩ : ∃ β, β = ((k - 1).factorial : ℝ) * lam k P / (2 * k) := ⟨_, rfl⟩
  have hβ : 0 < β := by rw [hβe]; positivity
  have hβ1 : β ≤ 1 := by
    rw [hβe, div_le_one (by linarith)]
    linarith [lam_le_half hk hP1]
  obtain ⟨C, n₁, hC, h3⟩ := count_uniform (P := P) hk hη hβ hβ1
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (2 * (k : ℝ) ^ 2 / (η / 2 * lam k P))
  obtain ⟨n₃, hn₃⟩ := exists_nat_gt (2 * (k : ℝ) ^ 2 / (1 / 4 * lam k P))
  refine ⟨C, max (max n₁ n₂) (max n₃ 1), hC, fun n hn p hpP₀ hpP G A hS hG => ?_⟩
  have hp : 1 ≤ p := hP₀.trans hpP₀
  have hlam := lam_pos hk hp
  have hlam' : lam k P ≤ lam k p := lam_anti hp hpP
  have hn1 : 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hnn₁ : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnn₂ : (n₂ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hnn₃ : (n₃ : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hq2 := hn₂.trans_le hnn₂
  have hq3 := hn₃.trans_le hnn₃
  rw [div_lt_iff₀ (by positivity)] at hq2 hq3
  have hq2 : 2 * (k : ℝ) ^ 2 < η / 2 * lam k p * n := by
    have : η / 2 * lam k P * n ≤ η / 2 * lam k p * n := by gcongr
    linarith
  have hq3 : 2 * (k : ℝ) ^ 2 < 1 / 4 * lam k p * n := by
    have : 1 / 4 * lam k P * n ≤ 1 / 4 * lam k p * n := by gcongr
    linarith
  have hE' : 0 < (n : ℝ) ^ ((k : ℝ) - 2 + p) := Real.rpow_pos_of_pos hn0 _
  have hE : 0 < (n : ℝ) ^ ((k : ℝ) - 1 + p) := Real.rpow_pos_of_pos hn0 _
  have hstep := pow_step (k := k) hn1 p
  have ha := ratio_mem hn1 A
  have hl : lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) = lam k p * (n * (n : ℝ) ^ ((k : ℝ) - 2 + p)) := by rw [hstep]
  rw [mul_assoc] at hG
  have hB : CondB k p η (ratio A) := by
    rcases hadm p hpP₀ hpP (ratio A) (setup_ratio_pos hS hn1) (setup_ratio_lt hS (by omega) hn1) with hA | hB | hC
    · exfalso
      have e1 := crude k n p hk hp G A hS
      have e2 := mul_le_mul_of_nonneg_right hA hE.le
      refine absurd_of (c := (k : ℝ) ^ 2) hE' hl (by nlinarith) hG (e1.trans ?_)
      linarith
    · exact hB
    · exfalso
      obtain ⟨ha2, ξ, hξ1, hξ2, hC⟩ := hC
      have e1 := (mainIneq k n p ξ hk hp G A hS ha2 hξ1 hξ2).1
      have e2 := mul_le_mul_of_nonneg_right hC hE.le
      refine absurd_of (c := 2 * (k : ℝ) ^ 2) hE' hl (by linarith) hG (e1.trans ?_)
      linarith
  have hF1 : G.S p ≤ F k p (ratio A) * (n : ℝ) ^ ((k : ℝ) - 1 + p) + 2 * (k : ℝ) ^ 2 * (n : ℝ) ^ ((k : ℝ) - 2 + p) := by
    obtain ⟨ha2, ξ, hξ1, hξ2, hξ3, hξ4, hθ⟩ := hB
    have e1 := (mainIneq k n p ξ hk hp G A hS ha2 hξ1 hξ2).2 (by linarith)
    have hL := loss_nonneg hS (by omega) (show 0 ≤ p by linarith)
    have hF := Powers.deficit_nonneg G A p
    have e2 : 0 ≤ (1 - θ k p (ratio A) ξ) * loss G A p := mul_nonneg (by linarith) hL
    linarith
  have hb : ((k - 1).factorial : ℝ) * lam k p / (2 * k) ≤ 1 - ratio A := by
    refine b_ge hk hp ha ?_
    obtain ⟨ha2, ξ, hξ1, hξ2, hξ3, hξ4, hθ⟩ := hB
    have hη2 : η ≤ 1 / 2 := by linarith [ha.2]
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
  have hb' : β ≤ 1 - ratio A := by
    refine le_trans ?_ hb
    rw [hβe]; gcongr
  refine ⟨hB, hb, ?_, h3 n hnn₁ p hp hpP G A hS hB hb'⟩
  have e1 : G.S p / (n : ℝ) ^ ((k : ℝ) - 1 + p) ≤ F k p (ratio A) + 2 * (k : ℝ) ^ 2 / n := by
    rw [div_le_iff₀ hE]
    refine hF1.trans (le_of_eq ?_)
    rw [add_mul, hstep]
    field_simp
  linarith

end PowersFive.Tr
