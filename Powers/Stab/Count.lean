import Powers.Stab.Edges

/-! # Linear stability for one position of `a` (Remark after Theorem 4.3) -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Powers.Stab

open Finset

variable {k n : ℕ}

theorem ratio_mul (hn : 1 ≤ n) (A : Finset (Fin n)) : ratio A * n = A.card := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold ratio; rw [Fintype.card_fin]; field_simp

theorem ratio_mem (hn : 1 ≤ n) (A : Finset (Fin n)) : ratio A ∈ Set.Icc (0 : ℝ) 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (A.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ A).trans_eq (Fintype.card_fin n)
  unfold ratio; rw [Fintype.card_fin]
  exact ⟨by positivity, (div_le_one hn0).2 h⟩

theorem card_compl_cast (A : Finset (Fin n)) : (((univ \ A).card : ℕ) : ℝ) = n - A.card := by
  have := card_sdiff_add_card_eq_card (subset_univ A)
  rw [card_univ, Fintype.card_fin] at this
  have h : (((univ \ A).card : ℕ) : ℝ) + A.card = n := by exact_mod_cast this
  linarith

/-- The sum of `d_A` over the even types. -/
theorem evenA_le {A BL : Finset (Fin n)} {G : KGraph k (Fin n)} (hk : 3 ≤ k) :
    (evenA G A : ℝ) ≤ ∑ T ∈ ((univ : Finset (Fin n)).powersetCard (k - 1)).filter
        (fun T => 2 ≤ typ A T ∧ Even (typ A T) ∧ Disjoint T BL), ((G.nbhd T ∩ A).card : ℝ) + BL.card * (n : ℝ) ^ (k - 2) * n := by
  set P := ((univ : Finset (Fin n)).powersetCard (k - 1)).filter (fun T => 2 ≤ typ A T ∧ Even (typ A T)) with hP
  have e : P.filter (fun T => Disjoint T BL) = ((univ : Finset (Fin n)).powersetCard (k - 1)).filter
      (fun T => 2 ≤ typ A T ∧ Even (typ A T) ∧ Disjoint T BL) := by
    rw [hP, filter_filter]; congr 1; ext T; simp [and_assoc]
  unfold evenA
  push_cast
  rw [← hP, ← sum_filter_add_sum_filter_not P fun T => Disjoint T BL, e]
  refine add_le_add le_rfl ?_
  have h1 : (P.filter fun T => ¬ Disjoint T BL).card ≤ BL.card * n ^ (k - 2) := by
    refine le_trans (card_le_card fun T hT => ?_) ((card_meet (k - 2) BL).trans_eq (by rw [Fintype.card_fin]))
    obtain ⟨h1, h2⟩ := mem_filter.1 hT
    refine mem_filter.2 ⟨?_, not_disjoint_iff_nonempty_inter.1 h2⟩
    have : k - 2 + 1 = k - 1 := by omega
    rw [this]; exact (mem_filter.1 h1).1
  calc _ ≤ ∑ _T ∈ P.filter (fun T => ¬ Disjoint T BL), (n : ℝ) := by
        refine sum_le_sum fun T _ => ?_
        exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin n)
    _ = ((P.filter fun T => ¬ Disjoint T BL).card : ℝ) * n := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr; exact_mod_cast h1

/-- The first part of the wrong edges. -/
theorem part_one {d b X L u p h2p : ℝ} (hd : 0 < d) (hb : 0 ≤ b) (hX : 0 ≤ X) (hL : 0 ≤ L) (hu : 0 < u) (hp : 1 ≤ p) (h2 : 0 < h2p)
    (hdu : h2p * u ≤ d ^ (p - 1)) (h : d ^ p * X ≤ (d - b) * L) : X ≤ 1 / h2p * (L / u) := by
  have e1 : d ^ p = d * d ^ (p - 1) := (mul_rpow_sub_one hd.le hp).symm
  have e2 : d * (d ^ (p - 1) * X) ≤ d * L := by
    rw [← mul_assoc, ← e1]
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hL)
  have e3 : d ^ (p - 1) * X ≤ L := le_of_mul_le_mul_left e2 hd
  have e4 : h2p * u * X ≤ L := (mul_le_mul_of_nonneg_right hdu hX).trans e3
  rw [div_mul_div_comm, one_mul, le_div_iff₀ (by positivity)]
  linarith

/-- The second part of the wrong edges. -/
theorem part_two {n d a ξ η bl N ch c₁ L u p h2p : ℝ} (hn : 0 < n) (hd : a * n = d) (h0 : 0 < c₁) (hη : 0 < η) (hbl : 0 ≤ bl)
    (hch0 : 0 ≤ ch) (hu : 0 < u) (hp : 1 ≤ p) (h2 : 0 < h2p) (hdu : h2p * u ≤ d ^ (p - 1)) (hξ : 1 - a + η ≤ ξ) (hξ1 : ξ ≤ 1)
    (hch : c₁ * N ≤ ch) (h : bl * (ch * (d ^ p - ((1 - ξ) * n) ^ p)) ≤ L) : bl * N * n ≤ 1 / (c₁ * (h2p * η)) * (L / u) := by
  have hv : (1 - ξ) * n ≤ d - η * n := by
    have := mul_le_mul_of_nonneg_right (show 1 - ξ ≤ a - η by linarith) hn.le
    linarith
  have hηn : 0 < η * n := by positivity
  have hv0 : 0 ≤ (1 - ξ) * n := mul_nonneg (by linarith) hn.le
  have e2 := rpow_sub_ge (u := d) (p := p) hv0 (by linarith) hp
  have e3 : h2p * u * (η * n) ≤ d ^ p - ((1 - ξ) * n) ^ p :=
    le_trans (mul_le_mul hdu (by linarith) hηn.le (le_trans (by positivity) hdu)) e2
  have e4 : c₁ * N * (h2p * u * (η * n)) ≤ ch * (d ^ p - ((1 - ξ) * n) ^ p) := mul_le_mul hch e3 (by positivity) hch0
  have e5 := (mul_le_mul_of_nonneg_left e4 hbl).trans h
  rw [div_mul_div_comm, one_mul, le_div_iff₀ (by positivity)]
  calc _ = bl * (c₁ * N * (h2p * u * (η * n))) := by ring
    _ ≤ _ := e5

/-- The sum of all parts. -/
theorem part_sum {dst X Y Z' R₁ R₂ R₃ R₄ L D' u : ℝ} (h : dst ≤ 2 * (X + Y) + Z' + R₄ * ((L + D') / u)) (hD : 0 ≤ D') (hu : 0 < u)
    (h1 : 0 ≤ R₁) (h2 : 0 ≤ R₂) (h3 : 0 ≤ R₃) (hX : X ≤ R₁ * (L / u)) (hY : Y ≤ R₂ * (L / u)) (hZ : Z' ≤ R₃ * (L / u)) :
    dst ≤ (2 * (R₁ + R₂) + R₃ + R₄) * ((L + D') / u) := by
  have hLD : L / u ≤ (L + D') / u := by gcongr; linarith
  have t1 := mul_le_mul_of_nonneg_left hLD h1
  have t2 := mul_le_mul_of_nonneg_left hLD h2
  have t3 := mul_le_mul_of_nonneg_left hLD h3
  rw [add_mul, add_mul, mul_assoc 2, add_mul]
  linarith

/-- The budget. -/
theorem budget {η L D' M K₂ N u dst K : ℝ} (hη : 0 < η) (hL : 0 ≤ L) (hD : 0 ≤ D') (hu : 0 < u) (hM : 0 ≤ M) (hK2 : 1 ≤ K₂) (hK : 0 ≤ K)
    (h : η * L + D' ≤ M + K₂ * (N * u)) (hd : dst ≤ K * ((L + D') / u)) :
    dst ≤ K * (1 / η + 1) * K₂ * (M * (1 / u) + N) := by
  have b7 : L + D' ≤ (1 / η + 1) * (η * L + D') := by
    have : (1 / η + 1) * (η * L + D') = L + D' + (η * L + 1 / η * D') := by field_simp; ring
    rw [this]
    have : 0 ≤ η * L + 1 / η * D' := by positivity
    linarith
  have b8 : (L + D') / u ≤ (1 / η + 1) * (K₂ * (M * (1 / u) + N)) := by
    rw [div_le_iff₀ hu]
    refine b7.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
    have : K₂ * (M * (1 / u) + N) * u = K₂ * M + K₂ * (N * u) := by field_simp
    rw [this]
    have := mul_le_mul_of_nonneg_right hK2 hM
    linarith
  calc _ ≤ K * ((L + D') / u) := hd
    _ ≤ K * ((1 / η + 1) * (K₂ * (M * (1 / u) + N))) := by gcongr
    _ = _ := by ring

theorem count_of (h1 : MainIneq) (h2 : MainParts) : CountStep := by
  intro k p η β hk hp hη hβ
  obtain ⟨c₁, hc₁, m₁, hm₁⟩ := choose_lower (k - 2) hη
  obtain ⟨c₃, hc₃, m₃, hm₃⟩ := choose_lower (k - 1) (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨h2p, hh2p⟩ : ∃ x : ℝ, x = (1 / 2 : ℝ) ^ (p - 1) := ⟨_, rfl⟩
  have h2p0 : 0 < h2p := hh2p ▸ Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨βp, hβp⟩ : ∃ x : ℝ, x = β ^ (p - 1) := ⟨_, rfl⟩
  have hβp0 : 0 < βp := hβp ▸ Real.rpow_pos_of_pos hβ _
  refine ⟨(2 * (1 / h2p + 1 / (c₁ * (h2p * η))) + 1 / (c₃ * βp) + 1 / βp) * (1 / η + 1) * (2 * (k : ℝ) ^ 2), max (max m₁ m₃) 1,
    fun n hn G A hS hB hb => ?_⟩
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
  have hmain := (h1 k n p ξ hk hp G A hS ha hξ1 hξ2).2 hθ1
  obtain ⟨BL, Z, -, -, hX1, hX2, hZ1, hZ2⟩ := h2 k n p ξ hk hp G A hS ha hξ1 hξ2 hθ2
  have hL0 := loss_nonneg hS (by omega) (show 0 ≤ p by linarith)
  have hF0 := deficit_nonneg G A p
  have hdist := dist_le hS (by omega) hp hBne hZ2
  have hE := evenA_le (A := A) (BL := BL) (G := G) hk
  rw [Fintype.card_fin] at hdist
  -- powers of `n`
  have hu0 : 0 < (n : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos hn0 _
  have hnp : (n : ℝ) ^ p = n * (n : ℝ) ^ (p - 1) := (mul_rpow_sub_one hn0.le hp).symm
  have hν : (n : ℝ) ^ (1 - p) = 1 / (n : ℝ) ^ (p - 1) := by rw [one_div, ← Real.rpow_neg hn0.le]; congr 1; ring
  have hDu : h2p * (n : ℝ) ^ (p - 1) ≤ (A.card : ℝ) ^ (p - 1) := by
    rw [hh2p, ← Real.mul_rpow (by norm_num) hn0.le]
    exact Real.rpow_le_rpow (by positivity) hD2 (by linarith)
  have hBu : βp * (n : ℝ) ^ (p - 1) ≤ (((univ \ A).card : ℕ) : ℝ) ^ (p - 1) := by
    rw [hβp, ← Real.mul_rpow hβ.le hn0.le]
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

end Powers.Stab
