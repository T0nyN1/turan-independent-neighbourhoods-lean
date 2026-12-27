import Powers.Stab.Compare

/-!
# The exact result for admissible pairs (Theorem 4.5), for all exponents `p ≥ 1`
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Powers.Stab

open Finset

variable {k : ℕ}

/-- The arithmetic of `slack`: `u = a ^ p`, `X = x₁ ^ p`, `W = (η + x₂) ^ p`, `q = k - 2`. -/
theorem slack_core {q p η a s x₂ u X W Y τ : ℝ} (hq : 1 ≤ q) (hp : 1 ≤ p) (hη : 0 < η) (hη1 : η ≤ 1 / 2) (ha : 2 / 3 ≤ a) (ha1 : a ≤ 1)
    (hs : 0 < s) (hτ : 0 < τ) (hs1 : (q + 2 + 2 * p) * s < η * τ) (hx₂ : x₂ ≤ 1 - a + s) (hu0 : 0 ≤ u) (hu : u ≤ 1) (hY0 : 0 < Y) (hY1 : Y ≤ 1)
    (h1 : q * (1 - a) * u ≤ 2 * (1 - η) * (2 * a - 1) * Y) (h2 : τ ≤ q * (1 - a) * u) (hX : u - p * s - W ≤ X - W)
    (hW : Y ≤ u - W) : x₂ < a ∧ q * u * x₂ < 2 * (X - W) * (a - x₂) := by
  have hA0 : 0 < 2 * a - 1 := by linarith
  have hAY0 : 0 < (2 * a - 1) * Y := mul_pos hA0 hY0
  have h3 : τ ≤ 2 * ((2 * a - 1) * Y) := by
    have : 0 ≤ η * ((2 * a - 1) * Y) := by positivity
    linarith
  have h4 : τ ≤ 2 * Y := by
    have : (2 * a - 1) * Y ≤ 1 * Y := mul_le_mul_of_nonneg_right (by linarith) hY0.le
    linarith
  have h5 : τ ≤ 2 * (2 * a - 1) := by
    have : (2 * a - 1) * Y ≤ (2 * a - 1) * 1 := mul_le_mul_of_nonneg_left hY1 hA0.le
    linarith
  have hητ : η * τ ≤ 1 / 2 * τ := mul_le_mul_of_nonneg_right hη1 hτ.le
  have hps : 0 ≤ p * s := by positivity
  have hqs : 0 ≤ q * s := by positivity
  have hs2 : s ≤ p * s := by have := mul_le_mul_of_nonneg_right hp hs.le; linarith
  have hsum : q * s + 2 * s + 2 * (p * s) < η * τ := by linarith
  have hxa : x₂ < a := by linarith
  refine ⟨hxa, ?_⟩
  have h9 : (Y - p * s) * (2 * a - 1 - s) ≤ (X - W) * (a - x₂) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h10 : q * u * x₂ ≤ q * (1 - a) * u + q * s := by
    have e1 : q * u * x₂ ≤ q * u * (1 - a + s) := mul_le_mul_of_nonneg_left hx₂ (by positivity)
    have e2 : q * s * u ≤ q * s * 1 := mul_le_mul_of_nonneg_left hu hqs
    linarith
  have h11 : (2 * a - 1) * Y - s - p * s ≤ (Y - p * s) * (2 * a - 1 - s) := by
    have e1 : Y * s ≤ 1 * s := mul_le_mul_of_nonneg_right hY1 hs.le
    have e2 : p * s * (2 * a - 1) ≤ p * s * 1 := mul_le_mul_of_nonneg_left (by linarith) hps
    have e3 : 0 ≤ p * s * s := by positivity
    have : (Y - p * s) * (2 * a - 1 - s) = (2 * a - 1) * Y - Y * s - p * s * (2 * a - 1) + p * s * s := by ring
    rw [this]; linarith
  have h12 : η * τ ≤ η * (2 * ((2 * a - 1) * Y)) := mul_le_mul_of_nonneg_left h3 hη.le
  linarith

/-- The inequality between the prices, scaled by `n`: condition (B) has room for a small error `s`. -/
theorem slack {p η β a s x₁ x₂ : ℝ} (hk : 3 ≤ k) (hp : 1 ≤ p) (hη : 0 < η) (hβ : 0 < β) (ha1 : a ≤ 1) (h : CondB k p η a) (hb : β ≤ 1 - a)
    (hs : 0 < s) (hs1 : ((k : ℝ) + 2 * p) * s < η * (β * (2 / 3) ^ p)) (hx₁ : a - s ≤ x₁) (hx₂0 : 0 ≤ x₂) (hx₂ : x₂ ≤ 1 - a + s) :
    x₂ < a ∧ ((k : ℝ) - 2) * a ^ p * x₂ < 2 * (x₁ ^ p - (η + x₂) ^ p) * (a - x₂) := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have ha := two_thirds hη h
  obtain ⟨-, ξ, hξ1, hξ2, hξ3, hξ4, hθ⟩ := h
  have hθ2 : θ₂ k p a ξ ≤ 1 - η := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hθ
  have ha0 : 0 < a := by linarith
  have hη1 : η ≤ 1 / 2 := by linarith
  obtain ⟨Y, hY⟩ : ∃ Y, Y = a ^ p - (ξ + (1 - a)) ^ p := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = β * (2 / 3 : ℝ) ^ p := ⟨_, rfl⟩
  rw [← hτ] at hs1
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hap : (2 / 3 : ℝ) ^ p ≤ a ^ p := rpow_mono (by norm_num) ha (by linarith)
  have hap1 : a ^ p ≤ 1 := Real.rpow_le_one ha0.le ha1 (by linarith)
  have h23 : (2 / 3 : ℝ) ^ p ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
  have hap0 : 0 < a ^ p := Real.rpow_pos_of_pos ha0 _
  have hw0 : 0 ≤ (ξ + (1 - a)) ^ p := Real.rpow_nonneg (by linarith) _
  have hY1 : Y ≤ 1 := by linarith
  have hY0 : 0 < Y := by
    have := Real.rpow_lt_rpow (show 0 ≤ ξ + (1 - a) by linarith) (show ξ + (1 - a) < a by linarith) (show 0 < p by linarith)
    linarith
  -- condition (B)
  have h1 : ((k : ℝ) - 2) * (1 - a) * a ^ p ≤ 2 * (1 - η) * (2 * a - 1) * Y := by
    have e1 : 1 - ((ξ + (1 - a)) / a) ^ p = Y / a ^ p := by
      rw [Real.div_rpow (by linarith) ha0.le, hY]; field_simp
    unfold θ₂ at hθ2
    rw [e1, one_div_div, div_mul_div_comm, div_le_iff₀ (mul_pos (by linarith) hY0)] at hθ2
    linarith
  have h2 : τ ≤ ((k : ℝ) - 2) * (1 - a) * a ^ p := by
    have e1 : 1 * β ≤ ((k : ℝ) - 2) * (1 - a) := mul_le_mul (by linarith) hb hβ.le (by linarith)
    rw [hτ]
    exact mul_le_mul (by linarith) hap (by positivity) (by linarith)
  have hτβ : τ ≤ β * 1 := by rw [hτ]; exact mul_le_mul_of_nonneg_left h23 hβ.le
  have hsβ : s ≤ β := by
    have e1 : 1 * s ≤ ((k : ℝ) + 2 * p) * s := mul_le_mul_of_nonneg_right (by linarith) hs.le
    have e2 : η * τ ≤ 1 * τ := mul_le_mul_of_nonneg_right (by linarith) hτ0.le
    linarith
  -- the two powers
  have h7 : a ^ p - p * s ≤ x₁ ^ p := by
    have has : 0 ≤ a - s := by
      have e1 : 2 * s ≤ ((k : ℝ) + 2 * p) * s := mul_le_mul_of_nonneg_right (by linarith) hs.le
      have e2 : η * τ ≤ 1 / 2 * τ := mul_le_mul_of_nonneg_right hη1 hτ0.le
      linarith
    have e1 := rpow_sub_le (u := a) (v := a - s) (p := p) has (by linarith) hp
    have e2 : a ^ (p - 1) ≤ 1 := Real.rpow_le_one ha0.le ha1 (by linarith)
    have e3 : p * a ^ (p - 1) * (a - (a - s)) ≤ p * s := by
      have h0 : p * s * a ^ (p - 1) ≤ p * s * 1 := mul_le_mul_of_nonneg_left e2 (by positivity)
      have : p * a ^ (p - 1) * (a - (a - s)) = p * s * a ^ (p - 1) := by ring
      linarith
    have e4 : (a - s) ^ p ≤ x₁ ^ p := rpow_mono has hx₁ (by linarith)
    linarith
  have h8 : (η + x₂) ^ p ≤ (ξ + (1 - a)) ^ p := rpow_mono (by linarith) (by linarith) (by linarith)
  exact slack_core (by linarith) hp hη hη1 ha ha1 hs hτ0 (by linarith) hx₂ hap0.le hap1 hY0 hY1 h1 h2 (by linarith) (by linarith)

/-- The inequality between the prices. -/
theorem prices {p η β n D M m₂ L : ℝ} (hk : 3 ≤ k) (hp : 1 ≤ p) (hη : 0 < η) (hβ : 0 < β) (hn : 0 < n) (hD0 : 0 ≤ D) (hDn : D ≤ n)
    (h : CondB k p η (D / n)) (hb : β ≤ 1 - D / n) (hL : 0 < L) (hL1 : ((k : ℝ) + 2 * p) * L < η * (β * (2 / 3) ^ p) * n) (hM0 : 0 ≤ M)
    (hM : D - L ≤ M) (hm0 : 0 < m₂) (hm : m₂ ≤ n - D + L) :
    m₂ < D ∧ (η * n + m₂) ^ p ≤ M ^ p ∧ ((k : ℝ) - 2) * (D ^ p / (D - m₂)) < 2 * ((M ^ p - (η * n + m₂) ^ p) / m₂) := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨h1, h2⟩ := slack (s := L / n) (x₁ := M / n) (x₂ := m₂ / n) hk hp hη hβ ((div_le_one hn).2 hDn) h hb (by positivity)
    (by rw [← mul_div_assoc, div_lt_iff₀ hn]; exact hL1) (by rw [← sub_div]; gcongr) (by positivity)
    (by rw [show 1 - D / n + L / n = (n - D + L) / n by field_simp]; gcongr)
  have hmD : m₂ < D := by rwa [div_lt_div_iff_of_pos_right hn] at h1
  have hDm : 0 < D - m₂ := by linarith
  have hnp : 0 < n ^ p := Real.rpow_pos_of_pos hn _
  have e1 : η + m₂ / n = (η * n + m₂) / n := by field_simp
  rw [e1, Real.div_rpow hD0 hn.le, Real.div_rpow hM0 hn.le, Real.div_rpow (by positivity) hn.le] at h2
  have h3 : ((k : ℝ) - 2) * D ^ p * m₂ < 2 * (M ^ p - (η * n + m₂) ^ p) * (D - m₂) := by
    have e2 : ((k : ℝ) - 2) * (D ^ p / n ^ p) * (m₂ / n) = ((k : ℝ) - 2) * D ^ p * m₂ / (n ^ p * n) := by field_simp
    have e3 : 2 * (M ^ p / n ^ p - (η * n + m₂) ^ p / n ^ p) * (D / n - m₂ / n) = 2 * (M ^ p - (η * n + m₂) ^ p) * (D - m₂) / (n ^ p * n) := by
      field_simp
    rw [e2, e3] at h2
    exact (div_lt_div_iff_of_pos_right (by positivity)).1 h2
  have h4 : 0 ≤ ((k : ℝ) - 2) * D ^ p * m₂ := mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hD0 _)) hm0.le
  refine ⟨hmD, ?_, ?_⟩
  · by_contra hcon
    have : 2 * (M ^ p - (η * n + m₂) ^ p) * (D - m₂) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hDm.le
    linarith
  · rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ hDm hm0]
    exact h3

/-- The final step for one `k`-graph, with all smallness conditions as hypotheses. -/
theorem exact_one (hk : 3 ≤ k) {n : ℕ} (hn : 1 ≤ n) {p η β K ε c₁ c₂ c₃ : ℝ} (hp : 1 ≤ p) (hη : 0 < η) (hβ : 0 < β) (hK : 0 ≤ K)
    {G : KGraph k (Fin n)} (hG : G.Best p) {A V₁ : Finset (Fin n)} (hmax : ∀ T : Finset (Fin n), T.card + 1 = k → (G.nbhd T).card ≤ A.card)
    (hB : CondB k p η (ratio A)) (hb : β ≤ 1 - ratio A) (hAV : ((symmDiff A V₁).card : ℝ) ≤ K)
    (hdz : ∀ z, (dz G (odd k V₁) z : ℝ) ≤ ε * (n : ℝ) ^ (k - 1))
    (h1 : ∀ m : ℕ, η * n ≤ m → c₁ * (n : ℝ) ^ (k - 1) ≤ m.choose (k - 1)) (h2 : ∀ m : ℕ, 1 / 2 * (n : ℝ) ≤ m → c₂ * (n : ℝ) ^ (k - 1) ≤ m.choose (k - 1))
    (h3 : ∀ m : ℕ, 1 / 2 * (n : ℝ) ≤ m → c₃ * (n : ℝ) ^ (k - 2) ≤ m.choose (k - 2)) (hc₃ : 0 < c₃) (hε1 : ε < c₁) (hε2 : k * ε < c₂)
    (hε3 : k * ε * n + k < β / 2 * c₃ * n) (hL : ((k : ℝ) + 2 * p) * (K + k) < η * (β * (2 / 3) ^ p) * n) (hK1 : K ≤ β / 2 * n) (hK2 : K + k ≤ n / 6) :
    G = odd k V₁ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hD := ratio_mul hn A
  have ha := ratio_mem hn A
  have hDn : (A.card : ℝ) ≤ n := by rw [← hD]; nlinarith [ha.2]
  have hD23 : 2 / 3 * (n : ℝ) ≤ A.card := by rw [← hD]; exact mul_le_mul_of_nonneg_right (two_thirds hη hB) hn0.le
  have hDb : β * n ≤ n - A.card := by rw [← hD]; nlinarith
  have hcomp := card_compl_cast V₁
  -- the sizes of the parts
  have hm1 : (A.card : ℝ) ≤ V₁.card + K := by
    have : A.card ≤ V₁.card + (symmDiff A V₁).card := by
      refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
      by_cases h : x ∈ V₁
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_symmDiff.2 (Or.inl ⟨hx, h⟩))
    have : (A.card : ℝ) ≤ V₁.card + (symmDiff A V₁).card := by exact_mod_cast this
    linarith
  have hm1' : (V₁.card : ℝ) ≤ A.card + K := by
    have : V₁.card ≤ A.card + (symmDiff A V₁).card := by
      refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
      by_cases h : x ∈ A
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_symmDiff.2 (Or.inr ⟨hx, h⟩))
    have : (V₁.card : ℝ) ≤ A.card + (symmDiff A V₁).card := by exact_mod_cast this
    linarith
  have hV1 : 1 / 2 * (n : ℝ) ≤ V₁.card := by linarith
  have hV2 : β / 2 * (n : ℝ) ≤ ((univ \ V₁).card : ℝ) := by rw [hcomp]; linarith
  have hV20 : (0 : ℝ) < ((univ \ V₁).card : ℝ) := lt_of_lt_of_le (by positivity) hV2
  have hnk : (0 : ℝ) < (n : ℝ) ^ (k - 1) := by positivity
  have hnk2 : (0 : ℝ) < (n : ℝ) ^ (k - 2) := by positivity
  have hstep : (n : ℝ) ^ (k - 1) = (n : ℝ) ^ (k - 2) * n := by rw [← pow_succ]; congr 1; omega
  have hsumdz : ∀ E ∈ G.edges, ((∑ x ∈ E, dz G (odd k V₁) x : ℕ) : ℝ) ≤ k * ε * (n : ℝ) ^ (k - 1) := by
    intro E hE
    push_cast
    calc _ ≤ ∑ _x ∈ E, ε * (n : ℝ) ^ (k - 1) := sum_le_sum fun x _ => hdz x
      _ = _ := by rw [sum_const, G.card_eq E hE, nsmul_eq_mul]; ring
  have e0 : ∀ e ∈ G.edges, ¬ e ⊆ V₁ := by
    intro E hE hs
    have i1 := edge_inside_one hk hG.1 hE hs
    rw [Fintype.card_fin] at i1
    have i1' : ((univ \ V₁).card : ℝ) * V₁.card.choose (k - 2) ≤ ((∑ x ∈ E, dz G (odd k V₁) x : ℕ) : ℝ) + k * (n : ℝ) ^ (k - 2) := by
      exact_mod_cast i1
    have i2 : β / 2 * n * (c₃ * (n : ℝ) ^ (k - 2)) ≤ ((univ \ V₁).card : ℝ) * V₁.card.choose (k - 2) :=
      mul_le_mul hV2 (h3 _ hV1) (by positivity) hV20.le
    have i3 := hsumdz E hE
    rw [hstep] at i3
    have i4 := mul_lt_mul_of_pos_right hε3 hnk2
    linarith
  have e1 : ∀ e ∈ G.edges, ¬ e ⊆ univ \ V₁ := by
    intro E hE hs
    have i1 : ((V₁.card.choose (k - 1) : ℕ) : ℝ) ≤ ((∑ x ∈ E, dz G (odd k V₁) x : ℕ) : ℝ) := by
      exact_mod_cast edge_inside_two hk hG.1 hE hs
    have i2 := h2 _ hV1
    have i3 := hsumdz E hE
    have i4 := mul_lt_mul_of_pos_right hε2 hnk
    linarith
  -- the prices
  have hratio : ratio A = A.card / (n : ℝ) := by unfold ratio; rw [Fintype.card_fin]
  rw [hratio] at hB hb
  have hM0 : 0 ≤ (V₁.card : ℝ) - k := by linarith
  obtain ⟨p1, p2, p3⟩ := prices (M := (V₁.card : ℝ) - k) (m₂ := ((univ \ V₁).card : ℝ)) (L := K + k) hk hp hη hβ hn0 (Nat.cast_nonneg _) hDn hB hb
    (by linarith) hL hM0 (by linarith) hV20 (by rw [hcomp]; linarith)
  refine compare hk (by linarith) (P := (A.card : ℝ) ^ p / (A.card - ((univ \ V₁).card : ℝ)))
    (Q := (((V₁.card : ℝ) - k) ^ p - (η * n + ((univ \ V₁).card : ℝ)) ^ p) / ((univ \ V₁).card : ℝ))
    (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by linarith)) p3 e0 e1 ?_ ?_ (hG.2 _ (odd_indep k V₁))
  · intro T hT ho hne
    obtain ⟨v, hv⟩ := hne
    obtain ⟨hv1, hv2⟩ := mem_sdiff.1 hv
    have i1 : (((G.nbhd T ∩ V₁).card.choose (k - 1) : ℕ) : ℝ) ≤ dz G (odd k V₁) v := by exact_mod_cast few_first hk hG.1 hT hv1 hv2
    have i2 : ((G.nbhd T ∩ V₁).card : ℝ) < η * n := by
      by_contra hcon
      have j1 := h1 _ (not_lt.1 hcon)
      have j2 := mul_lt_mul_of_pos_right hε1 hnk
      linarith [hdz v]
    have i3 : ((G.nbhd T).card : ℝ) = (G.nbhd T ∩ V₁).card + (G.nbhd T \ V₁).card := by
      exact_mod_cast (card_inter_add_card_sdiff (G.nbhd T) V₁).symm
    have i4 : ((G.nbhd T \ V₁).card : ℝ) ≤ ((univ \ V₁).card : ℝ) := by
      exact_mod_cast card_le_card (sdiff_subset_sdiff (subset_univ _) subset_rfl)
    have i5 : (V₁.card : ℝ) - k ≤ (((odd k V₁).nbhd T).card : ℝ) := by
      rw [nbhd_odd V₁ hT, if_pos ho]
      have := le_card_sdiff T V₁
      have : V₁.card ≤ (V₁ \ T).card + k := by omega
      have : (V₁.card : ℝ) ≤ (V₁ \ T).card + k := by exact_mod_cast this
      linarith
    have i6 := rpow_mono hM0 i5 (show 0 ≤ p by linarith)
    have hηn : 0 ≤ η * n := by positivity
    have i7 := rpow_chord hηn hV20 (Nat.cast_nonneg (α := ℝ) (G.nbhd T \ V₁).card) i4 hp
    have i8 : (η * n) ^ p ≤ ((V₁.card : ℝ) - k) ^ p := (rpow_mono hηn (by linarith) (by linarith)).trans p2
    have i9 : 0 ≤ 1 - ((G.nbhd T \ V₁).card : ℝ) / ((univ \ V₁).card : ℝ) := sub_nonneg.2 (div_le_one_of_le₀ i4 hV20.le)
    have i10 := mul_le_mul_of_nonneg_left i8 i9
    have i11 : ((G.nbhd T).card : ℝ) ^ p ≤ (η * n + (G.nbhd T \ V₁).card) ^ p := rpow_mono (Nat.cast_nonneg _) (by linarith) (by linarith)
    refine le_trans ?_ i6
    have e : ((G.nbhd T \ V₁).card : ℝ) * ((((V₁.card : ℝ) - k) ^ p - (η * n + ((univ \ V₁).card : ℝ)) ^ p) / ((univ \ V₁).card : ℝ)) =
        ((G.nbhd T \ V₁).card : ℝ) / ((univ \ V₁).card : ℝ) * (((V₁.card : ℝ) - k) ^ p - (η * n + ((univ \ V₁).card : ℝ)) ^ p) := by ring
    rw [e]
    linarith
  · intro T hT hev
    have i3 : ((G.nbhd T).card : ℝ) = (G.nbhd T ∩ V₁).card + (G.nbhd T \ V₁).card := by
      exact_mod_cast (card_inter_add_card_sdiff (G.nbhd T) V₁).symm
    have i4 : ((G.nbhd T \ V₁).card : ℝ) ≤ ((univ \ V₁).card : ℝ) := by
      exact_mod_cast card_le_card (sdiff_subset_sdiff (subset_univ _) subset_rfl)
    have i5 : ((G.nbhd T).card : ℝ) ≤ A.card := by exact_mod_cast hmax T hT
    have i6 : ((G.nbhd T \ V₁).card : ℝ) ≤ (((odd k V₁).nbhd T).card : ℝ) := by
      rw [nbhd_odd V₁ hT, if_neg (Nat.not_odd_iff_even.2 hev)]
      split_ifs with hl
      · exact_mod_cast card_le_card fun v hv => by
          obtain ⟨a, b⟩ := mem_sdiff.1 hv
          exact mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, b⟩, notMem_of_mem_nbhd hT a⟩
      · have ht := typ_le V₁ T
        have hsub : T ⊆ univ \ V₁ := typ_eq_card.1 (by omega)
        have : G.nbhd T \ V₁ = ∅ := by
          refine eq_empty_of_forall_notMem fun v hv => ?_
          obtain ⟨a, b⟩ := mem_sdiff.1 hv
          exact e1 _ (mem_nbhd.1 a) (insert_subset (mem_sdiff.2 ⟨mem_univ _, b⟩) hsub)
        rw [this]
    have i7 := rpow_mono (Nat.cast_nonneg _) i6 (show 0 ≤ p by linarith)
    have i8 := rpow_add_le (D := (A.card : ℝ)) hp (Nat.cast_nonneg (α := ℝ) (G.nbhd T ∩ V₁).card) (Nat.cast_nonneg (α := ℝ) (G.nbhd T \ V₁).card)
      i4 p1 (by rw [← i3]; exact i5)
    rw [← i3] at i8
    linarith

/-- Theorem 4.5 for all exponents `p ≥ 1`. -/
theorem exact_all (h : StabStep) {p η : ℝ} (hk : 3 ≤ k) (hp : 1 ≤ p) (hη : 0 < η) (hadm : Adm k p η) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : KGraph k (Fin n), G.Best p → ∃ A : Finset (Fin n), G = odd k A := by
  obtain ⟨K, hK, n₀, hgood⟩ := good_partition h hk hp hη hadm
  have hlam := lam_pos hk hp
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨β, hβe⟩ : ∃ β, β = ((k - 1).factorial : ℝ) * lam k p / (2 * k) := ⟨_, rfl⟩
  have hβ : 0 < β := by
    have : (0 : ℝ) < ((k - 1).factorial : ℝ) := by exact_mod_cast (k - 1).factorial_pos
    rw [hβe]; positivity
  obtain ⟨c₁, hc₁, m₁, h1⟩ := choose_lower (k - 1) hη
  obtain ⟨c₂, hc₂, m₂, h2⟩ := choose_lower (k - 1) (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨c₃, hc₃, m₃, h3⟩ := choose_lower (k - 2) (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨R, hR⟩ : ∃ R, R = max (K / c₁) (max (k * K / c₂) (k * (K + 1) / (β / 2 * c₃))) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; exact le_trans (by positivity) (le_max_left _ _)
  obtain ⟨m₄, h4⟩ := exists_nat_gt (R ^ 2)
  obtain ⟨m₅, h5⟩ := exists_nat_gt (((k : ℝ) + 2 * p) * (K + k) / (η * (β * (2 / 3) ^ p)))
  obtain ⟨m₆, h6⟩ := exists_nat_gt (K / (β / 2))
  obtain ⟨m₇, h7⟩ := exists_nat_gt ((K + k) * 6)
  refine ⟨n₀ + m₁ + m₂ + m₃ + m₄ + m₅ + m₆ + m₇ + 1, fun n hn G hG => ?_⟩
  obtain ⟨A, V₁, i1, i2, i3, i4, i5⟩ := hgood n (by omega) G hG
  rw [← hβe] at i3
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have g4 : (m₄ : ℝ) ≤ n := by exact_mod_cast (by omega : m₄ ≤ n)
  have g5 : (m₅ : ℝ) ≤ n := by exact_mod_cast (by omega : m₅ ≤ n)
  have g6 : (m₆ : ℝ) ≤ n := by exact_mod_cast (by omega : m₆ ≤ n)
  have g7 : (m₇ : ℝ) ≤ n := by exact_mod_cast (by omega : m₇ ≤ n)
  have hs : R < √n := (Real.lt_sqrt hR0).2 (h4.trans_le g4)
  have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hss : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn0.le
  have r1 : K / c₁ < √n := lt_of_le_of_lt (hR ▸ le_max_left _ _) hs
  have r2 : k * K / c₂ < √n := lt_of_le_of_lt (hR ▸ (le_max_left _ _).trans (le_max_right _ _)) hs
  have r3 : k * (K + 1) / (β / 2 * c₃) < √n := lt_of_le_of_lt (hR ▸ (le_max_right _ _).trans (le_max_right _ _)) hs
  rw [div_lt_iff₀ (by positivity)] at r1 r2 r3
  have g5' := h5.trans_le g5
  have g6' := h6.trans_le g6
  rw [div_lt_iff₀ (by positivity)] at g5' g6'
  have hsn : (1 : ℝ) ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast hn1)
  refine ⟨V₁, exact_one hk hn1 (ε := K / √n) hp hη hβ hK.le hG i1 i2 i3 i4 (fun z => ?_) (h1 n (by omega)) (h2 n (by omega)) (h3 n (by omega)) hc₃
    ?_ ?_ ?_ (by linarith) (by linarith) (by linarith)⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ hs0]; exact i5 z
  · rw [div_lt_iff₀ hs0]; linarith
  · rw [← mul_div_assoc, div_lt_iff₀ hs0]; linarith
  · have e1 : k * (K / √n) * n = k * K * √n := by
      nth_rewrite 2 [← hss]; field_simp
    have e2 := mul_lt_mul_of_pos_right r3 hs0
    have e3 : k * 1 ≤ k * √(n : ℝ) := mul_le_mul_of_nonneg_left hsn hk0.le
    have e4 : √(n : ℝ) * (β / 2 * c₃) * √n = β / 2 * c₃ * n := by
      calc _ = β / 2 * c₃ * (√(n : ℝ) * √n) := by ring
        _ = _ := by rw [hss]
    rw [e1, ← e4]
    linarith

theorem exact_of (h : StabStep) : ExactStep := fun _ _ _ hk hp hη hadm => exact_all h hk (by linarith) hη hadm

end Powers.Stab
