import Powers.Local.Close
import Powers.Local.MargArith

/-!
# Local comparison: the contribution of new vertices in the odd 4-graph
-/

namespace Powers.Local

open Finset

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem card_typ_sub {R X : Finset V} (hXR : X ⊆ R) (j i : ℕ) (hij : j + i = 3) :
    (((tri V).filter fun T => typ R T = j).filter fun T => Disjoint T X).card = (univ \ R).card.choose j * (R \ X).card.choose i := by
  rw [← card_powersetCard, ← card_powersetCard, ← card_product]
  refine card_nbij' (fun T => (T \ R, T ∩ R)) (fun q => q.1 ∪ q.2) ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hT)
    obtain ⟨h3, h4⟩ := mem_filter.1 h1
    have h5 := typ_add R T
    rw [mem_tri.1 h3, h4] at h5
    refine mem_coe.2 (mem_product.2 ⟨mem_powersetCard.2 ⟨sdiff_subset_sdiff (subset_univ _) (le_refl R), h4⟩,
      mem_powersetCard.2 ⟨fun v hv => ?_, by dsimp only; omega⟩⟩)
    exact mem_sdiff.2 ⟨(mem_inter.1 hv).2, disjoint_left.1 h2 (mem_inter.1 hv).1⟩
  · rintro ⟨S, S'⟩ hq
    obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 hq)
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 h1
    obtain ⟨h5, h6⟩ := mem_powersetCard.1 h2
    dsimp only at h3 h4 h5 h6 ⊢
    have h7 : Disjoint S S' := disjoint_left.2 fun v hv hv' => (mem_sdiff.1 (h3 hv)).2 (mem_sdiff.1 (h5 hv')).1
    have h8 : (S ∪ S') \ R = S := by
      ext v; simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact absurd (mem_sdiff.1 (h5 h)).1 h'
      · exact fun h => ⟨Or.inl h, (mem_sdiff.1 (h3 h)).2⟩
    refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_tri.2 (by rw [card_union_of_disjoint h7]; omega), ?_⟩, ?_⟩)
    · unfold typ; rw [h8, h4]
    · refine disjoint_left.2 fun v hv hX => ?_
      rcases mem_union.1 hv with h | h
      · exact (mem_sdiff.1 (h3 h)).2 (hXR hX)
      · exact (mem_sdiff.1 (h5 h)).2 hX
  · intro T _
    exact sdiff_union_inter T R
  · rintro ⟨S, S'⟩ hq
    obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 hq)
    have h3 := (mem_powersetCard.1 h1).1
    have h5 := (mem_powersetCard.1 h2).1
    dsimp only at h3 h5 ⊢
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ext v <;> simp only [mem_sdiff, mem_inter, mem_union]
    · constructor
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact absurd (mem_sdiff.1 (h5 h)).1 h'
      · exact fun h => ⟨Or.inl h, (mem_sdiff.1 (h3 h)).2⟩
    · constructor
      · rintro ⟨h | h, h'⟩
        · exact absurd h' (mem_sdiff.1 (h3 h)).2
        · exact h
      · exact fun h => ⟨Or.inr h, (mem_sdiff.1 (h5 h)).1⟩

/-- `S_p` of the odd 4-graph without the vertices of `X`. -/
theorem S_del_odd {R X : Finset V} (hXR : X ⊆ R) {p : ℝ} (hp : p ≠ 0) :
    (del (odd 4 R) X).S p = ((R \ X).card.choose 3 : ℝ) * ((univ \ R).card : ℝ) ^ p +
      (univ \ R).card * ((R \ X).card.choose 2 : ℝ) * (((R \ X).card - 2 : ℕ) : ℝ) ^ p +
      ((univ \ R).card.choose 2 : ℝ) * (R \ X).card * (((univ \ R).card - 2 : ℕ) : ℝ) ^ p +
      ((univ \ R).card.choose 3 : ℝ) * ((R \ X).card : ℝ) ^ p := by
  have key : ∀ j i d : ℕ, j + i = 3 → (∀ T, T.card = 3 → typ R T = j → Disjoint T X → ((del (odd 4 R) X).nbhd T).card = d) →
      ∑ T ∈ (tri V).filter (fun T => typ R T = j), (((del (odd 4 R) X).nbhd T).card : ℝ) ^ p =
        ((univ \ R).card.choose j : ℝ) * ((R \ X).card.choose i : ℝ) * (d : ℝ) ^ p := by
    intro j i d hij h
    have h1 : ∀ T ∈ (tri V).filter (fun T => typ R T = j), (((del (odd 4 R) X).nbhd T).card : ℝ) ^ p =
        if Disjoint T X then (d : ℝ) ^ p else 0 := by
      intro T hT
      obtain ⟨h2, h3⟩ := mem_filter.1 hT
      split_ifs with h4
      · rw [h T (mem_tri.1 h2) h3 h4]
      · rw [nbhd_del_empty _ h4, card_empty, Nat.cast_zero, Real.zero_rpow hp]
    rw [sum_congr rfl h1, ← sum_filter, sum_const, nsmul_eq_mul, card_typ_sub hXR j i hij]
    push_cast; ring
  have dodd : ∀ T, T.card = 3 → Disjoint T X → Odd (typ R T) → ((del (odd 4 R) X).nbhd T).card = (R \ X).card - (3 - typ R T) := by
    intro T hT hTX ho
    rw [nbhd_del_odd hXR hT hTX, ite_eq_left ho, card_sdiff]
    have h4 : T ∩ (R \ X) = T ∩ R := by
      ext v; simp only [mem_inter, mem_sdiff]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, disjoint_left.1 hTX h.1⟩⟩
    have h5 := typ_add R T
    rw [h4]; omega
  have deven : ∀ T, T.card = 3 → Disjoint T X → ¬ Odd (typ R T) → ((del (odd 4 R) X).nbhd T).card = (univ \ R).card - typ R T := by
    intro T hT hTX ho
    rw [nbhd_del_odd hXR hT hTX, ite_eq_right ho, card_sdiff]
    have h4 : T ∩ (univ \ R) = T \ R := by
      ext v; simp only [mem_inter, mem_sdiff, mem_univ, true_and]
    rw [h4]; rfl
  have h0 : (del (odd 4 R) X).S p = ∑ T ∈ tri V, (((del (odd 4 R) X).nbhd T).card : ℝ) ^ p := rfl
  rw [h0, sum_tri_typ R,
    key 0 3 (univ \ R).card rfl fun T hT ht hTX => by rw [deven T hT hTX (by rw [ht]; decide), ht]; rfl,
    key 1 2 ((R \ X).card - 2) rfl fun T hT ht hTX => by rw [dodd T hT hTX (by rw [ht]; decide), ht],
    key 2 1 ((univ \ R).card - 2) rfl fun T hT ht hTX => by rw [deven T hT hTX (by rw [ht]; decide), ht],
    key 3 0 (R \ X).card rfl fun T hT ht hTX => by rw [dodd T hT hTX (by rw [ht]; decide), ht]; rfl]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, mul_one]

theorem choose_two_add (m q : ℕ) : m.choose 2 + q * m ≤ (m + q).choose 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h : (m + (q + 1)).choose 2 = (m + q).choose 1 + (m + q).choose 2 := Nat.choose_succ_succ _ _
    rw [h, Nat.choose_one_right]
    have : (q + 1) * m = q * m + m := by ring
    omega

theorem choose_three_add (m q : ℕ) : m.choose 3 + q * m.choose 2 ≤ (m + q).choose 3 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h : (m + (q + 1)).choose 3 = (m + q).choose 2 + (m + q).choose 3 := Nat.choose_succ_succ _ _
    have h1 : m.choose 2 ≤ (m + q).choose 2 := Nat.choose_le_choose _ (Nat.le_add_right _ _)
    rw [h]
    have : (q + 1) * m.choose 2 = q * m.choose 2 + m.choose 2 := by ring
    omega

theorem choose_two_lower {m : ℕ} {μ : ℝ} (h0 : 0 ≤ μ) (h : μ ≤ (m : ℝ) - 2) : μ ^ 2 / 2 ≤ (m.choose 2 : ℝ) := by
  rw [Nat.cast_choose_two]
  have h1 : μ * μ ≤ m * ((m : ℝ) - 1) := mul_le_mul (by linarith) (by linarith) h0 (by linarith)
  have e : μ ^ 2 = μ * μ := pow_two μ
  rw [e]; linarith

theorem choose_three_lower {m : ℕ} {μ : ℝ} (h0 : 0 ≤ μ) (h : μ ≤ (m : ℝ) - 2) : μ ^ 3 / 6 ≤ (m.choose 3 : ℝ) := by
  have h2 : 2 ≤ m := by
    have : (2 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have h3 : (m.choose 3 : ℝ) = m * (m - 1) * (m - 2) / 6 := by
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' h2
    rw [Nat.cast_choose_eq_ascPochhammer_div]
    simp [ascPochhammer, Nat.factorial]
    ring
  rw [h3]
  have h1 : μ * μ * μ ≤ m * ((m : ℝ) - 1) * (m - 2) :=
    mul_le_mul (mul_le_mul (by linarith) (by linarith) h0 (by linarith)) h h0 (mul_nonneg (by linarith) (by linarith))
  have e : μ ^ 3 = μ * μ * μ := by ring
  rw [e]; linarith

/-- The new vertices `X`. -/
theorem added_ge {R X : Finset V} (hXR : X ⊆ R) {p μ ν : ℝ} (hp : 1 ≤ p) (hμ : 0 < μ) (hν : 0 < ν) (hm : μ ≤ ((R \ X).card : ℝ) - 2)
    (hl : ν ≤ ((univ \ R).card : ℝ) - 2) :
    (X.card : ℝ) * val p μ ν (μ ^ (p - 1)) (ν ^ (p - 1)) ≤ (odd 4 R).S p - (del (odd 4 R) X).S p := by
  have hp0 : p ≠ 0 := by linarith
  have hr : 0 ≤ p - 1 := by linarith
  have e0 : (odd 4 R).S p = (del (odd 4 R) ∅).S p := by rw [del_empty]
  rw [e0, S_del_odd (empty_subset R) hp0, S_del_odd hXR hp0, sdiff_empty]
  have hM : R.card = (R \ X).card + X.card := (card_sdiff_add_card_eq_card hXR).symm
  rw [hM]
  set m := (R \ X).card with hmdef
  set q := X.card with hqdef
  set l := (univ \ R).card with hldef
  have m2 : 2 ≤ m := by
    have : (2 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have l2 : 2 ≤ l := by
    have : (2 : ℝ) ≤ l := by linarith
    exact_mod_cast this
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rw [Nat.cast_sub (by omega : 2 ≤ m + q), Nat.cast_sub m2, Nat.cast_sub l2]
  push_cast
  have c3 : (m.choose 3 : ℝ) + q * m.choose 2 ≤ (m + q).choose 3 := by exact_mod_cast choose_three_add m q
  have c2 : (m.choose 2 : ℝ) + q * m ≤ (m + q).choose 2 := by exact_mod_cast choose_two_add m q
  have d2 := choose_two_lower hμ.le hm
  have d2' := choose_two_lower hν.le hl
  have d3 := choose_three_lower hν.le hl
  set ρ := μ ^ (p - 1) with hρ
  set ρ' := ν ^ (p - 1) with hρ'
  have ρ0 : 0 < ρ := Real.rpow_pos_of_pos hμ _
  have ρ0' : 0 < ρ' := Real.rpow_pos_of_pos hν _
  have pμ : ∀ t, μ ≤ t → μ * ρ ≤ t ^ p := fun t ht => by
    rw [← rpow_eq_mul hμ.le hp]; exact Real.rpow_le_rpow hμ.le ht (by linarith)
  have pν : ∀ t, ν ≤ t → ν * ρ' ≤ t ^ p := fun t ht => by
    rw [← rpow_eq_mul hν.le hp]; exact Real.rpow_le_rpow hν.le ht (by linarith)
  have tg : ∀ t, μ ≤ t → p * ρ * q ≤ (t + q) ^ p - t ^ p := fun t ht => by
    have h1 := tangent (lt_of_lt_of_le hμ ht) (by linarith : t ≤ t + q) hp
    rw [add_sub_cancel_left] at h1
    refine le_trans ?_ h1
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hμ.le ht hr) (by linarith)) q0
  have pos : ∀ t : ℝ, 0 ≤ t → 0 ≤ t ^ p := fun t ht => Real.rpow_nonneg ht p
  -- type 0
  have t0 : q * (μ ^ 2 / 2) * (ν * ρ') ≤ ((m + q).choose 3 - m.choose 3 : ℝ) * (l : ℝ) ^ p := by
    refine mul_le_mul ?_ (pν l (by linarith)) (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) (m.choose 2)])
    have := mul_le_mul_of_nonneg_left d2 q0
    linarith
  -- type 1
  have t1 : ν * (q * μ * (μ * ρ) + μ ^ 2 / 2 * (p * ρ * q)) ≤
      l * ((m + q).choose 2 : ℝ) * ((m : ℝ) + q - 2) ^ p - l * (m.choose 2 : ℝ) * ((m : ℝ) - 2) ^ p := by
    have h1 := tg ((m : ℝ) - 2) hm
    have e1 : (m : ℝ) - 2 + q = m + q - 2 := by ring
    rw [e1] at h1
    have h2 : q * μ * (μ * ρ) ≤ ((m + q).choose 2 - m.choose 2 : ℝ) * ((m : ℝ) + q - 2) ^ p := by
      refine mul_le_mul ?_ (pμ _ (by linarith)) (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
      have := mul_le_mul_of_nonneg_left (show μ ≤ m by linarith) q0
      linarith
    have h3 : μ ^ 2 / 2 * (p * ρ * q) ≤ (m.choose 2 : ℝ) * (((m : ℝ) + q - 2) ^ p - ((m : ℝ) - 2) ^ p) :=
      mul_le_mul d2 h1 (by positivity) (Nat.cast_nonneg _)
    have h4 : ν * (q * μ * (μ * ρ) + μ ^ 2 / 2 * (p * ρ * q)) ≤
        l * (((m + q).choose 2 - m.choose 2 : ℝ) * ((m : ℝ) + q - 2) ^ p + (m.choose 2 : ℝ) * (((m : ℝ) + q - 2) ^ p - ((m : ℝ) - 2) ^ p)) :=
      mul_le_mul (by linarith) (add_le_add h2 h3) (by positivity) (Nat.cast_nonneg _)
    refine h4.trans (le_of_eq ?_)
    ring
  -- type 2
  have t2 : ν ^ 2 / 2 * q * (ν * ρ') ≤ (l.choose 2 : ℝ) * q * ((l : ℝ) - 2) ^ p :=
    mul_le_mul (mul_le_mul_of_nonneg_right d2' q0) (pν _ hl) (by positivity) (by positivity)
  -- type 3
  have t3 : ν ^ 3 / 6 * (p * ρ * q) ≤ (l.choose 3 : ℝ) * (((m : ℝ) + q) ^ p - (m : ℝ) ^ p) :=
    mul_le_mul d3 (tg m (by linarith)) (by positivity) (Nat.cast_nonneg _)
  have e : (q : ℝ) * val p μ ν ρ ρ' = q * (μ ^ 2 / 2) * (ν * ρ') + ν * (q * μ * (μ * ρ) + μ ^ 2 / 2 * (p * ρ * q)) +
      ν ^ 2 / 2 * q * (ν * ρ') + ν ^ 3 / 6 * (p * ρ * q) := by unfold val; ring
  rw [e]
  linarith

/-- Scaling. -/
theorem val_scale {p P m l n κ : ℝ} (hp : 1 ≤ p) (hpP : p ≤ P) (hn : 0 < n) (hm : 0 < m) (hl : 0 < l) (hmn : m ≤ n) (hln : l ≤ n)
    (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    val p m l (m ^ (p - 1)) (l ^ (p - 1)) - 12 * P ^ 3 * κ * (n ^ (p - 1) * n ^ 3) ≤
      val p ((1 - κ) * m) ((1 - κ) * l) (((1 - κ) * m) ^ (p - 1)) (((1 - κ) * l) ^ (p - 1)) := by
  have hP : 1 ≤ P := hp.trans hpP
  have hr : 0 ≤ p - 1 := by linarith
  have hc : 0 < 1 - κ := by linarith
  set c := 1 - κ with hcdef
  have hA0 : 0 < m ^ (p - 1) := Real.rpow_pos_of_pos hm _
  have hB0 : 0 < l ^ (p - 1) := Real.rpow_pos_of_pos hl _
  have hA2 : m ^ (p - 1) ≤ n ^ (p - 1) := Real.rpow_le_rpow hm.le hmn hr
  have hB2 : l ^ (p - 1) ≤ n ^ (p - 1) := Real.rpow_le_rpow hl.le hln hr
  rw [Real.mul_rpow hc.le hm.le, Real.mul_rpow hc.le hl.le]
  set ρ := m ^ (p - 1) with hρ
  set ρ' := l ^ (p - 1) with hρ'
  set N := n ^ (p - 1) with hN
  have hN0 : 0 < N := Real.rpow_pos_of_pos hn _
  have e1 : val p (c * m) (c * l) (c ^ (p - 1) * ρ) (c ^ (p - 1) * ρ') = c ^ 3 * c ^ (p - 1) * val p m l ρ ρ' := by unfold val; ring
  have e2 : c ^ 3 * c ^ (p - 1) = c ^ (p + 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hc]; congr 1; push_cast; ring
  have h1 : 1 - (p + 2) * κ ≤ c ^ (p + 2) := by
    have := one_add_mul_self_le_rpow_one_add (s := -κ) (by linarith) (by linarith : 1 ≤ p + 2)
    have e3 : 1 + -κ = c := by rw [hcdef]; ring
    rw [e3] at this
    linarith
  have hv0 : 0 ≤ val p m l ρ ρ' := by unfold val; positivity
  have hv1 : val p m l ρ ρ' ≤ 4 * P ^ 2 * (N * n ^ 3) := by
    have wA : p * ρ ≤ P * N := mul_le_mul hpP hA2 hA0.le (by linarith)
    have hPN : N ≤ P * N := le_mul_of_one_le_left hN0.le hP
    have hPN2 : P * N ≤ P ^ 2 * N := by
      refine mul_le_mul_of_nonneg_right ?_ hN0.le
      rw [pow_two]; exact le_mul_of_one_le_left (by linarith) hP
    have W1 : 2 * ρ + ρ' + p * ρ ≤ 4 * P ^ 2 * N := by linarith
    have W3 : 3 * ρ' + p * ρ ≤ 4 * P ^ 2 * N := by linarith
    have a1 : m ^ 2 * l / 2 ≤ n ^ 3 / 2 := by
      have : m ^ 2 * l ≤ n ^ 2 * n := mul_le_mul (pow_le_pow_left₀ hm.le hmn 2) hln hl.le (by positivity)
      linarith
    have a2 : l ^ 3 / 6 ≤ n ^ 3 / 2 := by
      have := pow_le_pow_left₀ hl.le hln 3
      have : 0 < n ^ 3 := by positivity
      linarith
    have b1 := mul_le_mul a1 W1 (by positivity) (by positivity)
    have b2 := mul_le_mul a2 W3 (by positivity) (by positivity)
    unfold val
    linarith
  rw [e1, e2]
  have h2 := mul_le_mul_of_nonneg_right h1 hv0
  have h3 : (p + 2) * κ * val p m l ρ ρ' ≤ 3 * P * κ * (4 * P ^ 2 * (N * n ^ 3)) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hκ) hv1 hv0 (by positivity)
  have e4 : 3 * P * κ * (4 * P ^ 2 * (N * n ^ 3)) = 12 * P ^ 3 * κ * (N * n ^ 3) := by ring
  linarith

end Powers.Local
