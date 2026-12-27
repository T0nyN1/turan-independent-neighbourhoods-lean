import Three.Conv.Basic

/-!
# Lemma 2.5 and the estimate (4.2)

Multiply the weights in the independent set `A` by `lam = 2 / (3 a)` and the others by `mu = 1 / (3 (1 - a))`, and apply the density
theorem to the new weight.
-/

namespace Three.Conv

open Finset

theorem largeFirst_of : Density → LargeFirst := by
  intro hD V _ _ G x A hG hx hA ha
  set a := ∑ i ∈ A, x i with ha_def
  have ha1 : a ≤ 1 := sum_le_one hx A
  have hcompl : ∑ i ∈ Aᶜ, x i = 1 - a := by
    have := sum_add_sum_compl A x
    rw [hx.sum_one] at this
    linarith
  have hS0 : G.hinge x 0 = 6 * ∑ e ∈ G.edges, ∏ i ∈ e, x i := hinge_zero hx.nonneg
  rcases ha1.eq_or_lt with h1 | h1
  · -- no edge has positive weight
    have hz : ∀ i ∈ Aᶜ, x i = 0 := (sum_eq_zero_iff_of_nonneg fun i _ => hx.nonneg i).1 (by rw [hcompl, h1, sub_self])
    have : ∑ e ∈ G.edges, ∏ i ∈ e, x i = 0 := by
      refine sum_eq_zero fun e he => ?_
      obtain ⟨i, hi, hiA⟩ := not_subset.1 (hA e he)
      exact prod_eq_zero hi (hz i (mem_compl.2 hiA))
    exact ⟨by rw [hS0, this, h1]; norm_num, fun h => absurd h1 h.ne⟩
  · have hb : 0 < 1 - a := sub_pos.2 h1
    have ha0 : 0 < a := by linarith
    set lam : ℝ := 2 / (3 * a) with hlam
    set mu : ℝ := 1 / (3 * (1 - a)) with hmu
    have hl0 : 0 < lam := by positivity
    have hm0 : 0 < mu := by positivity
    have hlm : lam < mu := by
      rw [hlam, hmu, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    -- the new weight
    let y : V → ℝ := fun i => (if i ∈ A then lam else mu) * x i
    have hy : IsWeight y := by
      refine ⟨fun i => mul_nonneg (by split_ifs <;> positivity) (hx.nonneg i), ?_⟩
      rw [← sum_add_sum_compl A y]
      have e1 : ∑ i ∈ A, y i = lam * a := by
        rw [ha_def, mul_sum]; exact sum_congr rfl fun i hi => by simp only [y, ite_eq_left hi]
      have e2 : ∑ i ∈ Aᶜ, y i = mu * (1 - a) := by
        rw [← hcompl, mul_sum]; exact sum_congr rfl fun i hi => by simp only [y, ite_eq_right (mem_compl.1 hi)]
      rw [e1, e2, hlam, hmu]
      field_simp; norm_num
    have hprod : ∀ e ∈ G.edges, ∏ i ∈ e, y i = lam ^ (e ∩ A).card * mu ^ (3 - (e ∩ A).card) * ∏ i ∈ e, x i := by
      intro e he
      simp only [y, prod_mul_distrib, prod_ite, prod_const, filter_mem_eq_inter]
      congr 3
      have h3 := G.card_eq_three e he
      have h4 := card_filter_add_card_filter_not (s := e) (· ∈ A)
      rw [filter_mem_eq_inter] at h4
      omega
    have hc2 : ∀ e ∈ G.edges, (e ∩ A).card ≤ 2 := by
      intro e he
      by_contra hc
      have h3 := G.card_eq_three e he
      have h4 : e ∩ A = e := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact hA e he (inter_eq_left.1 h4)
    have hP : ∀ e, 0 ≤ ∏ i ∈ e, x i := fun e => prod_nonneg fun i _ => hx.nonneg i
    set W := ∑ e ∈ G.edges, ∏ i ∈ e, x i with hW
    set W1 := ∑ e ∈ G.edges with (e ∩ A).card ≤ 1, ∏ i ∈ e, x i with hW1
    have hW10 : 0 ≤ W1 := sum_nonneg fun e _ => hP e
    -- the density of the new weight
    have hlow : lam ^ 2 * mu * W + lam * mu * (mu - lam) * W1 ≤ ∑ e ∈ G.edges, ∏ i ∈ e, y i := by
      rw [hW, hW1, sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun e he => ?_
      rw [hprod e he]
      have h2 := hc2 e he
      have hp := hP e
      interval_cases h : (e ∩ A).card
      · simp only [zero_le, ite_true, pow_zero, one_mul, Nat.sub_zero]
        have : lam ^ 2 * mu + lam * mu * (mu - lam) ≤ mu ^ 3 := by
          nlinarith [mul_pos hm0 (mul_pos hm0 (sub_pos.2 hlm))]
        nlinarith
      · simp only [le_refl, ite_true]
        exact le_of_eq (by ring)
      · simp only [Nat.not_ofNat_le_one, ite_false]
        exact le_of_eq (by ring)
    have hden := hD V G y hG hy
    rw [show G.hinge y 0 = 6 * ∑ e ∈ G.edges, ∏ i ∈ e, y i from hinge_zero hy.nonneg] at hden
    have hmain : 6 * (lam ^ 2 * mu * W + lam * mu * (mu - lam) * W1) ≤ 4 / 9 := by linarith
    have hl3 : lam ^ 2 * mu = 4 / (27 * a ^ 2 * (1 - a)) := by
      rw [hlam, hmu]; field_simp; norm_num
    have hm3 : lam * mu * (mu - lam) = 4 / (27 * a ^ 2 * (1 - a)) * ((3 * a - 2) / (2 * (1 - a))) := by
      rw [hlam, hmu]; field_simp; ring
    rw [hl3, hm3] at hmain
    -- clear the denominator
    have hd : 0 < 27 * a ^ 2 * (1 - a) := by positivity
    set r := (3 * a - 2) / (2 * (1 - a)) with hr
    have hr0 : 0 < r := div_pos (by linarith) (by linarith)
    have hfin : 6 * (W + r * W1) ≤ 3 * a ^ 2 * (1 - a) := by
      have e1 : 6 * (4 / (27 * a ^ 2 * (1 - a)) * W + 4 / (27 * a ^ 2 * (1 - a)) * r * W1)
          = 4 * (6 * (W + r * W1)) / (27 * a ^ 2 * (1 - a)) := by ring
      rw [e1, div_le_iff₀ hd] at hmain
      linarith
    refine ⟨?_, fun _ => ?_⟩
    · rw [hS0]; nlinarith [mul_nonneg hr0.le hW10]
    · have e2 : 2 * (1 - a) / (3 * a - 2) = r⁻¹ := by rw [hr, inv_div]
      rw [hS0, e2, ← div_eq_inv_mul, le_div_iff₀ hr0]
      linarith

end Three.Conv
