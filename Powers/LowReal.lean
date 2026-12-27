import Powers.LowPoly

/-!
# Powers for `1 ≤ p ≤ 8/5`: the exponent is replaced by `τ`

`a' = a ^ (p - 1)`, `ρ = (b / a) ^ (p - 1) = 1 - c τ`, `c = a - b`. All later estimates use only the facts collected in `Pw`.
-/

namespace Powers.Low

/-- What is used of the function `s ↦ s ^ p` and of the numbers `a`, `b = 1 - a`; `q = a ^ (p - 1)`. -/
structure Pw (p a c τ q : ℝ) : Prop where
  ac : a = (1 + c) / 2
  c0 : 0 ≤ c
  c1 : c ≤ 1 / 2
  t0 : 0 ≤ τ
  t1 : τ ≤ tm c
  q0 : 1 / 2 ≤ q
  q1 : q ≤ 1
  r0 : 0 < 1 - c * τ
  r1 : 1 / 4 ≤ q * (1 - c * τ)
  pa : a ^ p = q * a
  pb : ((1 - c) / 2) ^ p = q * ((1 - c * τ) * ((1 - c) / 2))
  le_a : ∀ s : ℝ, 0 ≤ s → s ≤ a → s ^ p ≤ q * s
  le_a' : ∀ s : ℝ, 0 ≤ s → s ≤ a → s ^ (p - 1) ≤ q
  le_b : ∀ s : ℝ, 0 ≤ s → s ≤ (1 - c) / 2 → s ^ p ≤ q * ((1 - c * τ) * s)
  chord : ∀ s : ℝ, (1 - c) / 2 ≤ s → s ≤ a → s ^ p ≤ q * ((1 - c * τ) * ((1 - c) / 2) + (1 + (1 - c) / 2 * τ) * (s - (1 - c) / 2))

theorem rpow_split {p s : ℝ} (hp : 1 ≤ p) (hs : 0 ≤ s) : s ^ p = s ^ (p - 1) * s := by
  conv_rhs => rw [← Real.rpow_one s, ← Real.rpow_mul hs, one_mul, ← Real.rpow_add_of_nonneg hs (by linarith) zero_le_one]
  congr 1
  ring

theorem half_le {p x : ℝ} (hp2 : p ≤ 2) (h0 : 0 < x) (h1 : x ≤ 1) : x ≤ x ^ (p - 1) := by
  have := Real.rpow_le_rpow_of_exponent_ge h0 h1 (show p - 1 ≤ 1 by linarith)
  rwa [Real.rpow_one] at this

theorem ratio_ge {p c : ℝ} (hp2 : p ≤ 8 / 5) (h0 : 0 ≤ c) (h1 : c ≤ 1 / 2) : 1 - c * tm c ≤ ((1 - c) / (1 + c)) ^ (p - 1) := by
  have hr0 : 0 < (1 - c) / (1 + c) := div_pos (by linarith) (by linarith)
  have hr1 : (1 - c) / (1 + c) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have h2 : ((1 - c) / (1 + c)) ^ (3 / 5 : ℝ) ≤ ((1 - c) / (1 + c)) ^ (p - 1) :=
    Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
  refine le_trans ?_ h2
  have h3 : (((1 - c) / (1 + c)) ^ (3 / 5 : ℝ)) ^ 5 = ((1 - c) / (1 + c)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← Real.rpow_natCast]
    congr 1
    norm_num
  have h4 : (1 - c * tm c) ^ 5 ≤ (((1 - c) / (1 + c)) ^ (3 / 5 : ℝ)) ^ 5 := by
    rw [h3, div_pow, le_div_iff₀ (pow_pos (by linarith) 3), mul_comm]
    exact tm_pow h0 h1
  exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg hr0.le _) h4

theorem exists_pw {p a : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 8 / 5) (ha : 1 / 2 ≤ a) (ha2 : a ≤ 3 / 4) :
    ∃ τ, Pw p a (2 * a - 1) τ (a ^ (p - 1)) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * a - 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 1 - a := ⟨_, rfl⟩
  have hac : a = (1 + c) / 2 := by linarith
  have hbc : (1 - c) / 2 = b := by linarith
  have c0 : 0 ≤ c := by linarith
  have c1 : c ≤ 1 / 2 := by linarith
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = a ^ (p - 1) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (b / a) ^ (p - 1) := ⟨_, rfl⟩
  have hba : b / a = (1 - c) / (1 + c) := by
    rw [hac, ← hbc]
    have : 1 + c ≠ 0 := by linarith
    field_simp
  have hρ1 : ρ ≤ 1 := by rw [hρ]; exact Real.rpow_le_one (by positivity) ((div_le_one a0).2 (by linarith)) (by linarith)
  have hρ2 : 1 - c * tm c ≤ ρ := by rw [hρ, hba]; exact ratio_ge hp2 c0 c1
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hqb : b ^ (p - 1) = q * ρ := by
    rw [hq, hρ, ← Real.mul_rpow a0.le (by positivity)]
    congr 1
    field_simp
  have hτ : 1 - c * ((1 - ρ) / c) = ρ := by
    rcases c0.eq_or_lt with h | h
    · have : b = a := by linarith
      rw [← h, zero_mul, sub_zero, hρ, this, div_self a0.ne', Real.one_rpow]
    · rw [mul_div_cancel₀ _ h.ne']; ring
  have t0 : 0 ≤ (1 - ρ) / c := div_nonneg (by linarith) c0
  obtain ⟨τ, hτd⟩ : ∃ τ, τ = (1 - ρ) / c := ⟨_, rfl⟩
  rw [← hτd] at hτ t0
  have hpa : a ^ p = q * a := by rw [rpow_split hp a0.le, hq]
  have hpb : b ^ p = q * (ρ * b) := by rw [rpow_split hp b0.le, hqb]; ring
  have hq0 : 0 < q := by rw [hq]; positivity
  refine ⟨τ, ?_⟩
  rw [← hc, ← hq]
  refine ⟨hac, c0, c1, t0, ?_, ?_, ?_, by rw [hτ]; exact hρ0, ?_, hpa, by rw [hbc, hτ]; exact hpb, ?_, ?_, ?_, ?_⟩
  · rcases c0.eq_or_lt with h | h
    · rw [hτd, ← h, div_zero, tm]; norm_num
    · rw [hτd, div_le_iff₀ h]; linarith
  · rw [hq]; exact ha.trans (half_le (by linarith) a0 (by linarith))
  · rw [hq]; exact Real.rpow_le_one a0.le (by linarith) (by linarith)
  · rw [hτ, ← hqb]; exact (show (1 : ℝ) / 4 ≤ b by linarith).trans (half_le (by linarith) b0 (by linarith))
  · intro s h0 h1
    rw [rpow_split hp h0, hq]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h0 h1 (by linarith)) h0
  · intro s h0 h1
    rw [hq]
    exact Real.rpow_le_rpow h0 h1 (by linarith)
  · intro s h0 h1
    rw [hbc] at h1
    rw [rpow_split hp h0, hτ, ← mul_assoc, ← hqb]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h0 h1 (by linarith)) h0
  · intro s h0 h1
    rw [hbc] at h0 ⊢
    rcases c0.eq_or_lt with h | h
    · have hs : s = b := le_antisymm (by linarith) h0
      rw [hs, sub_self, mul_zero, add_zero, hpb, hτ]
    · have hcv := (convexOn_rpow hp).2 (Set.mem_Ici.2 b0.le) (Set.mem_Ici.2 a0.le) (div_nonneg (sub_nonneg.2 h1) c0) (div_nonneg (sub_nonneg.2 h0) c0)
        (by rw [← add_div, div_eq_one_iff_eq h.ne']; linarith)
      simp only [smul_eq_mul] at hcv
      have e1 : (a - s) / c * b + (s - b) / c * a = s := by
        have : a - b = c := by linarith
        field_simp
        rw [← this]; ring
      rw [e1, hpa, hpb] at hcv
      refine hcv.trans_eq ?_
      have e2 : c ≠ 0 := h.ne'
      have e3 : a = b + c := by linarith
      rw [hτ, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff e2]
      have e4 : c * τ = 1 - ρ := by linarith
      have e5 : q * (ρ * b + (1 + b * τ) * (s - b)) * c = q * (ρ * b * c + (c + b * (c * τ)) * (s - b)) := by ring
      rw [e5, e4, e3]
      ring

end Powers.Low
