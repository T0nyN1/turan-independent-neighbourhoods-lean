import Powers.Adm.Basic

/-!
# Real powers: tangents, chords, and the lower bound for `λ`

`x = (1 - a) / a` and `r = p - 1`.
-/

namespace Powers.Band

/-- The tangent of `x ^ ρ`, for `0 ≤ ρ ≤ 1`, is an upper bound. -/
theorem pow_le_tangent {x x₀ ρ K : ℝ} (hx : 0 < x) (hx₀ : 0 < x₀) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hK : x₀ ^ ρ ≤ K) :
    x ^ ρ ≤ K * (1 - ρ + ρ * (x / x₀)) := by
  have h2 : x = x₀ * (1 + (x / x₀ - 1)) := by field_simp; ring
  have h3 : 0 < x / x₀ := div_pos hx hx₀
  have h4 := rpow_one_add_le_one_add_mul_self (s := x / x₀ - 1) (by linarith) h0 h1
  have h5 : 0 ≤ 1 - ρ + ρ * (x / x₀) := add_nonneg (by linarith) (by positivity)
  calc x ^ ρ = x₀ ^ ρ * (1 + (x / x₀ - 1)) ^ ρ := by rw [← Real.mul_rpow hx₀.le (by linarith), ← h2]
    _ ≤ x₀ ^ ρ * (1 - ρ + ρ * (x / x₀)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ K * (1 - ρ + ρ * (x / x₀)) := mul_le_mul_of_nonneg_right hK h5

/-- A lower bound for `x ^ r`, concave in `x`. -/
theorem le_pow {x x₀ r k : ℝ} (hx : 0 < x) (hx₀ : 0 < x₀) (hr : 0 ≤ r) (hk0 : 0 ≤ k) (hk : k ≤ x₀ ^ r) :
    k * (1 + r - r * (x₀ / x)) ≤ x ^ r := by
  rcases le_or_gt (1 + r - r * (x₀ / x)) 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos hk0 h).trans (by positivity)
  · have h1 : x ^ r = x₀ ^ r * (x / x₀) ^ r := by
      rw [← Real.mul_rpow hx₀.le (by positivity), mul_div_cancel₀ _ hx₀.ne']
    have h2 : 1 + r - r * (x₀ / x) ≤ (x / x₀) ^ r := by
      have h3 : 0 < x / x₀ := div_pos hx hx₀
      have h4 := Real.one_sub_inv_le_log_of_pos h3
      rw [inv_div] at h4
      have h5 := mul_le_mul_of_nonneg_left h4 hr
      have h6 := Real.add_one_le_exp (Real.log (x / x₀) * r)
      rw [Real.rpow_def_of_pos h3]
      linarith
    rw [h1]
    exact mul_le_mul hk h2 h.le (by positivity)

/-- `r ↦ y ^ r` lies above the continuation of a chord. -/
theorem secant {y r r₁ r₂ : ℝ} (hy : 0 < y) (h1 : r ≤ r₁) (h2 : r₁ < r₂) :
    (r₂ - r) * y ^ r₁ - (r₁ - r) * y ^ r₂ ≤ (r₂ - r₁) * y ^ r := by
  have h3 : 0 < r₂ - r := by linarith
  have h := (convexOn_rpow_left hy).2 (Set.mem_univ r) (Set.mem_univ r₂)
    (show 0 ≤ (r₂ - r₁) / (r₂ - r) from div_nonneg (by linarith) h3.le) (show 0 ≤ (r₁ - r) / (r₂ - r) from div_nonneg (by linarith) h3.le)
    (by field_simp; ring)
  have h4 : (r₂ - r₁) / (r₂ - r) * r + (r₁ - r) / (r₂ - r) * r₂ = r₁ := by field_simp; ring
  simp only [smul_eq_mul] at h
  rw [h4] at h
  have h5 := mul_le_mul_of_nonneg_left h h3.le
  have h6 : (r₂ - r) * ((r₂ - r₁) / (r₂ - r) * y ^ r + (r₁ - r) / (r₂ - r) * y ^ r₂) = (r₂ - r₁) * y ^ r + (r₁ - r) * y ^ r₂ := by
    field_simp
  linarith

/-- `r ↦ x ^ r` lies below its chord. -/
theorem chord {x r₀ r₁ t : ℝ} (hx : 0 < x) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    x ^ (r₀ + t * (r₁ - r₀)) ≤ (1 - t) * x ^ r₀ + t * x ^ r₁ := by
  have h := (convexOn_rpow_left hx).2 (Set.mem_univ r₀) (Set.mem_univ r₁) (show 0 ≤ 1 - t by linarith) h0 (by ring)
  simp only [smul_eq_mul] at h
  rw [show r₀ + t * (r₁ - r₀) = (1 - t) * r₀ + t * r₁ by ring]
  exact h

/-- Bernoulli for the exponent `-r` -/
theorem tangent_neg {z r : ℝ} (hz : 0 < z) (hr : 0 ≤ r) : (1 - r * (z - 1)) * z ^ r ≤ 1 := by
  have h1 := Real.log_le_sub_one_of_pos hz
  have h2 := mul_le_mul_of_nonneg_left h1 hr
  have h3 := Real.add_one_le_exp (-(Real.log z * r))
  have h4 : 1 - r * (z - 1) ≤ Real.exp (-(Real.log z * r)) := by linarith
  have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (Real.log z * r)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, ← Real.rpow_def_of_pos hz] at h5
  exact h5

/-- The lower bound for `λ` from one value of `a`. -/
theorem lam_four {r c : ℝ} (hr : 0 < r) (h0 : 0 < c) (h1 : c < 1) :
    (3 * c * c * (1 - c) + (1 - c) * (1 - c) * (1 - c)) * c * c ^ r + (c * c * c + 3 * c * (1 - c) * (1 - c)) * (1 - c) * (1 - c) ^ r ≤
      6 * lam 4 (1 + r) := by
  have h := AdmPart.lam_ge_at (k := 4) (by norm_num) (show (0 : ℝ) < 1 + r by linarith) h0.le h1.le
  have h2 : (((4 - 1 : ℕ).factorial : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h2, Real.rpow_add h0, Real.rpow_add (by linarith : 0 < 1 - c), Real.rpow_one, Real.rpow_one] at h
  refine le_trans (le_of_eq ?_) h
  have h3 : Po 4 c = 3 * c * c * (1 - c) + (1 - c) * (1 - c) * (1 - c) := by unfold Po; norm_num; ring
  have h4 : Pe 4 c = c * c * c + 3 * c * (1 - c) * (1 - c) := by
    have : ¬ Odd 4 := by decide
    unfold Pe; simp only [this, ite_false]; norm_num; ring
  rw [h3, h4]; ring

/-- The lower bound for `6 λ / a ^ r`, for `r ≤ r₁ < r₂`. The numbers `p₁, q₁` are lower bounds at `r₁`, `p₂, q₂` upper bounds at `r₂`. -/
theorem Lam_le {r r₁ r₂ a a₀ c p₁ p₂ q₁ q₂ Λ : ℝ} (hr : 0 < r) (h1 : r ≤ r₁) (h2 : r₁ < r₂) (ha : 0 < a) (ha₀ : 0 < a₀) (h0 : 0 < c)
    (hc : c < 1) (hp₁ : p₁ ≤ (c / a₀) ^ r₁) (hp₂ : (c / a₀) ^ r₂ ≤ p₂) (hq₁ : q₁ ≤ ((1 - c) / a₀) ^ r₁) (hq₂ : ((1 - c) / a₀) ^ r₂ ≤ q₂)
    (hpos : 0 ≤ a₀ - r * (a - a₀))
    (h : 0 ≤ ((3 * c * c * (1 - c) + (1 - c) * (1 - c) * (1 - c)) * c * ((r₂ - r) * p₁ - (r₁ - r) * p₂) +
      (c * c * c + 3 * c * (1 - c) * (1 - c)) * (1 - c) * ((r₂ - r) * q₁ - (r₁ - r) * q₂)) * (a₀ - r * (a - a₀)) - a₀ * (r₂ - r₁) * Λ) :
    Λ * a ^ r ≤ 6 * lam 4 (1 + r) := by
  have hc' : 0 < 1 - c := by linarith
  have hy : 0 < c / a₀ := div_pos h0 ha₀
  have hy' : 0 < (1 - c) / a₀ := div_pos hc' ha₀
  set P := (3 * c * c * (1 - c) + (1 - c) * (1 - c) * (1 - c)) * c with hP
  set Q := (c * c * c + 3 * c * (1 - c) * (1 - c)) * (1 - c) with hQ
  have hP0 : 0 ≤ P := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have e1 : (r₂ - r) * p₁ - (r₁ - r) * p₂ ≤ (r₂ - r₁) * (c / a₀) ^ r := by
    have h3 := secant hy h1 h2
    have h4 := mul_le_mul_of_nonneg_left hp₁ (show 0 ≤ r₂ - r by linarith)
    have h5 := mul_le_mul_of_nonneg_left hp₂ (show 0 ≤ r₁ - r by linarith)
    linarith
  have e2 : (r₂ - r) * q₁ - (r₁ - r) * q₂ ≤ (r₂ - r₁) * ((1 - c) / a₀) ^ r := by
    have h3 := secant hy' h1 h2
    have h4 := mul_le_mul_of_nonneg_left hq₁ (show 0 ≤ r₂ - r by linarith)
    have h5 := mul_le_mul_of_nonneg_left hq₂ (show 0 ≤ r₁ - r by linarith)
    linarith
  set W := P * (c / a₀) ^ r + Q * ((1 - c) / a₀) ^ r with hW
  have hW0 : 0 ≤ W := by positivity
  have h3 : (r₂ - r₁) * (a₀ * Λ) ≤ (r₂ - r₁) * (W * (a₀ - r * (a - a₀))) := by
    have h4 := mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left e1 hP0) (mul_le_mul_of_nonneg_left e2 hQ0)) hpos
    have h5 : (P * ((r₂ - r₁) * (c / a₀) ^ r) + Q * ((r₂ - r₁) * ((1 - c) / a₀) ^ r)) * (a₀ - r * (a - a₀)) =
        (r₂ - r₁) * (W * (a₀ - r * (a - a₀))) := by rw [hW]; ring
    linarith
  have h4 : a₀ * Λ ≤ W * (a₀ - r * (a - a₀)) := le_of_mul_le_mul_left h3 (by linarith)
  have har : 0 < a ^ r := Real.rpow_pos_of_pos ha r
  have h5 : (a₀ - r * (a - a₀)) * a ^ r ≤ a₀ * a₀ ^ r := by
    have h6 := tangent_neg (div_pos ha ha₀) hr.le
    rw [Real.div_rpow ha.le ha₀.le] at h6
    have h7 : 0 < a₀ ^ r := Real.rpow_pos_of_pos ha₀ r
    have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ a₀ * a₀ ^ r by positivity)
    refine le_trans (le_of_eq ?_) (h8.trans (le_of_eq (mul_one _)))
    field_simp
  have h6 : W * a₀ ^ r = P * c ^ r + Q * (1 - c) ^ r := by
    have h7 : 0 < a₀ ^ r := Real.rpow_pos_of_pos ha₀ r
    rw [hW, Real.div_rpow h0.le ha₀.le, Real.div_rpow hc'.le ha₀.le]
    field_simp
  have h7 : a₀ * (Λ * a ^ r) ≤ a₀ * (P * c ^ r + Q * (1 - c) ^ r) := by
    calc a₀ * (Λ * a ^ r) = a₀ * Λ * a ^ r := by ring
      _ ≤ W * (a₀ - r * (a - a₀)) * a ^ r := mul_le_mul_of_nonneg_right h4 har.le
      _ = W * ((a₀ - r * (a - a₀)) * a ^ r) := by ring
      _ ≤ W * (a₀ * a₀ ^ r) := mul_le_mul_of_nonneg_left h5 hW0
      _ = a₀ * (W * a₀ ^ r) := by ring
      _ = _ := by rw [h6]
  exact (le_of_mul_le_mul_left h7 ha₀).trans (lam_four hr h0 hc)

/-- `1 - x ^ r` is at most a constant times `2 a - 1`. -/
theorem one_sub_pow_le {a r : ℝ} (ha : 1 / 2 ≤ a) (ha1 : a < 1) (hr : r ≤ 2) : 1 - ((1 - a) / a) ^ r ≤ 4 * (2 * a - 1) := by
  have h0 : 0 < a := by linarith
  have hx : 0 < (1 - a) / a := div_pos (by linarith) h0
  have hx1 : (1 - a) / a ≤ 1 := (div_le_one h0).2 (by linarith)
  have h1 : ((1 - a) / a) ^ (2 : ℝ) ≤ ((1 - a) / a) ^ r := Real.rpow_le_rpow_of_exponent_ge hx hx1 hr
  have h2 : ((1 - a) / a) ^ (2 : ℝ) = ((1 - a) / a) ^ 2 := by norm_cast
  rw [h2] at h1
  have h3 : 1 - ((1 - a) / a) ^ 2 ≤ 4 * (2 * a - 1) := by
    have h4 : 1 - ((1 - a) / a) ^ 2 = (2 * a - 1) / a ^ 2 := by field_simp; ring
    rw [h4, div_le_iff₀ (by positivity)]
    have h5 : 1 ≤ 4 * a ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * a - 1 by linarith)
    linarith
  linarith

end Powers.Band
