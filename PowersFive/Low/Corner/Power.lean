import PowersFive.Low.Corner.Region
import PowersFive.Corner

/-!
# The powers near `p = 1`, `a = 2/3`

With `q = p - 1 ∈ (0, 1/100]`:
* `lam_box`: `(1 - 2 ^ (-q)) / q ∈ [3453/5000, 1733/2500]`, for the regions 1-4 with the unit `(2/3) ^ q`;
* `lam_box'`: `(1 - (b/a) ^ q) / q - (9/2) (a - 2/3) ∈ [3451/5000, 6947/10000]`, for the regions 5, 6 with the unit `a ^ q`;
* `rho_ok`: `ρ ^ q ≤ 1 - c q` for the two values of `ρ`.
-/

namespace PowersFive.Low.Corner

open Powers PowersFive.Dual

variable {q : ℝ}

/-- `r ^ q = 1 - q l` with `M - q M² / 2 ≤ l ≤ M`, `M = - log r`. -/
theorem lin_pow {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hq : 0 < q) :
    -Real.log r - q * Real.log r ^ 2 / 2 ≤ (1 - r ^ q) / q ∧ (1 - r ^ q) / q ≤ -Real.log r := by
  have hM : 0 ≤ -Real.log r := by linarith [Real.log_nonpos hr.le hr1]
  obtain ⟨M, hM'⟩ : ∃ M, M = -Real.log r := ⟨_, rfl⟩
  have e : r ^ q = Real.exp (-(M * q)) := by rw [Real.rpow_def_of_pos hr, hM']; congr 1; ring
  rw [show Real.log r = -M by rw [hM']; ring, neg_neg]
  rw [← hM'] at hM
  have hx : 0 ≤ M * q := mul_nonneg hM hq.le
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 := Real.add_one_le_exp (-(M * q))
  have h3 : Real.exp (-(M * q)) ≤ 1 - M * q + (M * q) ^ 2 / 2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h4 : 0 ≤ 1 - M * q + (M * q) ^ 2 / 2 := by nlinarith [sq_nonneg (M * q - 1)]
    have h5 := mul_le_mul_of_nonneg_left h1 h4
    nlinarith [sq_nonneg ((M * q) ^ 2)]
  rw [e, le_div_iff₀ hq, div_le_iff₀ hq]
  constructor <;> nlinarith

theorem half_pow (hq : 0 < q) (hq1 : q ≤ 1 / 100) : 3453 / 5000 ≤ (1 - (1 / 2 : ℝ) ^ q) / q ∧ (1 - (1 / 2 : ℝ) ^ q) / q ≤ 1733 / 2500 := by
  have h := lin_pow (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num) hq
  have e : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [e, neg_neg, neg_sq] at h
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have l3 : q * Real.log 2 ^ 2 ≤ 1 / 100 * (6932 / 10000) ^ 2 := mul_le_mul hq1 (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity) (by norm_num)
  norm_num at l3
  constructor <;> linarith [h.1, h.2]

theorem quot_pow {a : ℝ} (hq : 0 < q) (hq1 : q ≤ 1 / 100) (ha : 2 / 3 ≤ a) (ha1 : a ≤ 677 / 1000) :
    3451 / 5000 ≤ (1 - ((1 - a) / a) ^ q) / q - 9 / 2 * (a - 2 / 3) ∧ (1 - ((1 - a) / a) ^ q) / q - 9 / 2 * (a - 2 / 3) ≤ 6947 / 10000 := by
  have a0 : 0 < a := by linarith
  have b0 : 0 < 1 - a := by linarith
  have h := lin_pow (div_pos b0 a0) (by rw [div_le_one a0]; linarith) hq
  obtain ⟨d, hd⟩ : ∃ d, d = a - 2 / 3 := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by linarith
  have d1 : d ≤ 31 / 3000 := by linarith
  have e : -Real.log ((1 - a) / a) = Real.log 2 + Real.log (1 + 3 / 2 * d) - Real.log (1 - 3 * d) := by
    rw [Real.log_div b0.ne' a0.ne', show 1 - a = (1 - 3 * d) / 3 by rw [hd]; ring, show a = 2 * (1 + 3 / 2 * d) / 3 by rw [hd]; ring,
      Real.log_div (by linarith) (by norm_num), Real.log_div (by linarith) (by norm_num), Real.log_mul (by norm_num) (by linarith)]
    ring
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have m1 := Real.log_le_sub_one_of_pos (show 0 < 1 + 3 / 2 * d by linarith)
  have m2 := Real.log_le_sub_one_of_pos (show 0 < 1 - 3 * d by linarith)
  have m3 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - 3 * d by linarith)
  have m4 := Real.le_log_one_add_of_nonneg (show 0 ≤ 3 / 2 * d by linarith)
  have m5 : 3 / 2 * d - 9 / 8 * d ^ 2 ≤ 2 * (3 / 2 * d) / (3 / 2 * d + 2) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith [pow_nonneg d0 3]
  have m6 : (1 - 3 * d)⁻¹ ≤ 1 + 3 * d + 10 * d ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.2 d1)]
  have m7 : d ^ 2 ≤ (31 / 3000) ^ 2 := pow_le_pow_left₀ d0 d1 2
  norm_num at m7
  obtain ⟨M, hM⟩ : ∃ M, M = -Real.log ((1 - a) / a) := ⟨_, rfl⟩
  rw [show Real.log ((1 - a) / a) = -M by rw [hM]; ring, neg_neg, neg_sq] at h
  rw [← hM] at e
  have m8 : q * M ^ 2 ≤ 1 / 100 * (741 / 1000) ^ 2 := mul_le_mul hq1 (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity) (by norm_num)
  norm_num at m8
  rw [← hd]
  constructor <;> linarith [h.1, h.2]

/-- `ρ ^ q ≤ 1 - c q` on `[0, 1/100]` if it holds at `1/100`. -/
theorem rho_ok {ρ c : ℝ} (hρ : 0 < ρ) (hc : c ≤ 100) (h : ρ ≤ (1 - c / 100) ^ 100) (hq : 0 ≤ q) (hq1 : q ≤ 1 / 100) : ρ ^ q ≤ 1 - c * q := by
  have h0 : 0 ≤ 1 - c / 100 := by linarith
  have h1 : ρ ^ q ≤ (1 - c / 100) ^ (100 * q) := by
    rw [Real.rpow_mul h0]
    exact Real.rpow_le_rpow hρ.le (by exact_mod_cast h) hq
  have h2 := rpow_one_add_le_one_add_mul_self (show -1 ≤ -(c / 100) by linarith) (show 0 ≤ 100 * q by linarith) (by linarith)
  rw [← sub_eq_add_neg] at h2
  linarith

theorem rho54 (hq : 0 ≤ q) (hq1 : q ≤ 1 / 100) : (31 / 54 : ℝ) ^ q ≤ 1 - 5533 / 10000 * q := rho_ok (by norm_num) (by norm_num) (by norm_num) hq hq1

theorem rho56 (hq : 0 ≤ q) (hq1 : q ≤ 1 / 100) : (17 / 28 : ℝ) ^ q ≤ 1 - 311 / 625 * q := rho_ok (by norm_num) (by norm_num) (by norm_num) hq hq1

/-- The unit `(2/3) ^ q`. -/
theorem unit23 (hq : 0 ≤ q) (hq1 : q ≤ 1 / 100) : 1 / 32 ≤ (2 / 3 : ℝ) ^ q ∧ (2 / 3 : ℝ) ^ q ≤ 1 := by
  refine ⟨?_, Real.rpow_le_one (by norm_num) (by norm_num) hq⟩
  have := Real.rpow_le_rpow_of_exponent_ge (show (0 : ℝ) < 2 / 3 by norm_num) (by norm_num) (show q ≤ 1 by linarith)
  rw [Real.rpow_one] at this
  linarith

/-- The powers of `a` and `b` in units of `(2/3) ^ q`; `x = a - 2/3` may have both signs. -/
theorem pow23 (hq : 0 < q) (hq1 : q ≤ 1 / 100) {x : ℝ} (hx : -(1 / 3) ≤ x) (hx1 : x ≤ 1 / 3) :
    (2 / 3 + x) ^ q ≤ (2 / 3) ^ q * (1 + 3 / 2 * (q * x)) ∧
      (1 / 3 - x) ^ q ≤ (2 / 3) ^ q * ((1 - q * ((1 - (1 / 2 : ℝ) ^ q) / q)) * (1 - 3 * (q * x))) := by
  constructor
  · rw [show 2 / 3 + x = 2 / 3 * (1 + 3 / 2 * x) by ring, Real.mul_rpow (by norm_num) (by linarith)]
    have := rpow_one_add_le_one_add_mul_self (show -1 ≤ 3 / 2 * x by linarith) hq.le (by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [show 1 / 3 - x = 2 / 3 * (1 / 2) * (1 + -(3 * x)) by ring, Real.mul_rpow (by norm_num) (by linarith), Real.mul_rpow (by norm_num) (by norm_num),
      mul_div_cancel₀ _ hq.ne', sub_sub_cancel, mul_assoc]
    have := rpow_one_add_le_one_add_mul_self (show -1 ≤ -(3 * x) by linarith) hq.le (by linarith)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)

/-- The target in units of `(2/3) ^ q`. -/
theorem target23 (hq : 0 < q) (hq1 : q ≤ 1 / 100) :
    (40 / 81 * (1 - 1 / 3 * (q * ((1 - (1 / 2 : ℝ) ^ q) / q))) + 33 / 2000 * (q * q)) * (2 / 3) ^ q ≤ 24 * lam 5 (1 + q) := by
  refine le_trans ?_ (cornerTarget hq.le (by linarith))
  rw [show (1 / 3 : ℝ) = 2 / 3 * (1 / 2) by norm_num, Real.mul_rpow (by norm_num) (by norm_num), mul_div_cancel₀ _ hq.ne']
  have h1 := mul_le_mul_of_nonneg_left (unit23 hq.le hq1).2 (mul_nonneg hq.le hq.le)
  nlinarith

end PowersFive.Low.Corner
