import PowersFive.Low.Corner.Main
import PowersFive.Corner2

/-!
# The powers for `q = p - 1 ≤ 1/10`, `a` near `2/3`, to second order

* `half_box`: `(1 - 2 ^ (-q)) / q = l0 - l1 q + x`, `0 ≤ x ≤ 10⁻⁶ + l3 q`;
* `quot_box`: bounds for `(1 - (b/a) ^ q) / q - (9/2) (a - 2/3)`;
* `rho2`: `ρ ^ q ≤ 1 - (c - c' q) q`;
* `target2`: the constant target in units of `(2/3) ^ q`.
-/

namespace PowersFive.Low.Band

open Powers PowersFive.Dual PowersFive.Low.Corner

variable {q : ℝ}

theorem exp_le {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h4 : 0 ≤ 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  have h5 := mul_le_mul_of_nonneg_left h1 h4
  nlinarith [sq_nonneg (x ^ 2)]

theorem le_exp {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : 1 - x + x ^ 2 / 2 - 2 / 9 * x ^ 3 ≤ Real.exp (-x) := by
  have h2 := Real.exp_bound (x := -x) (by rw [abs_neg, abs_of_nonneg hx]; exact hx1) (n := 3) (by norm_num)
  rw [abs_neg, abs_of_nonneg hx] at h2
  have h3 := (abs_le.1 h2).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h3
  linarith

/-- `r ^ q = 1 - q l` with `M - q M² / 2 ≤ l ≤ M - q M² / 2 + 2/9 q² M³`, `M = - log r`. -/
theorem quad_pow {r M : ℝ} (hr : 0 < r) (hM : M = -Real.log r) (h0 : 0 ≤ M) (hq : 0 < q) (h1 : M * q ≤ 1) :
    M - q * M ^ 2 / 2 ≤ (1 - r ^ q) / q ∧ (1 - r ^ q) / q ≤ M - q * M ^ 2 / 2 + 2 / 9 * q ^ 2 * M ^ 3 := by
  have e : r ^ q = Real.exp (-(M * q)) := by rw [Real.rpow_def_of_pos hr, hM]; congr 1; ring
  have hx : 0 ≤ M * q := mul_nonneg h0 hq.le
  have h2 := exp_le hx
  have h3 := le_exp hx h1
  rw [e, le_div_iff₀ hq, div_le_iff₀ hq]
  constructor <;> nlinarith

theorem half_box {l3 : ℝ} (hq : 0 < q) {q1 : ℝ} (hq1 : q ≤ q1) (hq2 : q1 ≤ 1 / 10) (hl : 74006 / 1000000 * q1 ≤ l3) :
    693147 / 1000000 + -(240227 / 1000000) * q ≤ l2 q ∧ l2 q ≤ 693147 / 1000000 + -(240227 / 1000000) * q + (1 / 1000000 + l3 * q) := by
  have l1 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have e : Real.log 2 = -Real.log (1 / 2) := by rw [one_div, Real.log_inv, neg_neg]
  obtain ⟨M, hM⟩ : ∃ M, M = Real.log 2 := ⟨_, rfl⟩
  rw [← hM] at l1 l2' e
  have h := quad_pow (show (0 : ℝ) < 1 / 2 by norm_num) e (by linarith) hq (by nlinarith)
  have a1 : M ^ 2 ≤ (0.6931471808 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) l2'.le 2
  have a2 : (0.6931471803 : ℝ) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by norm_num) l1.le 2
  have a3 : M ^ 3 ≤ (0.6931471808 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) l2'.le 3
  norm_num at a1 a2 a3 l1 l2'
  have b1 := mul_le_mul_of_nonneg_left a1 hq.le
  have b2 := mul_le_mul_of_nonneg_left a2 hq.le
  have b3 := mul_le_mul_of_nonneg_left a3 (sq_nonneg q)
  have b4 : q ^ 2 * (74006 / 1000000) ≤ l3 * q := by nlinarith
  rw [l2]
  constructor <;> nlinarith [h.1, h.2, sq_nonneg q]

set_option maxHeartbeats 400000 in
theorem quot_box {a q0 q1 D lo hi : ℝ} (h0 : 0 < q0) (hq : q0 ≤ q) (hq1 : q ≤ q1) (hq2 : q1 ≤ 1 / 10) (ha : 0 ≤ a - 2 / 3) (ha1 : a - 2 / 3 ≤ D) (hD : D ≤ 1 / 50)
    (hlo : lo ≤ 693147 / 1000000 - 9 / 8 * D ^ 2 - q1 / 2 * (693148 / 1000000 + 9 / 2 * D + 10 * D ^ 2) ^ 2)
    (hhi : 693148 / 1000000 + 10 * D ^ 2 - q0 * ((693147 / 1000000) ^ 2 * (1 / 2 - 2 / 9 * (q1 * (693148 / 1000000 + 9 / 2 * D + 10 * D ^ 2)))) ≤ hi) :
    lo ≤ l5 q a ∧ l5 q a ≤ hi := by
  have a0 : 0 < a := by linarith
  have b0 : 0 < 1 - a := by linarith
  have q0' : 0 < q := h0.trans_le hq
  obtain ⟨d, hd⟩ : ∃ d, d = a - 2 / 3 := ⟨_, rfl⟩
  rw [← hd] at ha ha1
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
    rw [le_div_iff₀ (by linarith)]; nlinarith [pow_nonneg ha 3]
  have m6 : (1 - 3 * d)⁻¹ ≤ 1 + 3 * d + 10 * d ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.2 (ha1.trans hD))]
  have m7 : d ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ ha ha1 2
  obtain ⟨M, hM⟩ : ∃ M, M = -Real.log ((1 - a) / a) := ⟨_, rfl⟩
  rw [← hM] at e
  obtain ⟨H, hH⟩ : ∃ H, H = 693148 / 1000000 + 9 / 2 * D + 10 * D ^ 2 := ⟨_, rfl⟩
  rw [← hH] at hlo hhi
  norm_num at l1 l2
  have n1 : 693147 / 1000000 ≤ M := by
    have : 0 ≤ Real.log (1 + 3 / 2 * d) := Real.log_nonneg (by linarith)
    linarith
  have n2 : M ≤ H := by linarith
  have H1 : H ≤ 1 := by rw [hH]; nlinarith
  have n6 : M ≤ 693148 / 1000000 + 9 / 2 * d + 10 * D ^ 2 := by linarith
  have n7 : 693147 / 1000000 + 9 / 2 * d - 9 / 8 * D ^ 2 ≤ M := by linarith
  have hMq : M * q ≤ q1 * H := by rw [mul_comm]; exact mul_le_mul hq1 n2 (by linarith) (by linarith)
  have h := quad_pow (div_pos b0 a0) hM (by linarith) q0' (hMq.trans (by nlinarith))
  rw [l5, ← hd]
  constructor
  · have : q * M ^ 2 ≤ q1 * H ^ 2 := mul_le_mul hq1 (pow_le_pow_left₀ (by linarith) n2 2) (by positivity) (by linarith)
    linarith only [h.1, this, n7, hlo]
  · have n3 : q0 * ((693147 / 1000000) ^ 2 * (1 / 2 - 2 / 9 * (q1 * H))) ≤ q * (M ^ 2 * (1 / 2 - 2 / 9 * (M * q))) := by
      have n4 : 0 ≤ 1 / 2 - 2 / 9 * (q1 * H) := by nlinarith
      exact mul_le_mul hq (mul_le_mul (pow_le_pow_left₀ (by norm_num) n1 2) (by linarith) n4 (sq_nonneg M)) (mul_nonneg (sq_nonneg _) n4) q0'.le
    have n5 : q * (M ^ 2 * (1 / 2 - 2 / 9 * (M * q))) = q * M ^ 2 / 2 - 2 / 9 * q ^ 2 * M ^ 3 := by ring
    linarith only [h.2, n3, n5, n6, hhi]

/-- `ρ ^ q ≤ 1 - (c - c' q) q` -/
theorem rho2 {ρ c c' : ℝ} (hρ : 0 < ρ) (hc0 : 0 ≤ c) (hc : c ≤ 250) (h : ρ ≤ (1 - c / 250) ^ 250) (h' : c ^ 2 / 2 ≤ c') (hq : 0 ≤ q) : ρ ^ q ≤ 1 - (c - c' * q) * q := by
  have h1 : ρ ≤ Real.exp (-c) := h.trans (by exact_mod_cast Real.one_sub_div_pow_le_exp_neg (n := 250) (t := c) (by exact_mod_cast hc))
  have h2 : ρ ^ q ≤ Real.exp (-(c * q)) := by
    rw [show -(c * q) = -c * q by ring, Real.exp_mul]
    exact Real.rpow_le_rpow hρ.le h1 hq
  have h3 := exp_le (mul_nonneg hc0 hq)
  have h4 := mul_le_mul_of_nonneg_right h' (sq_nonneg q)
  nlinarith

/-- The unit `(2/3) ^ q`. -/
theorem unit2 (hq : 0 ≤ q) (hq1 : q ≤ 1 / 10) : 1 / 32 ≤ (2 / 3 : ℝ) ^ q ∧ (2 / 3 : ℝ) ^ q ≤ 1 := by
  refine ⟨?_, Real.rpow_le_one (by norm_num) (by norm_num) hq⟩
  have := Real.rpow_le_rpow_of_exponent_ge (show (0 : ℝ) < 2 / 3 by norm_num) (by norm_num) (show q ≤ 1 by linarith)
  rw [Real.rpow_one] at this
  linarith

/-- The powers of `a` and `b` in units of `(2/3) ^ q`; `x = a - 2/3` may have both signs. -/
theorem pow2 (hq : 0 < q) (hq1 : q ≤ 1 / 10) {x : ℝ} (hx : -(1 / 3) ≤ x) (hx1 : x ≤ 1 / 3) :
    (2 / 3 + x) ^ q ≤ (2 / 3) ^ q * (1 + 3 / 2 * (q * x)) ∧ (1 / 3 - x) ^ q ≤ (2 / 3) ^ q * ((1 - q * l2 q) * (1 - 3 * (q * x))) := by
  constructor
  · rw [show 2 / 3 + x = 2 / 3 * (1 + 3 / 2 * x) by ring, Real.mul_rpow (by norm_num) (by linarith)]
    have := rpow_one_add_le_one_add_mul_self (show -1 ≤ 3 / 2 * x by linarith) hq.le (by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [show 1 / 3 - x = 2 / 3 * (1 / 2) * (1 + -(3 * x)) by ring, Real.mul_rpow (by norm_num) (by linarith), Real.mul_rpow (by norm_num) (by norm_num),
      l2, mul_div_cancel₀ _ hq.ne', sub_sub_cancel, mul_assoc]
    have := rpow_one_add_le_one_add_mul_self (show -1 ≤ -(3 * x) by linarith) hq.le (by linarith)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)

/-- The constant target in units of `(2/3) ^ q`. -/
theorem target2 (hq : 0 < q) (hq1 : q ≤ 1 / 10) :
    (40 / 81 * (1 - 1 / 3 * (q * l2 q)) + (21 / 1250 + 3 / 125 * q) * (q * q)) * (2 / 3) ^ q ≤ 24 * lam 5 (1 + q) := by
  refine le_trans ?_ (cornerTarget2 hq.le (by linarith))
  rw [show (1 / 3 : ℝ) = 2 / 3 * (1 / 2) by norm_num, Real.mul_rpow (by norm_num) (by norm_num), l2, mul_div_cancel₀ _ hq.ne']
  have h1 := mul_le_mul_of_nonneg_left (unit2 hq.le hq1).2 (show 0 ≤ (21 / 1250 + 3 / 125 * q) * (q * q) by positivity)
  nlinarith

end PowersFive.Low.Band
