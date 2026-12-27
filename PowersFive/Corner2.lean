import PowersFive.Corner

/-!
# A sharper target near `a = 2/3`

`24 F_{5,1+q}(2/3) + (21/1250 + 3/125 q) q²` is at most `24 lam 5 (1 + q)` for `0 ≤ q ≤ 3/25`. The value is taken at `a = 2/3 + q/8`, as in `PowersFive.Corner`.
-/

namespace PowersFive

open Powers

/-- `(1 - y) ^ q ≥ 1 - q (y + y²/2 + y³/2)` for `y ≤ 1/9` -/
theorem one_sub_rpow_ge' {y q : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1 / 9) (hq : 0 ≤ q) : 1 - q * (y + y ^ 2 / 2 + 1 / 2 * y ^ 3) ≤ (1 - y) ^ q := by
  have h0 : 0 < 1 - y := by linarith
  have h2 : -(y + y ^ 2 / 2 + 1 / 2 * y ^ 3) ≤ Real.log (1 - y) := by
    have h6 := Real.abs_log_sub_add_sum_range_le (x := y) (by rw [abs_of_nonneg hy]; linarith) 3
    rw [abs_of_nonneg hy] at h6
    have h7 := (abs_le.1 h6).1
    norm_num [Finset.sum_range_succ] at h7
    have h8 : y ^ 4 / (1 - y) ≤ 1 / 6 * y ^ 3 := by
      rw [div_le_iff₀ h0]
      nlinarith [mul_nonneg (pow_nonneg hy 3) (show 0 ≤ 1 / 9 - y by linarith)]
    linarith
  rw [Real.rpow_def_of_pos h0]
  have h3 := Real.add_one_le_exp (Real.log (1 - y) * q)
  nlinarith [mul_le_mul_of_nonneg_left h2 hq]

/-- `(1/3) ^ q ≥ 1 - t + t²/2 - 2/9 t³` with `t = 1101/1000 q` -/
theorem third_rpow_ge {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 3 / 25) :
    1 - 1101 / 1000 * q + (1101 / 1000 * q) ^ 2 / 2 - 2 / 9 * (1101 / 1000 * q) ^ 3 ≤ (1 / 3 : ℝ) ^ q := by
  have t0 : 0 ≤ 1101 / 1000 * q := by linarith
  have h1 : Real.exp (-(1101 / 1000 * q)) ≤ (1 / 3 : ℝ) ^ q := by
    rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv]
    exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right log_three_le hq])
  have h2 := Real.exp_bound (x := -(1101 / 1000 * q)) (by rw [abs_neg, abs_of_nonneg t0]; linarith) (n := 3) (by norm_num)
  rw [abs_neg, abs_of_nonneg t0] at h2
  have h3 := (abs_le.1 h2).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h3
  linarith

/-- the coefficient of `(1/3) ^ q`, up to a constant -/
noncomputable def cY2 (q : ℝ) : ℝ := ((2 / 3 + q / 8) ^ 4 + 6 * (2 / 3 + q / 8) ^ 2 * (1 - (2 / 3 + q / 8)) ^ 2) * (1 - (2 / 3 + q / 8)) *
  (1 - q * (3 * q / 8 + (3 * q / 8) ^ 2 / 2 + 1 / 2 * (3 * q / 8) ^ 3)) - 40 / 243

theorem pow_le_pow_mul2 {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 3 / 25) (m j : ℕ) : q ^ (m + j) ≤ q ^ m * (3 / 25) ^ j := by
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hq' j) (pow_nonneg hq m)

theorem cX_nonneg2 {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 3 / 25) : 0 ≤ cX q := by
  have pw : ∀ m : ℕ, 0 ≤ q ^ m := fun m => pow_nonneg hq m
  have g := fun j => pow_le_pow_mul2 hq hq' 1 j
  have g2 := g 2; have g3 := g 3; have g4 := g 4; have g5 := g 5; have g6 := g 6; have g7 := g 7
  norm_num at g2 g3 g4 g5 g6 g7
  unfold cX
  linarith [pw 2, pw 3, pw 4, pw 5, pw 6, pw 7, pw 8]

theorem cS_ge2 {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 3 / 25) : 1 / 100 * q ^ 2 ≤ (1 + 6931 / 10000 * q + 24 / 100 * q ^ 2) * cX q + cY2 q := by
  have pw : ∀ m : ℕ, 0 ≤ q ^ m := fun m => pow_nonneg hq m
  have g := fun j => pow_le_pow_mul2 hq hq' 2 j
  have g2 := g 2; have g3 := g 3; have g4 := g 4; have g5 := g 5; have g6 := g 6; have g7 := g 7; have g8 := g 8
  norm_num at g2 g3 g4 g5 g6 g7 g8
  unfold cX cY2
  linarith [pw 2, pw 3, pw 4, pw 5, pw 6, pw 7, pw 8, pw 9, pw 10]

theorem cR_ge2 {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 3 / 25) : (21 / 1250 + 3 / 125 * q) * q ^ 2 ≤
    (1 - 1101 / 1000 * q + (1101 / 1000 * q) ^ 2 / 2 - 2 / 9 * (1101 / 1000 * q) ^ 3) * ((1 + 6931 / 10000 * q + 24 / 100 * q ^ 2) * cX q + cY2 q) := by
  have pw : ∀ m : ℕ, 0 ≤ q ^ m := fun m => pow_nonneg hq m
  have g := fun j => pow_le_pow_mul2 hq hq' 3 j
  have g1 := g 1; have g3 := g 3; have g4 := g 4; have g5 := g 5; have g6 := g 6; have g7 := g 7; have g8 := g 8; have g9 := g 9; have g10 := g 10
  norm_num at g1 g3 g4 g5 g6 g7 g8 g9 g10
  have g0 := pow_le_pow_mul2 hq hq' 2 1
  norm_num at g0
  unfold cX cY2
  linarith [pw 2, pw 3, pw 4, pw 5, pw 6, pw 7, pw 8, pw 9, pw 10, pw 11, pw 12, pw 13]

/-- The target `F_p(2/3) + (21/1250 + 3/125 q) q²`, `p = 1 + q`. -/
theorem cornerTarget2 {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 3 / 25) :
    40 / 81 * ((2 / 3) * (2 / 3 : ℝ) ^ q + (1 / 3) * (1 / 3 : ℝ) ^ q) + (21 / 1250 + 3 / 125 * q) * q ^ 2 ≤ 24 * lam 5 (1 + q) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (2 / 3 : ℝ) ^ q := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (1 / 3 : ℝ) ^ q := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  have B1 := third_rpow_ge hq hq'
  rw [← hB] at B1
  have A1 : (1 + 6931 / 10000 * q + 24 / 100 * q ^ 2) * B ≤ A := by
    have e : A = 2 ^ q * B := by rw [hA, hB, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ B0.le
    rw [Real.rpow_def_of_pos (by norm_num)]
    have l1 : 6931 / 10000 * q ≤ Real.log 2 * q := mul_le_mul_of_nonneg_right (by linarith [Real.log_two_gt_d9]) hq
    have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ Real.log 2 * q by linarith)
    have l2 : (6931 / 10000 * q) ^ 2 ≤ (Real.log 2 * q) ^ 2 := pow_le_pow_left₀ (by linarith) l1 2
    nlinarith [sq_nonneg q]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 / 3 + q / 8 := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; linarith
  have b0 : 0 < 1 - a := by rw [ha]; linarith
  have ea : A * (1 + q * (3 * q / 16 - (3 * q / 16) ^ 2 / 2)) ≤ a ^ q := by
    have : a = 2 / 3 * (1 + 3 * q / 16) := by rw [ha]; ring
    rw [this, Real.mul_rpow (by norm_num) (by linarith), ← hA]
    exact mul_le_mul_of_nonneg_left (one_add_rpow_ge (by linarith) hq) (by rw [hA]; positivity)
  have eb : B * (1 - q * (3 * q / 8 + (3 * q / 8) ^ 2 / 2 + 1 / 2 * (3 * q / 8) ^ 3)) ≤ (1 - a) ^ q := by
    have : 1 - a = 1 / 3 * (1 - 3 * q / 8) := by rw [ha]; ring
    rw [this, Real.mul_rpow (by norm_num) (by linarith), ← hB]
    exact mul_le_mul_of_nonneg_left (one_sub_rpow_ge' (by linarith) (by linarith) hq) B0.le
  have key := Dual.targetS (1 + q) a _ (by linarith) a0.le (by linarith) le_rfl
  rw [Real.rpow_add a0, Real.rpow_add b0, Real.rpow_one, Real.rpow_one] at key
  refine le_trans ?_ key
  have P0 : 0 ≤ (4 * a ^ 3 * (1 - a) + 4 * a * (1 - a) ^ 3) * a := by positivity
  have Q0 : 0 ≤ (a ^ 4 + 6 * a ^ 2 * (1 - a) ^ 2) * (1 - a) := by positivity
  have k1 := mul_le_mul_of_nonneg_left ea P0
  have k2 := mul_le_mul_of_nonneg_left eb Q0
  have m1 := mul_le_mul_of_nonneg_right A1 (cX_nonneg2 hq hq')
  have S0 := cS_ge2 hq hq'
  have fin := cR_ge2 hq hq'
  have m2 := mul_le_mul_of_nonneg_right B1 ((mul_nonneg (by norm_num) (sq_nonneg q)).trans S0)
  have e1 : (4 * a ^ 3 * (1 - a) + 4 * a * (1 - a) ^ 3) * a * (A * (1 + q * (3 * q / 16 - (3 * q / 16) ^ 2 / 2))) = A * cX q + A * (80 / 243) := by
    rw [ha]; unfold cX; ring
  have e2 : (a ^ 4 + 6 * a ^ 2 * (1 - a) ^ 2) * (1 - a) * (B * (1 - q * (3 * q / 8 + (3 * q / 8) ^ 2 / 2 + 1 / 2 * (3 * q / 8) ^ 3))) =
      B * cY2 q + B * (40 / 243) := by rw [ha]; unfold cY2; ring
  rw [e1] at k1
  rw [e2] at k2
  rw [← hA, ← hB]
  linarith

end PowersFive
