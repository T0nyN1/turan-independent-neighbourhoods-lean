import PowersFive.Dual

/-!
# The target near `a = 2/3` for exponents close to `1`

`24 F_{5,1+q}(2/3) + (33/2000) q²` is at most `24 lam 5 (1 + q)` for `0 ≤ q ≤ 1/10`. The value is taken at `a = 2/3 + q/8`.
-/

namespace PowersFive

open Powers

/-- `log 3 ≤ 1.101` -/
theorem log_three_le : Real.log 3 ≤ 1101 / 1000 := by
  have h1 : (3 : ℝ) ^ (17 : ℕ) ≤ 2 ^ (27 : ℕ) := by norm_num
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow] at h2
  have h3 := Real.log_two_lt_d9
  push_cast at h2
  linarith

/-- `(1 + x) ^ q ≥ 1 + q (x - x² / 2)` -/
theorem one_add_rpow_ge {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) : 1 + q * (x - x ^ 2 / 2) ≤ (1 + x) ^ q := by
  have h0 : 0 < 1 + x := by linarith
  have h1 := Real.le_log_one_add_of_nonneg hx
  have h2 : x - x ^ 2 / 2 ≤ 2 * x / (x + 2) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg hx 3]
  rw [Real.rpow_def_of_pos h0]
  have h3 := Real.add_one_le_exp (Real.log (1 + x) * q)
  nlinarith [mul_le_mul_of_nonneg_left (h2.trans h1) hq]

/-- `(1 - y) ^ q ≥ 1 - q (y + 11/10 y²)` for `y ≤ 1/11` -/
theorem one_sub_rpow_ge {y q : ℝ} (hy' : y ≤ 1 / 11) (hq : 0 ≤ q) : 1 - q * (y + 11 / 10 * y ^ 2) ≤ (1 - y) ^ q := by
  have h0 : 0 < 1 - y := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos h0
  have h2 : -(y + 11 / 10 * y ^ 2) ≤ 1 - (1 - y)⁻¹ := by
    have : (1 - y)⁻¹ ≤ 1 + (y + 11 / 10 * y ^ 2) := by
      rw [inv_le_iff_one_le_mul₀ h0]
      nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ 1 / 11 - y by linarith)]
    linarith
  rw [Real.rpow_def_of_pos h0]
  have h3 := Real.add_one_le_exp (Real.log (1 - y) * q)
  nlinarith [mul_le_mul_of_nonneg_left (h2.trans h1) hq]

/-- the coefficient of `(2/3) ^ q`, up to a constant -/
noncomputable def cX (q : ℝ) : ℝ := (4 * (2 / 3 + q / 8) ^ 3 * (1 - (2 / 3 + q / 8)) + 4 * (2 / 3 + q / 8) * (1 - (2 / 3 + q / 8)) ^ 3) * (2 / 3 + q / 8) *
  (1 + q * (3 * q / 16 - (3 * q / 16) ^ 2 / 2)) - 80 / 243

/-- the coefficient of `(1/3) ^ q`, up to a constant -/
noncomputable def cY (q : ℝ) : ℝ := ((2 / 3 + q / 8) ^ 4 + 6 * (2 / 3 + q / 8) ^ 2 * (1 - (2 / 3 + q / 8)) ^ 2) * (1 - (2 / 3 + q / 8)) *
  (1 - q * (3 * q / 8 + 11 / 10 * (3 * q / 8) ^ 2)) - 40 / 243

theorem pow_le_pow_mul {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10) (m j : ℕ) : q ^ (m + j) ≤ q ^ m * (1 / 10) ^ j := by
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hq' j) (pow_nonneg hq m)

theorem cX_nonneg {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10) : 0 ≤ cX q := by
  have pw : ∀ m : ℕ, 0 ≤ q ^ m := fun m => pow_nonneg hq m
  have g := fun j => pow_le_pow_mul hq hq' 1 j
  have g2 := g 2; have g3 := g 3; have g4 := g 4; have g5 := g 5; have g6 := g 6; have g7 := g 7
  norm_num at g2 g3 g4 g5 g6 g7
  unfold cX
  linarith [pw 2, pw 3, pw 4, pw 5, pw 6, pw 7, pw 8]

theorem cS_ge {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10) : 1 / 100 * q ^ 2 ≤ (1 + 6931 / 10000 * q) * cX q + cY q := by
  have pw : ∀ m : ℕ, 0 ≤ q ^ m := fun m => pow_nonneg hq m
  have g := fun j => pow_le_pow_mul hq hq' 2 j
  have g2 := g 2; have g3 := g 3; have g4 := g 4; have g5 := g 5; have g6 := g 6; have g7 := g 7
  norm_num at g2 g3 g4 g5 g6 g7
  unfold cX cY
  linarith [pw 2, pw 3, pw 4, pw 5, pw 6, pw 7, pw 8, pw 9]

theorem cR_ge {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10) : 33 / 2000 * q ^ 2 ≤ (1 - 1101 / 1000 * q) * ((1 + 6931 / 10000 * q) * cX q + cY q) := by
  have pw : ∀ m : ℕ, 0 ≤ q ^ m := fun m => pow_nonneg hq m
  have g := fun j => pow_le_pow_mul hq hq' 3 j
  have g1 := g 1; have g2 := g 2; have g6 := g 6; have g7 := g 7
  norm_num at g1 g2 g6 g7
  unfold cX cY
  linarith [pw 2, pw 3, pw 4, pw 5, pw 6, pw 7, pw 8, pw 9, pw 10]

/-- The target `F_p(2/3) + (33/2000) q²`, `p = 1 + q`. -/
theorem cornerTarget {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10) :
    40 / 81 * ((2 / 3) * (2 / 3 : ℝ) ^ q + (1 / 3) * (1 / 3 : ℝ) ^ q) + 33 / 2000 * q ^ 2 ≤ 24 * lam 5 (1 + q) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (2 / 3 : ℝ) ^ q := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (1 / 3 : ℝ) ^ q := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  have B1 : 1 - 1101 / 1000 * q ≤ B := by
    have h := Real.add_one_le_exp (Real.log (1 / 3) * q)
    rw [hB, Real.rpow_def_of_pos (by norm_num)]
    have h2 : Real.log (1 / 3) = - Real.log 3 := by rw [one_div, Real.log_inv]
    rw [h2] at h ⊢
    nlinarith [mul_le_mul_of_nonneg_right log_three_le hq]
  have A1 : (1 + 6931 / 10000 * q) * B ≤ A := by
    have e : A = 2 ^ q * B := by rw [hA, hB, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ B0.le
    rw [Real.rpow_def_of_pos (by norm_num)]
    have h := Real.add_one_le_exp (Real.log 2 * q)
    nlinarith [mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hq]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 / 3 + q / 8 := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; linarith
  have b0 : 0 < 1 - a := by rw [ha]; linarith
  have ea : A * (1 + q * (3 * q / 16 - (3 * q / 16) ^ 2 / 2)) ≤ a ^ q := by
    have : a = 2 / 3 * (1 + 3 * q / 16) := by rw [ha]; ring
    rw [this, Real.mul_rpow (by norm_num) (by linarith), ← hA]
    exact mul_le_mul_of_nonneg_left (one_add_rpow_ge (by linarith) hq) (by rw [hA]; positivity)
  have eb : B * (1 - q * (3 * q / 8 + 11 / 10 * (3 * q / 8) ^ 2)) ≤ (1 - a) ^ q := by
    have : 1 - a = 1 / 3 * (1 - 3 * q / 8) := by rw [ha]; ring
    rw [this, Real.mul_rpow (by norm_num) (by linarith), ← hB]
    exact mul_le_mul_of_nonneg_left (one_sub_rpow_ge (by linarith) hq) B0.le
  have key := Dual.targetS (1 + q) a _ (by linarith) a0.le (by linarith) le_rfl
  rw [Real.rpow_add a0, Real.rpow_add b0, Real.rpow_one, Real.rpow_one] at key
  refine le_trans ?_ key
  have P0 : 0 ≤ (4 * a ^ 3 * (1 - a) + 4 * a * (1 - a) ^ 3) * a := by positivity
  have Q0 : 0 ≤ (a ^ 4 + 6 * a ^ 2 * (1 - a) ^ 2) * (1 - a) := by positivity
  have k1 := mul_le_mul_of_nonneg_left ea P0
  have k2 := mul_le_mul_of_nonneg_left eb Q0
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (4 * a ^ 3 * (1 - a) + 4 * a * (1 - a) ^ 3) * a * (1 + q * (3 * q / 16 - (3 * q / 16) ^ 2 / 2)) - 80 / 243 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (a ^ 4 + 6 * a ^ 2 * (1 - a) ^ 2) * (1 - a) * (1 - q * (3 * q / 8 + 11 / 10 * (3 * q / 8) ^ 2)) - 40 / 243 := ⟨_, rfl⟩
  have eX : X = cX q := by rw [hX, ha]; rfl
  have eY : Y = cY q := by rw [hY, ha]; rfl
  have m1 := mul_le_mul_of_nonneg_right A1 (eX ▸ cX_nonneg hq hq')
  have S0 := cS_ge hq hq'
  have fin := cR_ge hq hq'
  rw [← eX, ← eY] at S0 fin
  have m2 : (1 - 1101 / 1000 * q) * ((1 + 6931 / 10000 * q) * X + Y) ≤ B * ((1 + 6931 / 10000 * q) * X + Y) :=
    mul_le_mul_of_nonneg_right B1 ((mul_nonneg (by norm_num) (sq_nonneg q)).trans S0)
  have e1 : (4 * a ^ 3 * (1 - a) + 4 * a * (1 - a) ^ 3) * a * (A * (1 + q * (3 * q / 16 - (3 * q / 16) ^ 2 / 2))) = A * X + A * (80 / 243) := by rw [hX]; ring
  have e2 : (a ^ 4 + 6 * a ^ 2 * (1 - a) ^ 2) * (1 - a) * (B * (1 - q * (3 * q / 8 + 11 / 10 * (3 * q / 8) ^ 2))) = B * Y + B * (40 / 243) := by rw [hY]; ring
  rw [e1] at k1
  rw [e2] at k2
  rw [← hA, ← hB]
  linarith

end PowersFive
