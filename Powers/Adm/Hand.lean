import Powers.Adm.Basic

/-!
# Part (i) of Theorem 3.3: all `k ≥ 4` and `p ≥ 3 (k - 1)`, with the margin `min (0.02, 0.08 / (k - 1))`

`m = k - 1`, `a₀ = exp (- 1 / (2 m))`, `ξ = exp (- 1.1 / (m - 1))`.
-/

namespace Powers.AdmPart

open Finset Real

variable {k : ℕ}

/-! ## Numbers -/

theorem exp_neg_ge {x : ℝ} {n d : ℕ} (hd : 0 < d) (hx : 0 ≤ x) (h : x ^ d * 2.7182818286 ^ n ≤ 1) : x ≤ exp (-((n : ℝ) / d)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine le_of_pow_le_pow_left₀ hd.ne' (exp_pos _).le ?_
  rw [← exp_nat_mul]
  have e : (d : ℝ) * -((n : ℝ) / d) = -((n : ℝ) * 1) := by field_simp
  rw [e, exp_neg, exp_nat_mul, ← one_div, le_div_iff₀ (by positivity)]
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le n) (by positivity)) h

theorem exp_neg_le {x : ℝ} {n d : ℕ} (hd : 0 < d) (hx : 0 ≤ x) (h : 1 ≤ x ^ d * 2.7182818283 ^ n) : exp (-((n : ℝ) / d)) ≤ x := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine le_of_pow_le_pow_left₀ hd.ne' hx ?_
  rw [← exp_nat_mul]
  have e : (d : ℝ) * -((n : ℝ) / d) = -((n : ℝ) * 1) := by field_simp
  rw [e, exp_neg, exp_nat_mul, ← one_div, div_le_iff₀ (by positivity)]
  exact le_trans h (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le n) (by positivity))

theorem num_half_lo : (0.6065 : ℝ) ≤ exp (-(1 / 2)) := by
  have := exp_neg_ge (x := 0.6065) (n := 1) (d := 2) (by norm_num) (by norm_num) (by norm_num)
  simpa using this

theorem num_half_hi : exp (-(1 / 2)) ≤ (0.60654 : ℝ) := by
  have := exp_neg_le (x := 0.60654) (n := 1) (d := 2) (by norm_num) (by norm_num) (by norm_num)
  simpa using this

theorem num_055 : (0.576 : ℝ) ≤ exp (-0.55) := by
  have := exp_neg_ge (x := 0.576) (n := 11) (d := 20) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this ⊢; exact this

theorem num_11 : (0.3328 : ℝ) ≤ exp (-1.1) := by
  have := exp_neg_ge (x := 0.3328) (n := 11) (d := 10) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this ⊢; exact this

theorem num_03 : exp (-0.3) ≤ (0.741 : ℝ) := by
  have := exp_neg_le (x := 0.741) (n := 3) (d := 10) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this ⊢; exact this

theorem num_1 : (0.3678 : ℝ) ≤ exp (-1) := by
  have := exp_neg_ge (x := 0.3678) (n := 1) (d := 1) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this ⊢; exact this

/-- `exp (-z) ≤ 1 - z + z² / 2` -/
theorem exp_neg_le_quad {z : ℝ} (hz : 0 ≤ z) : exp (-z) ≤ 1 - z + z ^ 2 / 2 := by
  have h := quadratic_le_exp_of_nonneg hz
  have hq : 0 < 1 + z + z ^ 2 / 2 := by positivity
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos z)]
  have h0 : 0 ≤ 1 - z + z ^ 2 / 2 := by nlinarith [sq_nonneg (z - 1)]
  nlinarith [mul_le_mul_of_nonneg_left h h0, sq_nonneg (z ^ 2)]

/-- The polynomial `(1 - y) y³` on `[0, exp (-1/2)]`. -/
theorem poly_le {y y₀ : ℝ} (hy : 0 ≤ y) (h : y ≤ y₀) (h0 : y₀ ≤ 3 / 4) : (1 - y) * y ^ 3 ≤ (1 - y₀) * y₀ ^ 3 := by
  have e : (1 - y₀) * y₀ ^ 3 - (1 - y) * y ^ 3 = (y₀ - y) * (y₀ ^ 2 + y₀ * y + y ^ 2 - (y₀ + y) * (y₀ ^ 2 + y ^ 2)) := by ring
  have h1 : 0 ≤ y₀ ^ 2 + y₀ * y + y ^ 2 - (y₀ + y) * (y₀ ^ 2 + y ^ 2) := by
    have h2 : y₀ + y ≤ 2 * y₀ := by linarith
    nlinarith [mul_nonneg hy (hy.trans h), mul_nonneg (mul_nonneg hy (hy.trans h)) (sub_nonneg.2 h0), sq_nonneg (y₀ - y),
      mul_nonneg (sub_nonneg.2 h0) (sq_nonneg y₀), mul_nonneg (sub_nonneg.2 h0) (sq_nonneg y), mul_nonneg (sub_nonneg.2 h) (sq_nonneg y₀),
      mul_nonneg (sub_nonneg.2 h) (sq_nonneg y)]
  nlinarith [mul_nonneg (sub_nonneg.2 h) h1]

/-! ## The case `a ≤ a₀`: condition (A) -/

theorem hand_A (hk : 4 ≤ k) {m p a : ℝ} (hm : m = (k : ℝ) - 1) (hp : 3 * m ≤ p) (ha : 0 < a) (ha0 : a ≤ exp (-(1 / (2 * m)))) :
    U k p a ≤ (1 - 2 / 100) * lam k p := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hm3 : 3 ≤ m := by linarith
  have hmn : ((k - 1 : ℕ) : ℝ) = m := by rw [Nat.cast_sub (by omega)]; push_cast; exact hm.symm
  have hp0 : 0 < p := by linarith
  set t := (p - 3 * m) / (2 * m) with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ept : p = 3 * m + 2 * m * t := by rw [ht]; field_simp; ring
  set c := exp (-t) with hc
  have hc0 : 0 < c := exp_pos _
  have hcle : c * (1 + t) ≤ 1 := by
    have h1 := add_one_le_exp t
    rw [hc, exp_neg, inv_mul_le_iff₀ (exp_pos t)]; linarith
  -- small bases
  have hsmall : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → x ^ p ≤ c / 512 := by
    intro x hx hx2
    have h1 : x ^ p ≤ (1 / 2 : ℝ) ^ p := rpow_le_rpow hx hx2 hp0.le
    have h2 : (1 / 2 : ℝ) ^ p = (1 / 2 : ℝ) ^ (3 * m) * (1 / 2 : ℝ) ^ (2 * m * t) := by
      rw [← rpow_add (by norm_num), ← ept]
    have h3 : (1 / 2 : ℝ) ^ (3 * m) ≤ 1 / 512 := by
      calc (1 / 2 : ℝ) ^ (3 * m) ≤ (1 / 2 : ℝ) ^ ((9 : ℕ) : ℝ) :=
            rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by push_cast; linarith)
        _ = 1 / 512 := by rw [rpow_natCast]; norm_num
    have h4 : (1 / 2 : ℝ) ^ (2 * m * t) ≤ c := by
      have h5 : (1 / 2 : ℝ) ≤ exp (-(1 / 2)) := le_trans (by norm_num) num_half_lo
      calc (1 / 2 : ℝ) ^ (2 * m * t) ≤ (exp (-(1 / 2))) ^ (2 * m * t) := rpow_le_rpow (by norm_num) h5 (by positivity)
        _ = exp (-(m * t)) := by rw [← exp_mul]; congr 1; ring
        _ ≤ c := exp_le_exp.2 (by nlinarith)
    calc x ^ p ≤ (1 / 2 : ℝ) ^ (3 * m) * (1 / 2 : ℝ) ^ (2 * m * t) := h1.trans h2.le
      _ ≤ 1 / 512 * c := mul_le_mul h3 h4 (by positivity) (by norm_num)
      _ = c / 512 := by ring
  have hU : ((k - 1).factorial : ℝ) * U k p a ≤ c * 0.0898 := by
    rcases le_or_gt a (1 / 2) with h | h
    · rw [U_low h]
      linarith [hsmall a ha.le h]
    · have ha1 : a < 1 := lt_of_le_of_lt ha0 (exp_lt_one_iff.2 (by rw [neg_lt_zero]; positivity))
      rw [U_high h.le]
      set y := a ^ (k - 1) with hy
      have hy0 : 0 ≤ y := by positivity
      have hy1 : y ≤ 1 := pow_le_one₀ ha.le ha1.le
      have hyy : y ≤ exp (-(1 / 2)) := by
        calc y ≤ exp (-(1 / (2 * m))) ^ (k - 1) := pow_le_pow_left₀ ha.le ha0 _
          _ = exp (-(1 / 2)) := by rw [← exp_nat_mul, hmn]; congr 1; field_simp
      have hap : a ^ p ≤ y ^ 3 * c := by
        have e1 : a ^ p = y ^ 3 * a ^ (2 * m * t) := by
          conv_lhs => rw [ept]
          rw [rpow_add ha, hy, ← pow_mul, ← rpow_natCast a ((k - 1) * 3), Nat.cast_mul, hmn]
          congr 2; push_cast; ring
        have e2 : a ^ (2 * m * t) ≤ c := by
          calc a ^ (2 * m * t) ≤ (exp (-(1 / (2 * m)))) ^ (2 * m * t) := rpow_le_rpow ha.le ha0 (by positivity)
            _ = c := by rw [← exp_mul, hc]; congr 1; field_simp
        rw [e1]; exact mul_le_mul_of_nonneg_left e2 (by positivity)
      have hb := hsmall (1 - a) (by linarith) (by linarith)
      have hb0 : 0 ≤ (1 - a) ^ p := rpow_nonneg (by linarith) p
      have h1 : y * (1 - a) ^ p ≤ c / 512 := le_trans (mul_le_of_le_one_left hb0 hy1) hb
      have h2 : (1 - y) * a ^ p ≤ (1 - y) * y ^ 3 * c := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hap (by linarith)
      have h3 : (1 - y) * y ^ 3 ≤ 0.08782 := by
        refine (poly_le hy0 (hyy.trans num_half_hi) (by norm_num)).trans (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_right h3 hc0.le]
  have hl := lam_ge (k := k) (by omega) (by linarith : 1 ≤ p)
  rw [show (k : ℝ) - 1 = m from hm.symm, show p + k - 1 = p + m by rw [hm]; ring] at hl
  have hl2 : 1 / (exp 1 * (4 + 2 * t)) ≤ ((k - 1).factorial : ℝ) * lam k p := by
    refine le_trans (le_of_eq ?_) hl
    rw [ept]; field_simp; ring
  have hmain : c * 0.0898 ≤ (1 - 2 / 100) * (1 / (exp 1 * (4 + 2 * t))) := by
    have he := exp_one_lt_d9
    have he0 := exp_pos 1
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    have h1 : c * (4 + 2 * t) ≤ 4 := by nlinarith
    calc c * 0.0898 * (exp 1 * (4 + 2 * t)) = 0.0898 * exp 1 * (c * (4 + 2 * t)) := by ring
      _ ≤ 0.0898 * exp 1 * 4 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 - 2 / 100 := by nlinarith
  have hf := fact_pos k
  rw [← mul_le_mul_iff_right₀ hf]
  linarith

/-! ## The case `a ≥ a₀`: condition (B) -/

theorem exp_neg_inv_le {m : ℝ} (hm : 3 ≤ m) : exp (-(1 / (m - 1))) ≤ 1 - 1 / m := by
  have hm1 : 0 < m - 1 := by linarith
  have h3 := add_one_le_exp (1 / (m - 1))
  have h4 : (1 - 1 / m) * (1 / (m - 1) + 1) = 1 := by field_simp; ring
  have h5 : 0 ≤ 1 - 1 / m := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
  exact h4.symm.le.trans (mul_le_mul_of_nonneg_left h3 h5)

/-- `θ₃` is small, for all `k`. -/
theorem hand_t3 (hk : 4 ≤ k) {a₀ : ℝ} (h56 : 5 / 6 ≤ a₀) (ha₀1 : a₀ ≤ 1) : 50 / 49 * (k * (1 - a₀) ^ (k - 1)) ≤ a₀ ^ (k - 1) := by
  have h2 : (1 - a₀) ^ (k - 1) ≤ (a₀ / 5) ^ (k - 1) := pow_le_pow_left₀ (by linarith) (by linarith) _
  have h3 : 2 * (k : ℝ) ≤ 5 ^ (k - 1) := by
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have : 2 * (n + 1) ≤ 5 ^ n := by
      clear * - hk
      have : 3 ≤ n := by omega
      induction n, this using Nat.le_induction with
      | base => norm_num
      | succ n _ ih => have := ih (by omega); rw [pow_succ]; omega
    simp only [Nat.add_sub_cancel]
    exact_mod_cast this
  rw [div_pow] at h2
  have h5 : (1 - a₀) ^ (k - 1) * 5 ^ (k - 1) ≤ a₀ ^ (k - 1) := (le_div_iff₀ (by positivity)).1 h2
  have h6 : 0 ≤ (1 - a₀) ^ (k - 1) := pow_nonneg (by linarith) _
  nlinarith [mul_le_mul_of_nonneg_left h3 h6]

/-- The inequality for `(ξ + 1 - a₀) / a₀`. -/
theorem xi_ineq {m y : ℝ} (hm3 : 3 ≤ m) (hy : y = 1 / m) :
    (exp (-(1.1 / (m - 1))) + (1 - exp (-(y / 2)))) / exp (-(y / 2)) ≤ 1 - y / 10 := by
  have hm1 : 0 < m - 1 := by linarith
  have hy0 : 0 < y := by rw [hy]; positivity
  have hy3 : y ≤ 1 / 3 := by rw [hy]; exact one_div_le_one_div_of_le (by norm_num) hm3
  have hym : y * m = 1 := by rw [hy]; field_simp
  have e : (exp (-(1.1 / (m - 1))) + (1 - exp (-(y / 2)))) / exp (-(y / 2)) = exp (y / 2) + exp (y / 2) * exp (-(1.1 / (m - 1))) - 1 := by
    rw [exp_neg (y / 2)]; field_simp; ring
  have h1 : exp (y / 2) ≤ 1 + y / 2 + y ^ 2 / 4 := by
    have := abs_exp_sub_one_sub_id_le (x := y / 2) (by rw [abs_of_nonneg (by linarith)]; linarith)
    have := (abs_le.1 this).2
    linarith [show (y / 2) ^ 2 = y ^ 2 / 4 by ring]
  have h2 : exp (y / 2) * exp (-(1.1 / (m - 1))) ≤ exp (-(0.6 * y + 1.1 * y ^ 2)) := by
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    have h3 : 1.1 * y + 1.1 * y ^ 2 ≤ 1.1 / (m - 1) := by
      rw [le_div_iff₀ hm1]
      have : (1.1 * y + 1.1 * y ^ 2) * (m - 1) = 1.1 * (y * m) + 1.1 * y * (y * m) - 1.1 * y - 1.1 * y ^ 2 := by ring
      rw [this, hym]; nlinarith [sq_nonneg y]
    linarith
  have h4 := exp_neg_le_quad (z := 0.6 * y + 1.1 * y ^ 2) (by positivity)
  rw [e]
  have h5 : 0 ≤ y ^ 2 * (0.67 - 0.66 * y - 0.605 * y ^ 2) := by
    refine mul_nonneg (sq_nonneg y) ?_
    nlinarith
  have h6 : (0.6 * y + 1.1 * y ^ 2) ^ 2 / 2 = 0.18 * y ^ 2 + 0.66 * y ^ 3 + 0.605 * y ^ 4 := by ring
  have h7 : y ^ 2 * (0.67 - 0.66 * y - 0.605 * y ^ 2) = 0.67 * y ^ 2 - 0.66 * y ^ 3 - 0.605 * y ^ 4 := by ring
  linarith

theorem hand_B (hk : 4 ≤ k) {m p a : ℝ} (hm : m = (k : ℝ) - 1) (hp : 3 * m ≤ p) (ha0 : exp (-(1 / (2 * m))) ≤ a) (ha1 : a < 1) :
    CondB k p (min (2 / 100) (8 / 100 / m)) a := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hm3 : 3 ≤ m := by linarith
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m - 1 := by linarith
  have hmn : ((k - 1 : ℕ) : ℝ) = m := by rw [Nat.cast_sub (by omega)]; push_cast; exact hm.symm
  have hmn2 : ((k - 2 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub (by omega), hm]; push_cast; ring
  set y := 1 / m with hy
  have hy0 : 0 < y := by positivity
  have hy3 : y ≤ 1 / 3 := by rw [hy]; exact one_div_le_one_div_of_le (by norm_num) hm3
  have hym : y * m = 1 := by rw [hy]; field_simp
  have ey : 1 / (2 * m) = y / 2 := by rw [hy]; field_simp
  rw [ey] at ha0
  set a₀ := exp (-(y / 2)) with ha₀
  have hβ : 1 - y / 2 ≤ a₀ := by have := add_one_le_exp (-(y / 2)); rw [ha₀]; linarith
  have h56 : 5 / 6 ≤ a₀ := by linarith
  have ha₀p : 0 < a₀ := exp_pos _
  have hainv : 1 / a₀ = exp (y / 2) := by rw [ha₀, exp_neg, one_div, inv_inv]
  set ξ := exp (-(1.1 / (m - 1))) with hξ
  have hξ0 : 0 < ξ := exp_pos _
  have hξ1 : 0.576 ≤ ξ := by
    refine num_055.trans (exp_le_exp.2 (neg_le_neg ?_))
    rw [div_le_iff₀ hm1]; linarith
  have key : (ξ + (1 - a₀)) / a₀ ≤ 1 - y / 10 := xi_ineq hm3 hy
  have hξa : ξ + (1 - a₀) ≤ (1 - y / 10) * a₀ := (div_le_iff₀ ha₀p).1 key
  have hgap : ξ ≤ 2 * a₀ - 1 - 0.08 * y := by linarith [mul_nonneg hy0.le (sub_nonneg.2 h56)]
  have hη1 : min (2 / 100 : ℝ) (8 / 100 / m) ≤ 0.08 * y := (min_le_right _ _).trans (le_of_eq (by rw [hy]; field_simp; norm_num))
  have hη2 : min (2 / 100 : ℝ) (8 / 100 / m) ≤ 2 / 100 := min_le_left _ _
  have hP : 0 < 3 * m := by linarith
  -- the two powers
  have hγ : ((1 - ξ) / a₀) ^ (3 * m) ≤ 0.003 := by
    have h1 : (1 - ξ) / a₀ ≤ 0.51 := by rw [div_le_iff₀ ha₀p]; linarith
    refine rpow_le_of (P := ((9 : ℕ) : ℝ)) (div_nonneg ?_ ha₀p.le) h1 (by norm_num) (by norm_num) (by push_cast; linarith) ?_
    · linarith
    · rw [rpow_natCast]; norm_num
  have hδ : ((ξ + (1 - a₀)) / a₀) ^ (3 * m) ≤ 0.741 := by
    have h1 : (ξ + (1 - a₀)) / a₀ ≤ exp (-(y / 10)) := key.trans (by have := add_one_le_exp (-(y / 10)); linarith)
    calc ((ξ + (1 - a₀)) / a₀) ^ (3 * m) ≤ (exp (-(y / 10))) ^ (3 * m) :=
          rpow_le_rpow (div_nonneg (by linarith) ha₀p.le) h1 hP.le
      _ = exp (-0.3) := by rw [← exp_mul]; congr 1; linear_combination (-(3 / 10) : ℝ) * hym
      _ ≤ _ := num_03
  have ha₀1 : a₀ ≤ 1 := exp_le_one_iff.2 (by linarith)
  have hξp : ξ ^ (k - 2) = exp (-1.1) := by rw [hξ, ← exp_nat_mul, hmn2]; congr 1; field_simp
  have hapow : exp (-1) ≤ (2 * a₀ - 1) ^ (k - 2) := by
    calc exp (-1) = exp (-(1 / (m - 1))) ^ (k - 2) := by rw [← exp_nat_mul, hmn2]; congr 1; field_simp
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le (le_trans (exp_neg_inv_le hm3) (by rw [← hy]; linarith)) _
  have hth : 50 / 49 * θ k p a ξ ≤ 1 := by
    refine theta_le (by omega) (P := 3 * m) ha0 ha1 (by linarith) (by linarith) hP hp hγ hδ (by norm_num) ?_ ?_ fun _ => hand_t3 hk h56 ha₀1
    · rw [hξp]
      have := num_1
      have := num_11
      linarith
    · rw [show (k : ℝ) - 2 = m - 1 by rw [hm]; ring]
      have h1 : (m - 1) * (1 - a₀) ≤ (m - 1) * (y / 2) := mul_le_mul_of_nonneg_left (by linarith) hm1.le
      have h2 : (m - 1) * y = 1 - y := by linear_combination hym
      linarith
  exact ⟨by linarith, ξ, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end Powers.AdmPart

namespace Powers

/-- Part (i) of Theorem 3.3. -/
theorem admHand : AdmHand := by
  intro k p hk hp a ha ha1
  rcases le_total a (Real.exp (-(1 / (2 * ((k : ℝ) - 1))))) with h | h
  · left
    have h1 := AdmPart.hand_A hk rfl hp ha h
    have h2 := (lam_pos (k := k) (by omega) (by have : (4 : ℝ) ≤ k := by exact_mod_cast hk
                                                linarith : 1 ≤ p)).le
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ h2)
    linarith [min_le_left (2 / 100 : ℝ) (8 / 100 / ((k : ℝ) - 1))]
  · exact Or.inr (Or.inl (AdmPart.hand_B hk rfl hp h ha1))

end Powers
