import Powers.Steps

/-! # Elementary inequalities: powers of `n`, binomial coefficients, Bernoulli -/

namespace Powers.Stab

open Finset

/-- `n ^ (k - 1 + p) = n ^ (k - 1) n ^ p` -/
theorem pow_split_one {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (p : ℝ) :
    (n : ℝ) ^ ((k : ℝ) - 1 + p) = (n : ℝ) ^ (k - 1) * (n : ℝ) ^ p := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_add hn0, ← Real.rpow_natCast, Nat.cast_sub hk, Nat.cast_one]

theorem pow_split_two {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (p : ℝ) :
    (n : ℝ) ^ ((k : ℝ) - 2 + p) = (n : ℝ) ^ (k - 2) * (n : ℝ) ^ p := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_add hn0, ← Real.rpow_natCast, Nat.cast_sub hk, Nat.cast_ofNat]

theorem pow_one_sub {n : ℕ} (hn : 1 ≤ n) (p : ℝ) : (n : ℝ) ^ (1 - p) * (n : ℝ) ^ p = n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.rpow_add hn0]; simp

/-- `n ^ (k - 1 + p) = n n ^ (k - 2 + p)` -/
theorem pow_step {k n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    (n : ℝ) ^ ((k : ℝ) - 1 + p) = n * (n : ℝ) ^ ((k : ℝ) - 2 + p) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
  rw [← Real.rpow_add hn0]; congr 1; ring

/-- A binomial coefficient of a number of order `n` has the right order. -/
theorem choose_lower (r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ c' : ℝ, 0 < c' ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℕ,
    c * n ≤ m → c' * (n : ℝ) ^ r ≤ m.choose r := by
  refine ⟨(c / 2) ^ r / r.factorial, by positivity, ⌈2 * r / c⌉₊, fun n hn m hm => ?_⟩
  have hn' : 2 * r / c ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rw [div_le_iff₀ hc] at hn'
  have hrm : r ≤ m := by
    have : (r : ℝ) ≤ m := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
    exact_mod_cast this
  have h1 : c / 2 * n ≤ ((m + 1 - r : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; nlinarith
  have h2 : ((m + 1 - r : ℕ) : ℝ) ^ r ≤ r.factorial * m.choose r := by
    have := Nat.pow_sub_le_descFactorial m r
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    exact_mod_cast this
  have h3 : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  rw [div_mul_eq_mul_div, div_le_iff₀ h3, ← mul_pow]
  calc (c / 2 * n) ^ r ≤ ((m + 1 - r : ℕ) : ℝ) ^ r := by gcongr
    _ ≤ _ := by linarith

/-- Bernoulli's inequality for naturals. -/
theorem bernoulli {p : ℝ} (hp : 1 ≤ p) {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 0 ≤ m) :
    (d : ℝ) ^ p + m * (p * (d : ℝ) ^ (p - 1)) ≤ ((d : ℝ) + m) ^ p := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h := one_add_mul_self_le_rpow_one_add (s := m / d) (by have := div_nonneg hm hd0.le; linarith) hp
  have e : (d : ℝ) + m = d * (1 + m / d) := by field_simp
  have e2 : (d : ℝ) ^ p = d * (d : ℝ) ^ (p - 1) := by
    rw [Real.rpow_sub_one hd0.ne']; field_simp
  rw [e, Real.mul_rpow hd0.le (by positivity)]
  calc (d : ℝ) ^ p + m * (p * (d : ℝ) ^ (p - 1)) = (d : ℝ) ^ p * (1 + p * (m / d)) := by
        rw [e2]; field_simp
    _ ≤ _ := by gcongr

theorem rpow_mono {u v p : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hp : 0 ≤ p) : u ^ p ≤ v ^ p := Real.rpow_le_rpow hu huv hp

/-- `x * x ^ (p - 1) = x ^ p` -/
theorem mul_rpow_sub_one {x p : ℝ} (hx : 0 ≤ x) (hp : 1 ≤ p) : x * x ^ (p - 1) = x ^ p := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [Real.zero_rpow (by linarith : p ≠ 0)]; simp
  · rw [Real.rpow_sub_one hx.ne']; field_simp

end Powers.Stab
