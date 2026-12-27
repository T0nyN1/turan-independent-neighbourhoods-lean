import Turan5.Large.Mean

/-!
# Section 3.12: inequalities between real numbers

`s = σ`, `j = J / a ^ 4`; `δ = 1 + s ^ 2 - j / (4 s)`.
-/

namespace Turan5.Large

open Finset

/-- A product of affine functions `c i + m i * y`, positive at both ends of `[p, q]`, is on the interval at
least the smaller one of its values at the ends. -/
theorem affine_ge {n : ℕ} (c m : Fin n → ℝ) {p q y k : ℝ} (hpq : p < q) (h1 : p ≤ y) (h2 : y ≤ q)
    (hp : ∀ i, 0 < c i + m i * p) (hq : ∀ i, 0 < c i + m i * q) (hk : 0 < k)
    (hkp : k ≤ ∏ i, (c i + m i * p)) (hkq : k ≤ ∏ i, (c i + m i * q)) : k ≤ ∏ i, (c i + m i * y) := by
  have hd : 0 < q - p := by linarith
  have := prod_affine_ge univ (fun i => c i + m i * p) (fun i => c i + m i * q) (fun i _ => hp i)
    (fun i _ => hq i) (t := (y - p) / (q - p)) (div_nonneg (by linarith) hd.le)
    ((div_le_one hd).2 (by linarith)) hk hkp hkq
  refine this.trans_eq (prod_congr rfl fun i _ => ?_)
  field_simp
  ring

/-- "`R` excludes the interval `[p, q]`", for `R y = c - m y`. -/
theorem exclude {s X Y : ℝ} (c m p q : ℝ) (hs : s ≤ 527 / 1000)
    (hD : X ^ 3 * Y * (X - s * (1 - Y)) ≤ 9 / 1000) (hX : c - m * Y ≤ X) (hpY : p ≤ Y) (hYq : Y ≤ q)
    (hpq : p < q) (hp0 : 0 < p) (hq1 : q ≤ 1) (h1 : 0 < c - m * p) (h2 : 0 < c - m * q)
    (h3 : 0 < c - m * p - 527 / 1000 * (1 - p)) (h4 : 0 < c - m * q - 527 / 1000 * (1 - q))
    (h5 : 9 / 1000 < p * (c - m * p) ^ 3 * (c - m * p - 527 / 1000 * (1 - p)))
    (h6 : 9 / 1000 < q * (c - m * q) ^ 3 * (c - m * q - 527 / 1000 * (1 - q))) : False := by
  set k := min (p * (c - m * p) ^ 3 * (c - m * p - 527 / 1000 * (1 - p)))
    (q * (c - m * q) ^ 3 * (c - m * q - 527 / 1000 * (1 - q))) with hk
  have hk0 : 9 / 1000 < k := lt_min h5 h6
  have hq0 : 0 < q := hp0.trans hpq
  have key := affine_ge (n := 5) ![0, c, c, c, c - 527 / 1000] ![1, -m, -m, -m, 527 / 1000 - m]
    (k := k) hpq hpY hYq
    (by
      intro i; fin_cases i
      · simpa using hp0
      · simpa using by linarith
      · simpa using by linarith
      · simpa using by linarith
      · simp; linarith)
    (by
      intro i; fin_cases i
      · simpa using hq0
      · simpa using by linarith
      · simpa using by linarith
      · simpa using by linarith
      · simp; linarith)
    (by linarith)
    (by
      refine (min_le_left _ _).trans_eq ?_
      simp [Fin.prod_univ_succ]; ring)
    (by
      refine (min_le_right _ _).trans_eq ?_
      simp [Fin.prod_univ_succ]; ring)
  have key' : k ≤ Y * (c - m * Y) ^ 3 * (c - m * Y - 527 / 1000 * (1 - Y)) := by
    refine key.trans_eq ?_
    simp [Fin.prod_univ_succ]; ring
  have hY0 : 0 < Y := by linarith
  have hR : 0 < c - m * Y := by
    rcases le_total 0 m with h | h
    · nlinarith
    · nlinarith
  have hR2 : c - m * Y - 527 / 1000 * (1 - Y) ≤ X - s * (1 - Y) := by nlinarith
  have hR3 : 0 < c - m * Y - 527 / 1000 * (1 - Y) := by
    by_contra h
    have := mul_nonneg (mul_nonneg hY0.le (pow_nonneg hR.le 3)) (neg_nonneg.2 (not_lt.1 h))
    nlinarith
  have : Y * (c - m * Y) ^ 3 * (c - m * Y - 527 / 1000 * (1 - Y)) ≤ X ^ 3 * Y * (X - s * (1 - Y)) := by
    rw [mul_comm (X ^ 3)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hX 3) hY0.le) hR2 hR3.le
      (mul_nonneg hY0.le (pow_nonneg (hR.le.trans hX) 3))
  linarith

/-! ### Bounds for the parameters, (3.31) and (3.35)

`h` is a small error; for `h = 0` these are the inequalities of the paper. As the paper has equality at `σ = 1/2` in some
places, the constants are a little weaker. -/

/-- (3.31): `σ ≥ 1/2` up to an error (equivalently `a ≤ 2/3`). -/
theorem half_le {s j h : ℝ} (h0 : 0 < s) (hj : 40 / 81 * (1 + s) ^ 4 - h ≤ j)
    (hh0 : 0 ≤ h) (hh : h ≤ 1 / 10 ^ 10) (H : (3 - 2 * s) * j ≤ 10 * s + 5 * h) : 4999 / 10000 ≤ s := by
  by_contra hlt
  push Not at hlt
  have h2 : (3 - 2 * s) * (40 / 81 * (1 + s) ^ 4 - h) ≤ (3 - 2 * s) * j :=
    mul_le_mul_of_nonneg_left hj (by linarith)
  have h3 : 40 / 81 * ((1 / 2 - s) * (6 - 17 / 2 * s + 3 * s ^ 2 + 6 * s ^ 3 + 2 * s ^ 4)) ≤ 8 * h := by
    have h4 : 0 ≤ s * h := by positivity
    linear_combination h2 + H + 2 * h4
  have h5 : 1 / 10000 * (3 / 2) ≤ (1 / 2 - s) * (6 - 17 / 2 * s + 3 * s ^ 2 + 6 * s ^ 3 + 2 * s ^ 4) := by
    refine mul_le_mul (by linarith) ?_ (by norm_num) (by linarith)
    have : 0 ≤ 3 * s ^ 2 + 6 * s ^ 3 + 2 * s ^ 4 := by positivity
    linarith
  norm_num at hh
  linarith

/-- (3.31): `D + (E₄ + 2 E₅) / (10 a⁴ b) ≤ 0.009`. -/
theorem D_le {s j h : ℝ} (h0 : 4999 / 10000 ≤ s) (h1 : s ≤ 527 / 1000) (hj : 40 / 81 * (1 + s) ^ 4 - h ≤ j)
    (hh0 : 0 ≤ h) (hh : h ≤ 1 / 10 ^ 10) : 991 / 1000 * (10 * s) + 5 * h ≤ (3 - 2 * s) * j := by
  have h2 : (3 - 2 * s) * (40 / 81 * (1 + s) ^ 4 - h) ≤ (3 - 2 * s) * j :=
    mul_le_mul_of_nonneg_left hj (by linarith)
  refine le_trans ?_ h2
  have h3 : 0 ≤ s * h := by positivity
  suffices 991 / 1000 * (10 * s) + 1 / 1000 ≤ (3 - 2 * s) * (40 / 81 * (1 + s) ^ 4) by
    norm_num at hh
    linear_combination this + 8 * hh + 2 * h3
  obtain ⟨u, rfl⟩ : ∃ u, s = 527 / 1000 - u := ⟨527 / 1000 - s, by ring⟩
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u ≤ 28 / 1000 := by linarith
  nlinarith [mul_nonneg hu0 hu0, mul_nonneg hu0 (sub_nonneg.2 hu1), mul_nonneg (mul_nonneg hu0 hu0) hu0,
    mul_nonneg (mul_nonneg hu0 hu0) (sub_nonneg.2 hu1), pow_nonneg hu0 4, pow_nonneg hu0 5]

/-- (3.35): `δ ≤ 0.0042`, multiplied by `4 s`. -/
theorem delta_le {s j h : ℝ} (h0 : 4999 / 10000 ≤ s) (h1 : s ≤ 527 / 1000)
    (hj : 40 / 81 * (1 + s) ^ 4 - h ≤ j) (hh : h ≤ 1 / 10 ^ 10) :
    4 * s * (1 + s ^ 2) - j + h ≤ 4 * s * (42 / 10000) := by
  suffices 4 * s * (1 + s ^ 2) - 40 / 81 * (1 + s) ^ 4 + 1 / 10000 ≤ 4 * s * (42 / 10000) by
    norm_num at hh
    linarith
  obtain ⟨u, rfl⟩ : ∃ u, s = 527 / 1000 - u := ⟨527 / 1000 - s, by ring⟩
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u ≤ 28 / 1000 := by linarith
  nlinarith [mul_nonneg hu0 hu0, mul_nonneg hu0 (sub_nonneg.2 hu1), mul_nonneg (mul_nonneg hu0 hu0) hu0,
    mul_nonneg (mul_nonneg hu0 hu0) (sub_nonneg.2 hu1), pow_nonneg hu0 4]

/-- (3.35): `P₀ + P₂ ≤ L₁` up to an error. -/
theorem P02_le {s j h : ℝ} (h0 : 4999 / 10000 ≤ s) (h1 : s ≤ 527 / 1000)
    (hj : 40 / 81 * (1 + s) ^ 4 - h ≤ j) (hh : h ≤ 1 / 10 ^ 10) : 1 + 6 * s ^ 2 + h ≤ j + 1 / 5000 := by
  suffices 1 + 6 * s ^ 2 ≤ 40 / 81 * (1 + s) ^ 4 + 1 / 10000 by
    norm_num at hh
    linarith
  obtain ⟨u, rfl⟩ : ∃ u, s = 4999 / 10000 + u := ⟨s - 4999 / 10000, by ring⟩
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u ≤ 28 / 1000 := by linarith
  nlinarith [mul_nonneg hu0 hu0, mul_nonneg hu0 (sub_nonneg.2 hu1), mul_nonneg (mul_nonneg hu0 hu0) hu0,
    pow_nonneg hu0 4]

/-- `F₁(a) ≤ 40/81`, with the quadratic term at the maximum `σ = 1/2`. -/
theorem F1_le {s j h : ℝ} (h0 : 0 < s) (h1 : s ≤ 527 / 1000) (hj : 40 / 81 * (1 + s) ^ 4 - h ≤ j) :
    5 * s + 10 * s ^ 3 + 4 / 5 * (s - 1 / 2) ^ 2 ≤ (1 + s) * (j + h) := by
  have h2 : (1 + s) * (40 / 81 * (1 + s) ^ 4) ≤ (1 + s) * (j + h) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  refine le_trans ?_ h2
  have h3 : (s - 1 / 2) ^ 2 * (81 / 50) ≤ (s - 1 / 2) ^ 2 * (4 - 9 / 2 * s + 6 * s ^ 2 + s ^ 3) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have : 0 ≤ 6 * s ^ 2 + s ^ 3 := by positivity
    linarith
  linear_combination 40 / 81 * h3

/-- (3.35): bounds for `w₂ = 3 s / 2`, `w₃ = s²`, `w₄ = s³ / 4`. -/
theorem w_bounds {s : ℝ} (h0 : 4999 / 10000 ≤ s) (h1 : s ≤ 527 / 1000) :
    2499 / 10000 ≤ s ^ 2 ∧ s ^ 2 ≤ 278 / 1000 ∧ 0 ≤ s ^ 3 / 4 ∧ s ^ 3 / 4 ≤ 37 / 1000 ∧
      213 / 1000 ≤ s ^ 2 - s ^ 3 / 4 ∧ 1 + s ^ 2 - 3 / 2 * s ≤ 5001 / 10000 ∧
      449 / 1000 ≤ 1 + s ^ 2 - 3 / 2 * s - s ^ 3 / 4 := by
  have h2 : (0 : ℝ) ≤ (s - 4999 / 10000) * (527 / 1000 - s) := mul_nonneg (by linarith) (by linarith)
  have h3 : (0 : ℝ) ≤ (s - 4999 / 10000) * (527 / 1000 - s) * s := mul_nonneg h2 (by linarith)
  refine ⟨by nlinarith, by nlinarith, by positivity, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

end Turan5.Large
