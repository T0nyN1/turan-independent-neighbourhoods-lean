import Powers.Base
import Powers.Threshold.Poly

/-!
# Upper bounds for `(k - 1)! λ_{k,p}`
-/

namespace Powers

open Finset

variable {k : ℕ}

/-- It is enough to look at `a ≥ 1/2`, without the correction for odd `k`. -/
theorem lam_le_half_range (hk : 3 ≤ k) {p c : ℝ} (hp : 1 ≤ p)
    (hc : ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 1 → a ^ p * (1 - (2 * a - 1) ^ (k - 1)) + (1 - a) ^ p * (1 + (2 * a - 1) ^ (k - 1)) ≤ 2 * c) :
    ((k - 1).factorial : ℝ) * lam k p ≤ c := by
  have hf : (0 : ℝ) < (k - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have h1 : lam k p ≤ c / (k - 1).factorial := by
    refine lam_le_of fun a ha => ?_
    rw [le_div_iff₀ hf, mul_comm, F_eq (by omega) (by linarith)]
    have hbp : 0 ≤ (1 - a) ^ p := Real.rpow_nonneg (by linarith [ha.2]) _
    have hap : 0 ≤ a ^ p := Real.rpow_nonneg ha.1 _
    unfold Po Pe
    have hb0 : 0 ≤ (1 - a) ^ (k - 1) := pow_nonneg (by linarith [ha.2]) _
    rcases le_total (1 / 2) a with h | h
    · have h2 := hc a h ha.2
      have h3 : 0 ≤ if Odd k then (1 - a) ^ (k - 1) else 0 := by split_ifs <;> [exact hb0; exact le_refl _]
      nlinarith [mul_nonneg h3 hbp]
    · have h2 := hc (1 - a) (by linarith) (by linarith [ha.1])
      have h4 : (1 - (1 - a) : ℝ) = a := by ring
      have h5 : (2 * (1 - a) - 1 : ℝ) = -(2 * a - 1) := by ring
      rw [h4, h5] at h2
      by_cases hodd : Odd k
      · have he : Even (k - 1) := Nat.Odd.sub_odd hodd odd_one
        rw [he.neg_pow] at h2
        rw [ite_eq_left hodd]
        have h6 : (2 * a - 1) ^ (k - 1) ≤ (1 - a) ^ (k - 1) := by
          rw [← he.neg_pow]
          exact pow_le_pow_left₀ (by linarith) (by linarith [ha.1]) _
        have h7 : 0 ≤ (2 * a - 1) ^ (k - 1) := he.pow_nonneg _
        nlinarith [mul_nonneg h7 hap, mul_nonneg (sub_nonneg.2 h6) hbp]
      · have he : Odd (k - 1) := by
          rw [Nat.not_odd_iff_even] at hodd
          exact Nat.Even.sub_odd (by omega) hodd odd_one
        rw [he.neg_pow] at h2
        rw [ite_eq_right hodd]
        linarith
  rw [le_div_iff₀ hf] at h1
  linarith

/-- The tangent of `z ^ m` at `t`. -/
theorem pow_tangent {t z : ℝ} (ht : 0 < t) (hz : 0 ≤ z) (m : ℕ) : t ^ m * (1 + m * (z / t - 1)) ≤ z ^ m := by
  have h1 := one_add_mul_le_pow (a := z / t - 1) (by have : 0 ≤ z / t := by positivity
                                                     linarith) m
  have h2 : (1 + (z / t - 1)) ^ m = z ^ m / t ^ m := by rw [← div_pow]; congr 1; ring
  rw [h2, le_div_iff₀ (by positivity)] at h1
  linarith

/-- `p = 2`, for all `k ≤ 2 m` at once. -/
theorem lam_two (hk : 3 ≤ k) {m : ℕ} (hm : k ≤ 2 * m) {t c : ℝ} (ht : 0 < t) (h0 : 1 - 2 * (t ^ m * (1 - m)) ≤ 4 * c)
    (h1 : 2 - 2 * (t ^ m * (1 + m * (1 / t - 1))) ≤ 4 * c) : ((k - 1).factorial : ℝ) * lam k 2 ≤ c := by
  refine lam_le_half_range hk (by norm_num) fun a ha1 ha2 => ?_
  rw [Real.rpow_two, Real.rpow_two]
  have hu0 : 0 ≤ 2 * a - 1 := by linarith
  have hu1 : 2 * a - 1 ≤ 1 := by linarith
  have h2 := pow_tangent ht (sq_nonneg (2 * a - 1)) m
  have h3 : ((2 * a - 1) ^ 2) ^ m ≤ (2 * a - 1) ^ k := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one hu0 hu1 hm
  have h4 : (2 * a - 1) ^ k = (2 * a - 1) ^ (k - 1) * (2 * a - 1) := by rw [← pow_succ]; congr 1; omega
  have h5 : a ^ 2 * (1 - (2 * a - 1) ^ (k - 1)) + (1 - a) ^ 2 * (1 + (2 * a - 1) ^ (k - 1)) =
      (1 + (2 * a - 1) ^ 2) / 2 - (2 * a - 1) ^ (k - 1) * (2 * a - 1) := by ring
  rw [h5, ← h4]
  set z := (2 * a - 1) ^ 2
  have hz0 : 0 ≤ z := sq_nonneg _
  have hz1 : z ≤ 1 := pow_le_one₀ hu0 hu1
  have h6 : t ^ m * (1 + m * (z / t - 1)) = (1 - z) * (t ^ m * (1 - m)) + z * (t ^ m * (1 + m * (1 / t - 1))) := by ring
  rw [h6] at h2
  nlinarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hz1), mul_le_mul_of_nonneg_left h1 hz0]

/-- `p = 3`, for all `k ≤ 2 m` at once. -/
theorem lam_three (hk : 3 ≤ k) {m : ℕ} (hm : k ≤ 2 * m) {t c : ℝ} (ht : 0 < t)
    (h0 : 1 - 3 * (t ^ m * (1 - m)) - t ^ (m + 1) * (1 - (m + 1)) ≤ 8 * c)
    (h1 : 4 - 3 * (t ^ m * (1 + m * (1 / t - 1))) - t ^ (m + 1) * (1 + (m + 1) * (1 / t - 1)) ≤ 8 * c) :
    ((k - 1).factorial : ℝ) * lam k 3 ≤ c := by
  refine lam_le_half_range hk (by norm_num) fun a ha1 ha2 => ?_
  have hr : ∀ x : ℝ, x ^ (3 : ℝ) = x ^ 3 := fun x => by exact_mod_cast Real.rpow_natCast x 3
  rw [hr, hr]
  have hu0 : 0 ≤ 2 * a - 1 := by linarith
  have hu1 : 2 * a - 1 ≤ 1 := by linarith
  have h2 := pow_tangent ht (sq_nonneg (2 * a - 1)) m
  have h2' := pow_tangent ht (sq_nonneg (2 * a - 1)) (m + 1)
  have h3 : ((2 * a - 1) ^ 2) ^ m ≤ (2 * a - 1) ^ k := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one hu0 hu1 hm
  have h3' : ((2 * a - 1) ^ 2) ^ (m + 1) ≤ (2 * a - 1) ^ (k + 2) := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one hu0 hu1 (by omega)
  have h4 : (2 * a - 1) ^ k = (2 * a - 1) ^ (k - 1) * (2 * a - 1) := by rw [← pow_succ]; congr 1; omega
  have h4' : (2 * a - 1) ^ (k + 2) = (2 * a - 1) ^ (k - 1) * (2 * a - 1) ^ 3 := by rw [← pow_add]; congr 1; omega
  have h5 : a ^ 3 * (1 - (2 * a - 1) ^ (k - 1)) + (1 - a) ^ 3 * (1 + (2 * a - 1) ^ (k - 1)) =
      (1 + 3 * (2 * a - 1) ^ 2) / 4 - (3 * ((2 * a - 1) ^ (k - 1) * (2 * a - 1)) + (2 * a - 1) ^ (k - 1) * (2 * a - 1) ^ 3) / 4 := by ring
  rw [h5, ← h4, ← h4']
  set z := (2 * a - 1) ^ 2
  have hz0 : 0 ≤ z := sq_nonneg _
  have hz1 : z ≤ 1 := pow_le_one₀ hu0 hu1
  have h6 : t ^ m * (1 + m * (z / t - 1)) = (1 - z) * (t ^ m * (1 - m)) + z * (t ^ m * (1 + m * (1 / t - 1))) := by ring
  have h6' : t ^ (m + 1) * (1 + ((m + 1 : ℕ) : ℝ) * (z / t - 1)) =
      (1 - z) * (t ^ (m + 1) * (1 - (m + 1))) + z * (t ^ (m + 1) * (1 + (m + 1) * (1 / t - 1))) := by push_cast; ring
  rw [h6] at h2
  rw [h6'] at h2'
  nlinarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hz1), mul_le_mul_of_nonneg_left h1 hz0]

theorem lam_six : ((6 - 1).factorial : ℝ) * lam 6 (8 / 5) ≤ 3652 / 10000 := by
  have h := lam_le_half_range (k := 6) (p := 8 / 5) (c := 913 / 2500) (by norm_num) (by norm_num) fun a h1 h2 => poly_six h1 h2
  norm_num at h ⊢
  linarith

theorem lam_seven : ((7 - 1).factorial : ℝ) * lam 7 (11 / 5) ≤ 3187 / 10000 := by
  have h := lam_le_half_range (k := 7) (p := 11 / 5) (c := 3187 / 10000) (by norm_num) (by norm_num) fun a h1 h2 => poly_seven h1 h2
  norm_num at h ⊢
  linarith

/-- `p = k / 6` and `k ≥ 19`. -/
theorem lam_big (hk : 19 ≤ k) : ((k - 1).factorial : ℝ) * lam k ((k : ℝ) / 6) ≤ 3802 / 10000 := by
  have hk' : (19 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (3 : ℝ) ≤ (k : ℝ) / 6 := by linarith
  have hcube : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ^ ((k : ℝ) / 6) ≤ x ^ 3 := by
    intro x hx0 hx1
    rcases hx0.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by linarith)]; norm_num
    · rw [← Real.rpow_natCast x 3]
      exact Real.rpow_le_rpow_of_exponent_ge h hx1 (by exact_mod_cast hp)
  refine lam_le_half_range (by omega) (by linarith) fun a ha1 ha2 => ?_
  have hu0 : 0 ≤ 2 * a - 1 := by linarith
  have hu1 : 2 * a - 1 ≤ 1 := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hx0 : 0 ≤ (2 * a - 1) ^ (k - 1) := pow_nonneg hu0 _
  have hx1 : (2 * a - 1) ^ (k - 1) ≤ 1 := pow_le_one₀ hu0 hu1
  have hb := hcube (1 - a) (by linarith) (by linarith)
  have hb0 : 0 ≤ (1 - a) ^ ((k : ℝ) / 6) := Real.rpow_nonneg (by linarith) _
  have hy0 : 0 ≤ a ^ ((k : ℝ) / 6) := Real.rpow_nonneg ha0 _
  have hy1 : a ^ ((k : ℝ) / 6) ≤ 1 := Real.rpow_le_one ha0 ha2 (by linarith)
  rcases le_total a (9 / 10) with h | h
  · have ha := hcube a ha0 ha2
    have h1 : a ^ ((k : ℝ) / 6) * (1 - (2 * a - 1) ^ (k - 1)) + (1 - a) ^ ((k : ℝ) / 6) * (1 + (2 * a - 1) ^ (k - 1)) ≤
        a ^ ((k : ℝ) / 6) + (1 - a) ^ ((k : ℝ) / 6) := by
      have h2 : (1 - a) ^ ((k : ℝ) / 6) ≤ a ^ ((k : ℝ) / 6) := Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      nlinarith [mul_nonneg hx0 (sub_nonneg.2 h2)]
    have h3 : a ^ 3 + (1 - a) ^ 3 = 1 - 3 * (a * (1 - a)) := by ring
    nlinarith [mul_nonneg (sub_nonneg.2 h) (show (0 : ℝ) ≤ a - 1 / 10 by linarith)]
  · have hb3 : (1 - a) ^ 3 ≤ (1 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    set y := a ^ ((k : ℝ) / 6) with hy
    have h1 : y ^ 13 ≤ (2 * a - 1) ^ (k - 1) := by
      have h2 : y ^ 13 = (a ^ 13) ^ ((k : ℝ) / 6) := by
        rw [hy, ← Real.rpow_natCast, ← Real.rpow_natCast a 13, ← Real.rpow_mul ha0, ← Real.rpow_mul ha0, mul_comm]
      have h3 : (2 * a - 1) ^ k = ((2 * a - 1) ^ 6) ^ ((k : ℝ) / 6) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast (2 * a - 1) 6, ← Real.rpow_mul hu0]
        congr 1
        push_cast
        ring
      calc y ^ 13 ≤ (2 * a - 1) ^ k := by
            rw [h2, h3]; exact Real.rpow_le_rpow (by positivity) (poly_big h ha2) (by linarith)
        _ ≤ _ := pow_le_pow_of_le_one hu0 hu1 (by omega)
    have h4 := pow_tangent (t := 8163 / 10000) (by norm_num) hy0 14
    have h5 : y * y ^ 13 = y ^ 14 := by ring
    have h6 := mul_le_mul_of_nonneg_left h1 hy0
    rw [h5] at h6
    have h7 := mul_le_mul_of_nonneg_left hx1 hb0
    norm_num at h4 hb3 ⊢
    linarith

end Powers
