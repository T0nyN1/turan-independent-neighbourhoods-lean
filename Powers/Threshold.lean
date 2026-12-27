import Powers.More
import Powers.Threshold.Value
import Powers.Threshold.Lam

/-!
# Odd k-graphs are not asymptotically optimal for small exponents

* `k = 6`, `p = 8/5` and `k = 7`, `p = 11/5`: three equal parts;
* `p = 2`: three equal parts for `7 ≤ k ≤ 9`, four equal parts for `k ≥ 10`;
* `p = 3`: four equal parts for `13 ≤ k ≤ 18`;
* `p = k / 6` for all `k ≥ 19`: one large and four small parts.
-/

namespace Powers

open Finset

variable {k : ℕ}

/-- Rational lower bounds for rational powers. -/
theorem le_rpow_div {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (m : ℕ) {d : ℕ} (hd : d ≠ 0) (h : c ^ d ≤ x ^ m) : c ≤ x ^ ((m : ℝ) / d) := by
  have h1 : c = (c ^ d) ^ ((1 : ℝ) / d) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc, mul_one_div, div_self (by exact_mod_cast hd), Real.rpow_one]
  have h2 : x ^ ((m : ℝ) / d) = (x ^ m) ^ ((1 : ℝ) / d) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_one_div]
  rw [h1, h2]
  exact Real.rpow_le_rpow (by positivity) h (by positivity)

theorem not_six : ¬ AsympOptimal 6 (8 / 5) := by
  intro h
  have h1 := (ao_six (by norm_num) h).trans lam_six
  have h2 : (522701 / 1000000 : ℝ) ≤ (2 / 3) ^ (8 / 5 : ℝ) := by
    have := le_rpow_div (c := 522701 / 1000000) (x := 2 / 3) (by norm_num) (by norm_num) 8 (d := 5) (by norm_num) (by norm_num)
    exact_mod_cast this
  have h3 : (172427 / 1000000 : ℝ) ≤ (1 / 3) ^ (8 / 5 : ℝ) := by
    have := le_rpow_div (c := 172427 / 1000000) (x := 1 / 3) (by norm_num) (by norm_num) 8 (d := 5) (by norm_num) (by norm_num)
    exact_mod_cast this
  linarith

theorem not_seven : ¬ AsympOptimal 7 (11 / 5) := by
  intro h
  have h1 := (ao_seven (by norm_num) h).trans lam_seven
  have h2 : (409825 / 1000000 : ℝ) ≤ (2 / 3) ^ (11 / 5 : ℝ) := by
    have := le_rpow_div (c := 409825 / 1000000) (x := 2 / 3) (by norm_num) (by norm_num) 11 (d := 5) (by norm_num) (by norm_num)
    exact_mod_cast this
  have h3 : (89193 / 1000000 : ℝ) ≤ (1 / 3) ^ (11 / 5 : ℝ) := by
    have := le_rpow_div (c := 89193 / 1000000) (x := 1 / 3) (by norm_num) (by norm_num) 11 (d := 5) (by norm_num) (by norm_num)
    exact_mod_cast this
  linarith

/-- `h` equal parts, for all `k > r` at once. -/
theorem ao_equal_ge (h r : ℕ) (hh : 1 ≤ h) (hk : 3 ≤ k) (hr : r + 1 ≤ k) {p : ℝ} (hp : 1 ≤ p) (hAO : AsympOptimal k p) :
    (1 - 1 / (h : ℝ)) ^ p * (1 - h * (1 - 1 / (h : ℝ)) ^ r) ≤ ((k - 1).factorial : ℝ) * lam k p := by
  refine le_trans ?_ (ao_equal h hh hk hp hAO)
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h2 : (0 : ℝ) ≤ 1 - 1 / (h : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact h1
  have h3 : (1 - 1 / (h : ℝ)) ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / (h : ℝ) := by positivity
    linarith
  have h4 : (1 - 1 / (h : ℝ)) ^ (k - 1) ≤ (1 - 1 / (h : ℝ)) ^ r := pow_le_pow_of_le_one h2 h3 (by omega)
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h2 _)
  have := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ h by linarith)
  linarith

theorem not_two (hk : 7 ≤ k) : ¬ AsympOptimal k 2 := by
  intro h
  rcases Nat.lt_or_ge k 8 with h1 | h1
  · obtain rfl : k = 7 := by omega
    have h2 := (ao_seven (by norm_num) h).trans (lam_two (k := 7) (m := 4) (t := 1 / 2) (c := 11 / 32) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))
    norm_num at h2
  rcases Nat.lt_or_ge k 10 with h2 | h2
  · have h3 := (ao_equal_ge 3 7 (by norm_num) (by omega) h1 (by norm_num) h).trans (lam_two (k := k) (m := 5) (t := 9 / 16)
      (c := 3627 / 10000) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num))
    norm_num at h3
  rcases Nat.lt_or_ge k 14 with h3 | h3
  · have h4 := (ao_equal_ge 4 9 (by norm_num) (by omega) h2 (by norm_num) h).trans (lam_two (k := k) (m := 7) (t := 16 / 25)
      (c := 3915 / 10000) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num))
    norm_num at h4
  · have h4 := (ao_equal_ge 4 13 (by norm_num) (by omega) h3 (by norm_num) h).trans (lam_le_half (by omega) (by norm_num))
    norm_num at h4

theorem not_three (hk : 13 ≤ k) (hk2 : k ≤ 18) : ¬ AsympOptimal k 3 := by
  intro h
  have hr : ∀ x : ℝ, x ^ (3 : ℝ) = x ^ 3 := fun x => by exact_mod_cast Real.rpow_natCast x 3
  rcases Nat.lt_or_ge k 17 with h1 | h1
  · have h2 := (ao_equal_ge 4 12 (by norm_num) (by omega) hk (by norm_num) h).trans (lam_three (k := k) (m := 8) (t := 18 / 25)
      (c := 3666 / 10000) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num))
    rw [hr] at h2
    norm_num at h2
  · have h2 := (ao_equal_ge 4 16 (by norm_num) (by omega) h1 (by norm_num) h).trans (lam_three (k := k) (m := 9) (t := 37 / 50)
      (c := 3801 / 10000) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num))
    rw [hr] at h2
    norm_num at h2

/-- One large part and four small parts; a small part `v` is chosen such that `(1 - v) ^ (k - 1) = 1 / 27`. -/
theorem not_linear (hk : 19 ≤ k) : ¬ AsympOptimal k ((k : ℝ) / 6) := by
  intro h
  have hk' : (19 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hp : (1 : ℝ) ≤ (k : ℝ) / 6 := by linarith
  set q : ℝ := (1 / 27 : ℝ) ^ (1 / ((k : ℝ) - 1)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hqk : q ^ (k - 1) = 1 / 27 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hk1, one_div_mul_cancel (by linarith), Real.rpow_one]
  have hq1 : q ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by apply div_nonneg <;> linarith)
  have hq2 : 832 / 1000 ≤ q := by
    by_contra hcon
    push Not at hcon
    have h1 : q ^ (k - 1) < (832 / 1000 : ℝ) ^ (k - 1) := pow_lt_pow_left₀ hcon hq0.le (by omega)
    have h2 : (832 / 1000 : ℝ) ^ (k - 1) ≤ (832 / 1000 : ℝ) ^ 18 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [hqk] at h1
    norm_num at h1 h2
    linarith
  have hqp : 5599 / 10000 ≤ q ^ ((k : ℝ) / 6) := by
    have h1 : q ^ ((k : ℝ) / 6) = (1 / 27 : ℝ) ^ (1 / ((k : ℝ) - 1) * ((k : ℝ) / 6)) := by rw [hq, ← Real.rpow_mul (by norm_num)]
    have h2 : 1 / ((k : ℝ) - 1) * ((k : ℝ) / 6) ≤ ((19 : ℕ) : ℝ) / (108 : ℕ) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by norm_num)]
      push_cast
      linarith
    rw [h1]
    exact (le_rpow_div (c := 5599 / 10000) (x := 1 / 27) (by norm_num) (by norm_num) 19 (d := 108) (by norm_num) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h2)
  have hsum : ∀ f : ZMod 5 → ℝ, ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 := fun f => Fin.sum_univ_five f
  let w : ZMod 5 → ℝ := fun i => if i = 0 then 1 - 4 * (1 - q) else 1 - q
  have hw : w 0 = 1 - 4 * (1 - q) ∧ w 1 = 1 - q ∧ w 2 = 1 - q ∧ w 3 = 1 - q ∧ w 4 = 1 - q :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h1 := ao_union (h := 5) (by omega) hp h w (fun i => by simp only [w]; split_ifs <;> linarith)
    (by rw [hsum, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2]; ring)
  rw [hsum, hsum, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2] at h1
  simp only [sub_sub_cancel, hqk] at h1
  have h2 := lam_big hk
  have h3 : (4 * (1 - q)) ^ (k - 1) ≤ 8 / 10000 := by
    calc (4 * (1 - q)) ^ (k - 1) ≤ (672 / 1000 : ℝ) ^ (k - 1) := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ (672 / 1000 : ℝ) ^ 18 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ _ := by norm_num
  have h4 : 0 ≤ (4 * (1 - q)) ^ ((k : ℝ) / 6) := Real.rpow_nonneg (by linarith) _
  have h5 : (4 * (5599 / 10000 : ℝ)) * (23 / 27 - 8 / 10000) ≤
      ((4 * (1 - q)) ^ ((k : ℝ) / 6) + q ^ ((k : ℝ) / 6) + q ^ ((k : ℝ) / 6) + q ^ ((k : ℝ) / 6) + q ^ ((k : ℝ) / 6)) *
        (1 - ((4 * (1 - q)) ^ (k - 1) + 1 / 27 + 1 / 27 + 1 / 27 + 1 / 27)) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  push_cast at h1
  have h6 := h5.trans h1
  norm_num at h6
  linarith

/-- Theorem 1.1 (iii). -/
theorem notOptimal : NotOptimal := ⟨fun _ hk => not_two hk, not_six⟩

/-- If odd `k`-graphs are not asymptotically optimal for `p`, then `p₀(k) ≥ p`; the set in the definition of `p₀` is not empty
by Theorem 1.1 (i). -/
theorem le_p₀ (hU : ThresholdUpper) (hk : 4 ≤ k) {p : ℝ} (h : ¬ AsympOptimal k p) : p ≤ p₀ k := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  refine le_csInf ⟨3 * ((k : ℝ) - 1), by linarith, fun p hp => (hU.2 k hk).1 p hp⟩ fun q hq => ?_
  by_contra hcon
  push Not at hcon
  exact h (hq.2 p hcon.le)

/-- Theorem 1.1 (ii). -/
theorem thresholdLower_of (hU : ThresholdUpper) : ThresholdLower := by
  intro k hk
  have hk' : (6 : ℝ) ≤ k := by exact_mod_cast hk
  rcases Nat.lt_or_ge k 7 with h1 | h1
  · obtain rfl : k = 6 := by omega
    refine le_trans ?_ (le_p₀ hU (by norm_num) not_six)
    norm_num
  rcases Nat.lt_or_ge k 13 with h2 | h2
  · refine le_trans ?_ (le_p₀ hU (by omega) (not_two h1))
    have : (k : ℝ) ≤ 12 := by exact_mod_cast (by omega : k ≤ 12)
    linarith
  rcases Nat.lt_or_ge k 19 with h3 | h3
  · refine le_trans ?_ (le_p₀ hU (by omega) (not_three h2 (by omega)))
    have : (k : ℝ) ≤ 18 := by exact_mod_cast (by omega : k ≤ 18)
    linarith
  · exact le_p₀ hU (by omega) (not_linear h3)

/-- Theorem 5.1 and the second sentence of Proposition 5.3 (ii). -/
theorem notOptimalLinear_of (hU : ThresholdUpper) : NotOptimalLinear :=
  ⟨⟨19, fun _ hk => not_linear hk⟩, le_p₀ hU (by norm_num) not_six, le_p₀ hU (by norm_num) not_seven,
    fun _ hk => le_p₀ hU (by omega) (not_two (by omega))⟩

end Powers
