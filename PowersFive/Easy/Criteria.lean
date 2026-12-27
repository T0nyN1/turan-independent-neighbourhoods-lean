import PowersFive.Dual

/-!
# The bound from one weighted count of the edges, and the two criteria for the easy regions

* `far`: the weighted edge bound with weight `w ≤ 1` on `A` and `1` outside `A`; every edge has a vertex outside `A`. `w = 1` is `Dual.easy`.
* `lo_of`: small `a`; one strict inequality at `p₀` is enough for all `p₀ ≤ p ≤ 6`.
* `hi_of`: large `a`; one strict inequality at `p₁` is enough for all `1 ≤ p ≤ p₁`.
-/

namespace PowersFive.Easy

open Finset Powers PowersFive.Dual

/-- `F_p` with factor `24`, for real `p`. -/
noncomputable def Fs (p a : ℝ) : ℝ :=
  (4 * a ^ 3 * (1 - a) + 4 * a * (1 - a) ^ 3) * a ^ p + (a ^ 4 + 6 * a ^ 2 * (1 - a) ^ 2) * (1 - a) ^ p

theorem Fs_le {p a : ℝ} (hp : 1 ≤ p) (h0 : 0 ≤ a) (h1 : a ≤ 1) : Fs p a ≤ 24 * lam 5 p := targetS p a _ hp h0 h1 le_rfl

theorem Fs_one_le {a : ℝ} (h0 : 0 ≤ a) : Fs 1 a ≤ 40 / 81 := by
  have e1 := Tr.F_one_gap a
  have e2 := mul_nonneg (sq_nonneg (a - 2 / 3)) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (Tr.gap_factor_pos h0))
  have e3 := F_five (le_refl (1 : ℝ)) a
  unfold Fs
  rw [Real.rpow_one, Real.rpow_one] at e3 ⊢
  linarith

/-! ## One weighted count -/

theorem tys_sum : ∀ τ ∈ tys, τ 0 + τ 1 + τ 2 + τ 3 = 4 := by decide +kernel

/-- The certificate with one weighted count of the edges. -/
theorem far {Q : Set (ℝ × ℝ)} {σ : ℝ} (hσ : 0 < σ) (h : ∀ p a : ℝ, (p, a) ∈ Q → 1 ≤ p ∧ p ≤ 6 ∧ 0 < a ∧ a ≤ 1 ∧
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ 40 / 81 * a ^ (p - 1) * ((w * a + (1 - a)) ^ 5 / w ^ 4) + σ ≤ 24 * lam 5 p) : RangeOn Q := by
  refine (special Q).1 ⟨1, σ, 1, 1, hσ, one_pos, one_pos, fun p a hq => ?_⟩
  obtain ⟨hp, hp6, ha0, ha1, w, hw0, hw1, hl⟩ := h p a hq
  refine ⟨hp, hp6, ha1, 1, one_pos, le_rfl, fun ze th X Z _ _ _ _ _ _ _ => Or.inl ?_⟩
  have hg : 0 ≤ a ^ (p - 1) := by positivity
  refine ⟨1, ⟨1, fun _ => 0, fun _ => a ^ (p - 1) / w ^ 4, fun _ => ![w, w, 1, 1], fun _ _ => 0, fun _ => 0⟩, 1, 24 * lam 5 p, by norm_num, by linarith,
    ?_, ?_, ?_, ?_⟩
  · exact ⟨by simp, fun i => by simp⟩
  · refine ⟨fun _ => by positivity, fun _ i => by fin_cases i <;> simp <;> linarith, fun ε _ => by simp, fun τ hτ c hc => ?_⟩
    have hs : 0 ≤ ∑ i, c i := sum_nonneg fun i _ => hc.nonneg i
    have h1 := rpow_le_mul hp hs hc.sum
    have h01 : 0 ≤ c 0 + c 1 := add_nonneg (hc.nonneg 0) (hc.nonneg 1)
    have h23 : 0 ≤ c 2 + c 3 := add_nonneg (hc.nonneg 2) (hc.nonneg 3)
    have h2 : w ^ 4 * ∑ i, c i ≤ w ^ (τ 0 + τ 1) * (w * (c 0 + c 1) + (c 2 + c 3)) := by
      rw [Fin.sum_univ_four]
      have hτ4 := tys_sum τ hτ
      rcases Nat.lt_or_ge (τ 0 + τ 1) 4 with h3 | h3
      · have h4 : w ^ 4 ≤ w ^ (τ 0 + τ 1 + 1) := pow_le_pow_of_le_one hw0.le hw1 (by omega)
        have h5 : w ^ 4 ≤ w ^ (τ 0 + τ 1) := pow_le_pow_of_le_one hw0.le hw1 (by omega)
        have h6 := mul_le_mul_of_nonneg_right h4 h01
        have h7 := mul_le_mul_of_nonneg_right h5 h23
        rw [pow_succ w (τ 0 + τ 1)] at h6
        linarith
      · obtain ⟨h8, h9⟩ := hc.inA ⟨by omega, by omega⟩
        have h5 : τ 0 + τ 1 = 4 := by omega
        rw [h5, h8, h9]
        linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ a ^ (p - 1) / w ^ 4 by positivity)
    have h4 : a ^ (p - 1) / w ^ 4 * (w ^ 4 * ∑ i, c i) = a ^ (p - 1) * ∑ i, c i := by field_simp
    rw [h4] at h3
    have h5 : ∑ i, a ^ (p - 1) / w ^ 4 * (∏ j, (![w, w, 1, 1] : Fin 4 → ℝ) j ^ τ j) * (![w, w, 1, 1] : Fin 4 → ℝ) i * c i =
        a ^ (p - 1) / w ^ 4 * (w ^ (τ 0 + τ 1) * (w * (c 0 + c 1) + (c 2 + c 3))) := by
      simp only [Fin.sum_univ_four, Fin.prod_univ_four]
      simp [pow_add]
      ring
    simp only [Mult.val, Mult.coef, Mult.lin, gain, univ_unique, sum_singleton, zero_sub, neg_mul, sum_neg_distrib, h5]
    simp
    linarith
  · simp [Mult.den]
  · have h0 : ∀ l : List (Fin 4 → ℕ), (l.map fun _ => (0 : ℝ)).sum = 0 := fun l => by simp
    have hu : ∑ i, (![w, w, 1, 1] : Fin 4 → ℝ) i * atoms a X Z i = w * a + (1 - a) := by rw [Fin.sum_univ_four]; simp [atoms]; ring
    simp only [Mult.rhs, Mult.den, mul_zero, zero_mul, hu, h0, univ_unique, sum_singleton, zero_add, sum_const_zero, add_zero, mul_one]
    refine le_trans (le_of_eq ?_) hl
    ring

/-! ## Small `a` -/

/-- If the edge bound beats `F_{p₀}(a')` at `a = v`, it does so for all `p ≥ p₀` and all `a ≤ v`. -/
theorem lo_of {p₀ v a' : ℝ} (hp₀ : 1 < p₀) (hv0 : 0 < v) (hv1 : v ≤ 1) (h0 : 0 ≤ a') (h1 : a' ≤ 1) (h : 40 / 81 * v ^ (p₀ - 1) < Fs p₀ a') :
    RangeOn {q : ℝ × ℝ | p₀ ≤ q.1 ∧ q.1 ≤ 6 ∧ 0 < q.2 ∧ q.2 ≤ v} := by
  have hb : 0 ≤ 1 - a' := by linarith
  set c₁ := (4 * a' ^ 3 * (1 - a') + 4 * a' * (1 - a') ^ 3) * a' with hc₁
  set c₂ := (a' ^ 4 + 6 * a' ^ 2 * (1 - a') ^ 2) * (1 - a') with hc₂
  have h1c : 0 ≤ c₁ := by positivity
  have h2c : 0 ≤ c₂ := by positivity
  have hF : ∀ p : ℝ, 1 ≤ p → Fs p a' = v ^ (p - 1) * (c₁ * (a' / v) ^ (p - 1) + c₂ * ((1 - a') / v) ^ (p - 1)) := by
    intro p hp
    have hv : v ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hv0 _).ne'
    unfold Fs
    rw [rpow_eq_mul hp h0, rpow_eq_mul hp hb, Real.div_rpow h0 hv0.le, Real.div_rpow hb hv0.le, hc₁, hc₂]
    field_simp
  have hsum : c₁ + c₂ ≤ 40 / 81 := by
    have := Fs_one_le h0
    unfold Fs at this
    rw [Real.rpow_one, Real.rpow_one] at this
    exact this
  set d := c₁ * (a' / v) ^ (p₀ - 1) + c₂ * ((1 - a') / v) ^ (p₀ - 1) - 40 / 81 with hd
  have hd0 : 0 < d := by
    rw [hF p₀ hp₀.le, mul_comm] at h
    have := lt_of_mul_lt_mul_left h (Real.rpow_nonneg hv0.le _)
    linarith
  -- convexity in the exponent
  have pw : ∀ {x q q₀ : ℝ}, 0 ≤ x → 0 < q₀ → q₀ ≤ q → x ^ q₀ - 1 ≤ q₀ / q * (x ^ q - 1) := by
    intro x q q₀ hx hq0 hqq
    have hq : 0 < q := by linarith
    have hr : 1 ≤ q / q₀ := by rw [le_div_iff₀ hq0]; linarith
    have h3 := one_add_mul_self_le_rpow_one_add (show -1 ≤ x ^ q₀ - 1 by linarith [Real.rpow_nonneg hx q₀]) hr
    rw [add_sub_cancel, ← Real.rpow_mul hx, mul_div_cancel₀ _ hq0.ne'] at h3
    have h4 : q₀ / q * (q / q₀ * (x ^ q₀ - 1)) = x ^ q₀ - 1 := by field_simp
    rw [← h4]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine easy (σ := d * v ^ (5 : ℝ)) (by positivity) fun p a hq => ?_
  obtain ⟨g1, g2, g3, g4⟩ := hq
  simp only at g1 g2 g3 g4
  have hp : 1 ≤ p := by linarith
  refine ⟨hp, g2, g3, g4.trans hv1, le_trans ?_ (Fs_le hp h0 h1)⟩
  have hq0 : 0 < p₀ - 1 := by linarith
  have hqq : p₀ - 1 ≤ p - 1 := by linarith
  have hq : 0 < p - 1 := by linarith
  have k1 := mul_le_mul_of_nonneg_left (pw (div_nonneg h0 hv0.le) hq0 hqq) h1c
  have k2 := mul_le_mul_of_nonneg_left (pw (div_nonneg hb hv0.le) hq0 hqq) h2c
  have key : 40 / 81 + d ≤ c₁ * (a' / v) ^ (p - 1) + c₂ * ((1 - a') / v) ^ (p - 1) := by
    set S := c₁ * (a' / v) ^ (p - 1) + c₂ * ((1 - a') / v) ^ (p - 1) with hS
    have k3 : 40 / 81 + d - (c₁ + c₂) ≤ (p₀ - 1) / (p - 1) * (S - (c₁ + c₂)) := by
      have : (p₀ - 1) / (p - 1) * (S - (c₁ + c₂)) = c₁ * ((p₀ - 1) / (p - 1) * ((a' / v) ^ (p - 1) - 1)) +
          c₂ * ((p₀ - 1) / (p - 1) * (((1 - a') / v) ^ (p - 1) - 1)) := by rw [hS]; ring
      rw [this]; linarith
    have k4 : (p₀ - 1) / (p - 1) ≤ 1 := by rw [div_le_one hq]; exact hqq
    have k5 : 0 < (p₀ - 1) / (p - 1) := by positivity
    have k6 : 0 ≤ S - (c₁ + c₂) := by
      by_contra hneg
      have := mul_neg_of_pos_of_neg k5 (not_le.1 hneg)
      linarith
    have := mul_le_mul_of_nonneg_right k4 k6
    linarith
  rw [hF p hp]
  have k7 : a ^ (p - 1) ≤ v ^ (p - 1) := Real.rpow_le_rpow g3.le g4 hq.le
  have k8 : v ^ (5 : ℝ) ≤ v ^ (p - 1) := Real.rpow_le_rpow_of_exponent_ge hv0 hv1 (by linarith)
  have k9 := mul_le_mul_of_nonneg_left key (Real.rpow_nonneg hv0.le (p - 1))
  have k10 := mul_le_mul_of_nonneg_left k8 hd0.le
  linarith

/-- For `a ≤ 0.529` the edge bound is enough for all `p ≥ P₀ > 1`, because `0.529 ^ 3 < 4 / 27` (weighted AM-GM). -/
theorem lo_near_one {P₀ : ℝ} (hP : 1 < P₀) : RangeOn {q : ℝ × ℝ | P₀ ≤ q.1 ∧ q.1 ≤ 6 ∧ 0 < q.2 ∧ q.2 ≤ 529 / 1000} := by
  refine lo_of (a' := 2 / 3) hP (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  have hq : 0 < P₀ - 1 := by linarith
  have h1 := Real.geom_mean_le_arith_mean2_weighted (show (0 : ℝ) ≤ 2 / 3 by norm_num) (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    (show (0 : ℝ) ≤ (2 / 3) ^ (P₀ - 1) by positivity) (show (0 : ℝ) ≤ (1 / 3) ^ (P₀ - 1) by positivity) (by norm_num)
  have h2 : ((2 / 3 : ℝ) ^ (P₀ - 1)) ^ (2 / 3 : ℝ) * ((1 / 3 : ℝ) ^ (P₀ - 1)) ^ (1 / 3 : ℝ) = ((4 / 27 : ℝ) ^ (1 / 3 : ℝ)) ^ (P₀ - 1) := by
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (P₀ - 1), mul_comm (P₀ - 1), Real.rpow_mul (by norm_num),
      Real.rpow_mul (by norm_num), ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [show (2 / 3 : ℝ) ^ (2 / 3 : ℝ) = ((2 / 3 : ℝ) ^ (2 : ℝ)) ^ (1 / 3 : ℝ) by rw [← Real.rpow_mul (by norm_num)]; norm_num,
      ← Real.mul_rpow (by positivity) (by norm_num)]
    congr 1
    rw [Real.rpow_two]; norm_num
  have h3 : (529 / 1000 : ℝ) < (4 / 27 : ℝ) ^ (1 / 3 : ℝ) := by
    have : (529 / 1000 : ℝ) = ((529 / 1000 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [this]
    exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  have h4 : (529 / 1000 : ℝ) ^ (P₀ - 1) < ((4 / 27 : ℝ) ^ (1 / 3 : ℝ)) ^ (P₀ - 1) := Real.rpow_lt_rpow (by norm_num) h3 hq
  rw [h2] at h1
  unfold Fs
  rw [rpow_eq_mul hP.le (by norm_num), rpow_eq_mul hP.le (by norm_num), show (1 - 2 / 3 : ℝ) = 1 / 3 by norm_num]
  have h5 : (4 * (2 / 3 : ℝ) ^ 3 * (1 / 3) + 4 * (2 / 3) * (1 / 3) ^ 3) * ((2 / 3 : ℝ) ^ (P₀ - 1) * (2 / 3)) +
      ((2 / 3) ^ 4 + 6 * (2 / 3) ^ 2 * (1 / 3) ^ 2) * ((1 / 3 : ℝ) ^ (P₀ - 1) * (1 / 3)) =
      40 / 81 * (2 / 3 * (2 / 3 : ℝ) ^ (P₀ - 1) + 1 / 3 * (1 / 3 : ℝ) ^ (P₀ - 1)) := by ring
  rw [h5]
  exact mul_lt_mul_of_pos_left (h4.trans_le h1) (by norm_num)

/-! ## Large `a` -/

/-- `(1 - a) a ^ q` decreases for `a ≥ q / (q + 1)`. -/
theorem bernoulli {v a q : ℝ} (hv0 : 0 < v) (hva : v ≤ a) (ha1 : a ≤ 1) (hq : 1 ≤ q) (h : q * (1 - v) ≤ v) : (1 - a) * a ^ q ≤ (1 - v) * v ^ q := by
  have ha0 : 0 < a := by linarith
  have h1 := one_add_mul_self_le_rpow_one_add (show -1 ≤ v / a - 1 by linarith [div_pos hv0 ha0]) hq
  rw [add_sub_cancel, Real.div_rpow hv0.le ha0.le, le_div_iff₀ (by positivity)] at h1
  have h2 : 1 - a ≤ (1 - v) * (1 + q * (v / a - 1)) := by
    have h3 : (1 - v) * (1 + q * (v / a - 1)) - (1 - a) = (a - v) * (a - q * (1 - v)) / a := by field_simp; ring
    have h4 : 0 ≤ (a - v) * (a - q * (1 - v)) / a := div_nonneg (mul_nonneg (by linarith) (by linarith)) ha0.le
    linarith
  have h5 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ a ^ q by positivity)
  have h6 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - v by linarith)
  linarith

/-- If the weighted edge bound beats `F_{p₁}(a')` at `a = v`, it does so for all `p ≤ p₁` and all `a ≥ v`. -/
theorem hi_of {p₁ v a' : ℝ} (hp₁ : p₁ ≤ 6) (hv : 4 / 5 ≤ v) (hv1 : v ≤ 1) (h0 : 1 - v ≤ a') (h1 : a' ≤ v) (hv2 : (3 + p₁) * (1 - v) ≤ v)
    (h : 3125 / 256 * (40 / 81) * ((1 - v) * v ^ (3 + p₁)) < Fs p₁ a') :
    RangeOn {q : ℝ × ℝ | 1 ≤ q.1 ∧ q.1 ≤ p₁ ∧ v ≤ q.2 ∧ q.2 ≤ 1} := by
  have hv0 : 0 < v := by linarith
  have ha' : 0 ≤ a' := by linarith
  have hb : 0 ≤ 1 - a' := by linarith
  set c₁ := 4 * a' ^ 3 * (1 - a') + 4 * a' * (1 - a') ^ 3 with hc₁
  set c₂ := a' ^ 4 + 6 * a' ^ 2 * (1 - a') ^ 2 with hc₂
  have h1c : 0 ≤ c₁ := by positivity
  have h2c : 0 ≤ c₂ := by positivity
  have hF : ∀ p : ℝ, Fs p a' = v ^ p * (c₁ * (a' / v) ^ p + c₂ * ((1 - a') / v) ^ p) := by
    intro p
    have hvp : v ^ p ≠ 0 := (Real.rpow_pos_of_pos hv0 _).ne'
    unfold Fs
    rw [Real.div_rpow ha' hv0.le, Real.div_rpow hb hv0.le, hc₁, hc₂]
    field_simp
  have hpow : ∀ x p : ℝ, 0 < x → x ^ (3 + p) = x ^ p * x ^ 3 := by
    intro x p hx
    rw [Real.rpow_add hx, mul_comm]; norm_num
  set d := c₁ * (a' / v) ^ p₁ + c₂ * ((1 - a') / v) ^ p₁ - 3125 / 256 * (40 / 81) * ((1 - v) * v ^ 3) with hd
  have hd0 : 0 < d := by
    rw [hF p₁, hpow v p₁ hv0] at h
    have h2 : v ^ p₁ * (3125 / 256 * (40 / 81) * ((1 - v) * v ^ 3)) < v ^ p₁ * (c₁ * (a' / v) ^ p₁ + c₂ * ((1 - a') / v) ^ p₁) := by linarith
    have := lt_of_mul_lt_mul_left h2 (Real.rpow_nonneg hv0.le _)
    linarith
  set σ := d * v ^ (6 : ℝ) / 2 with hσ
  have hσ0 : 0 < σ := by positivity
  refine far hσ0 fun p a hq => ?_
  obtain ⟨g1, g2, g3, g4⟩ := hq
  simp only at g1 g2 g3 g4
  have ha0 : 0 < a := by linarith
  -- the value of `F`
  have hbases : ∀ x : ℝ, 0 ≤ x → x ≤ v → (x / v) ^ p₁ ≤ (x / v) ^ p := by
    intro x hx hxv
    rcases hx.eq_or_lt with h3 | h3
    · rw [← h3, zero_div, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    · exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (by rw [div_le_one hv0]; exact hxv) g2
  have k1 := mul_le_mul_of_nonneg_left (hbases a' ha' h1) h1c
  have k2 := mul_le_mul_of_nonneg_left (hbases (1 - a') hb (by linarith)) h2c
  have key : 3125 / 256 * (40 / 81) * ((1 - v) * v ^ (3 + p)) + 2 * σ ≤ Fs p a' := by
    have k3 : 3125 / 256 * (40 / 81) * ((1 - v) * v ^ 3) + d ≤ c₁ * (a' / v) ^ p + c₂ * ((1 - a') / v) ^ p := by linarith
    have k4 := mul_le_mul_of_nonneg_left k3 (Real.rpow_nonneg hv0.le p)
    have k5 : v ^ (6 : ℝ) ≤ v ^ p := Real.rpow_le_rpow_of_exponent_ge hv0 hv1 (by linarith)
    have k6 := mul_le_mul_of_nonneg_left k5 hd0.le
    rw [hF p, hpow v p hv0]
    linarith
  have hl := Fs_le g1 ha' (by linarith : a' ≤ 1)
  refine ⟨g1, by linarith, ha0, g4, ?_⟩
  rcases g4.eq_or_lt with h5 | h5
  · -- `a = 1`
    refine ⟨min 1 σ, by positivity, min_le_left _ _, ?_⟩
    have hw : 0 < min 1 σ := by positivity
    have hw2 : min 1 σ ≤ σ := min_le_right _ _
    rw [h5, Real.one_rpow]
    have k7 : (min 1 σ * 1 + (1 - 1)) ^ 5 / min 1 σ ^ 4 = min 1 σ := by field_simp; ring
    have k8 : 0 ≤ 3125 / 256 * (40 / 81) * ((1 - v) * v ^ (3 + p)) := mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by positivity))
    rw [k7]
    linarith
  · have hb0 : 0 < 1 - a := by linarith
    refine ⟨4 * (1 - a) / a, by positivity, by rw [div_le_one ha0]; linarith, ?_⟩
    have k7 : 40 / 81 * a ^ (p - 1) * ((4 * (1 - a) / a * a + (1 - a)) ^ 5 / (4 * (1 - a) / a) ^ 4) = 3125 / 256 * (40 / 81) * ((1 - a) * a ^ (3 + p)) := by
      rw [hpow a p ha0, rpow_eq_mul g1 ha0.le]
      field_simp
      ring
    have k8 := bernoulli hv0 g3 g4 (show 1 ≤ 3 + p by linarith)
      ((mul_le_mul_of_nonneg_right (by linarith : 3 + p ≤ 3 + p₁) (by linarith : 0 ≤ 1 - v)).trans hv2)
    rw [k7]
    linarith

end PowersFive.Easy
