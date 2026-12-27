import Powers.Steps

/-!
# Admissible pairs: monotonicity, and the reduction to inequalities at one exponent

All functions of the paper are used after multiplication by `(k - 1)!` and division by `a₀ ^ p`, where `a₀` is a point near the maximum of `F`.
After the division the left sides of (A) and (C) are nonincreasing in `p`, and the lower bound `(1 - η) P_o(a₀)` for the right side does not depend
on `p`. So one exponent `P` suffices for all `p ≥ P`.
-/

namespace Powers.AdmPart

open Finset

variable {k : ℕ}

theorem fact_pos (k : ℕ) : (0 : ℝ) < ((k - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _

/-! ## The functions U and F -/

theorem U_low {p a : ℝ} (ha : a ≤ 1 / 2) : ((k - 1).factorial : ℝ) * U k p a = a ^ p := by
  have h := (fact_pos k).ne'
  rw [U, min_eq_left (by linarith), mul_div_cancel₀ _ h]; ring

theorem U_high {p a : ℝ} (ha : 1 / 2 ≤ a) :
    ((k - 1).factorial : ℝ) * U k p a = a ^ (k - 1) * (1 - a) ^ p + (1 - a ^ (k - 1)) * a ^ p := by
  have h := (fact_pos k).ne'
  rw [U, min_eq_right (by linarith), mul_div_cancel₀ _ h]

/-- `(1 + (2 a - 1) ^ (k - 1)) / 2` -/
noncomputable def sP (k : ℕ) (a : ℝ) : ℝ := (1 + (2 * a - 1) ^ (k - 1)) / 2

theorem F_le_sP (hk : 2 ≤ k) {p a : ℝ} (hp : 0 < p) (ha1 : a ≤ 1) :
    ((k - 1).factorial : ℝ) * F k p a ≤ (1 - sP k a) * a ^ p + sP k a * (1 - a) ^ p := by
  rw [F_eq hk hp, Po, Pe, sP]
  have h1 : 0 ≤ (1 - a) ^ p := Real.rpow_nonneg (by linarith) p
  have h2 : (0 : ℝ) ≤ if Odd k then (1 - a) ^ (k - 1) else 0 := by
    split_ifs
    · exact pow_nonneg (by linarith) _
    · exact le_rfl
  nlinarith [mul_nonneg h2 h1]

theorem pow_le_sP {a : ℝ} (ha : 1 / 2 ≤ a) : a ^ (k - 1) ≤ sP k a := by
  have h1 : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := by simp
  have h2 : 2 * a - 1 ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; linarith
  have h := (convexOn_pow (𝕜 := ℝ) (k - 1)).2 h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, one_pow] at h
  have e : 1 / 2 * 1 + 1 / 2 * (2 * a - 1) = a := by ring
  rw [e] at h
  rw [sP]; linarith

theorem sP_mono {a₁ a : ℝ} (h1 : 1 / 2 ≤ a₁) (h : a₁ ≤ a) : sP k a₁ ≤ sP k a := by
  have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 2 * a₁ - 1) (by linarith : 2 * a₁ - 1 ≤ 2 * a - 1) (k - 1)
  rw [sP, sP]; linarith

theorem sP_le_one {a : ℝ} (h1 : 1 / 2 ≤ a) (h : a ≤ 1) : sP k a ≤ 1 := by
  have := pow_le_one₀ (by linarith : (0 : ℝ) ≤ 2 * a - 1) (by linarith : 2 * a - 1 ≤ 1) (n := k - 1)
  rw [sP]; linarith

/-- The lower bound for `λ`. -/
theorem lam_ge_at (hk : 2 ≤ k) {p a : ℝ} (hp : 0 < p) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    Po k a * a ^ p + Pe k a * (1 - a) ^ p ≤ ((k - 1).factorial : ℝ) * lam k p := by
  rw [← F_eq hk hp]
  exact mul_le_mul_of_nonneg_left (F_le_lam hp ⟨h0, h1⟩) (fact_pos k).le

/-- Powers of numbers in `[0, 1]`: larger exponents and smaller bases give smaller powers. -/
theorem rpow_le_of {x y P p c : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (hP : 0 < P) (hp : P ≤ p) (h : y ^ P ≤ c) : x ^ p ≤ c := by
  rcases hx.eq_or_lt with rfl | hx'
  · rw [Real.zero_rpow (by linarith)]
    exact le_trans (Real.rpow_nonneg hxy P) h
  · calc x ^ p ≤ x ^ P := Real.rpow_le_rpow_of_exponent_ge hx' (hxy.trans hy) hp
      _ ≤ y ^ P := Real.rpow_le_rpow hx hxy hP.le
      _ ≤ c := h

/-! ## The numbers θ and κ -/

theorem theta_pos (hk : 3 ≤ k) {p a ξ : ℝ} (hp : 0 < p) (ha1 : a < 1) (h1 : 1 - a < ξ) (h2 : ξ < 2 * a - 1) :
    0 < θ k p a ξ := by
  refine lt_of_lt_of_le ?_ (le_max_left _ _)
  have hξ : 0 < ξ := by linarith
  have e1 : (2 * a - 1) ^ (k - 2) < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have e2 : ((1 - ξ) / a) ^ p < 1 :=
    Real.rpow_lt_one (div_nonneg (by linarith) (by linarith)) ((div_lt_one (by linarith)).2 (by linarith)) hp
  rw [θ₁]
  exact div_pos (by linarith) (mul_pos (pow_pos hξ _) (by linarith))

/-- Lemma 3.2 (ii) with enclosures: `c θ ≤ 1` at one point gives it for all larger `a` and `p`. -/
theorem theta_le (hk : 3 ≤ k) {P p c ξ a₁ a γ δ : ℝ} (haa : a₁ ≤ a) (ha1 : a < 1) (h1 : 1 - a₁ < ξ) (h2 : ξ < 2 * a₁ - 1)
    (hP : 0 < P) (hp : P ≤ p) (hγ : ((1 - ξ) / a₁) ^ P ≤ γ) (hδ : ((ξ + (1 - a₁)) / a₁) ^ P ≤ δ) (hc : 0 ≤ c)
    (t1 : c * (1 - (2 * a₁ - 1) ^ (k - 2)) ≤ 2 * ξ ^ (k - 2) * (1 - γ))
    (t2 : c * (((k : ℝ) - 2) * (1 - a₁)) ≤ 2 * (2 * a₁ - 1) * (1 - δ))
    (t3 : Odd k → c * (k * (1 - a₁) ^ (k - 1)) ≤ a₁ ^ (k - 1)) : c * θ k p a ξ ≤ 1 := by
  have hξ : 0 < ξ := by linarith
  have ha0 : 0 < a := by linarith
  have hk2 : (0 : ℝ) ≤ (k : ℝ) - 2 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hp0 : 0 < p := by linarith
  rw [θ, mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc]
  refine max_le ?_ (max_le ?_ ?_)
  · have g1 : ((1 - ξ) / a) ^ p ≤ γ := by
      refine rpow_le_of (div_nonneg (by linarith) ha0.le) ?_ ((div_le_one (by linarith)).2 (by linarith)) hP hp hγ
      exact div_le_div_of_nonneg_left (by linarith) (by linarith) haa
    have e2 : ((1 - ξ) / a) ^ p < 1 :=
      Real.rpow_lt_one (div_nonneg (by linarith) (by linarith)) ((div_lt_one (by linarith)).2 (by linarith)) hp0
    have g2 : (2 * a₁ - 1) ^ (k - 2) ≤ (2 * a - 1) ^ (k - 2) := pow_le_pow_left₀ (by linarith) (by linarith) _
    have g3 := pow_pos hξ (k - 2)
    rw [θ₁, ← mul_div_assoc, div_le_one (mul_pos g3 (by linarith))]
    nlinarith [mul_le_mul_of_nonneg_left g2 hc, mul_le_mul_of_nonneg_left g1 g3.le]
  · have hξa : ξ + (1 - a) ≤ ξ + (1 - a₁) := by linarith
    have g1 : ((ξ + (1 - a)) / a) ^ p ≤ δ := by
      refine rpow_le_of (div_nonneg (by linarith) ha0.le) ?_ ((div_le_one (by linarith)).2 (by linarith)) hP hp hδ
      exact div_le_div₀ (by linarith) hξa (by linarith) haa
    have e2 : ((ξ + (1 - a)) / a) ^ p < 1 :=
      Real.rpow_lt_one (div_nonneg (by linarith) (by linarith)) ((div_lt_one (by linarith)).2 (by linarith)) hp0
    have g2 : 0 < 2 * (2 * a - 1) := by linarith
    have g4 : 0 < 1 - ((ξ + (1 - a)) / a) ^ p := by linarith
    have hδ1 : 0 ≤ 1 - δ := by
      by_contra hn
      have : 2 * (2 * a₁ - 1) * (1 - δ) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
      have : 0 ≤ c * (((k : ℝ) - 2) * (1 - a₁)) := mul_nonneg hc (mul_nonneg hk2 (by linarith))
      linarith
    have e : c * θ₂ k p a ξ = c * (((k : ℝ) - 2) * (1 - a)) / (2 * (2 * a - 1) * (1 - ((ξ + (1 - a)) / a) ^ p)) := by
      rw [θ₂]; field_simp
    rw [e, div_le_one (mul_pos g2 g4)]
    calc c * (((k : ℝ) - 2) * (1 - a)) ≤ c * (((k : ℝ) - 2) * (1 - a₁)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hk2) hc
      _ ≤ 2 * (2 * a₁ - 1) * (1 - δ) := t2
      _ ≤ 2 * (2 * a - 1) * (1 - ((ξ + (1 - a)) / a) ^ p) := by
          apply mul_le_mul <;> linarith
  · rw [θ₃]
    split_ifs with ho
    · have g1 : ((1 - a) / a) ^ (k - 1) ≤ ((1 - a₁) / a₁) ^ (k - 1) :=
        pow_le_pow_left₀ (div_nonneg (by linarith) ha0.le) (div_le_div₀ (by linarith) (by linarith) (by linarith) haa) _
      have g2 : (0 : ℝ) < a₁ ^ (k - 1) := pow_pos (by linarith) _
      calc c * (k * ((1 - a) / a) ^ (k - 1)) ≤ c * (k * ((1 - a₁) / a₁) ^ (k - 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g1 (Nat.cast_nonneg k)) hc
        _ = c * (k * (1 - a₁) ^ (k - 1)) / a₁ ^ (k - 1) := by rw [div_pow]; ring
        _ ≤ 1 := (div_le_one g2).2 (t3 ho)
    · simp

theorem kappa_le (hk : 3 ≤ k) {p a ξ κ' : ℝ} (hp : 0 < p) (ha1 : a < 1) (h1 : 1 - a < ξ) (h2 : ξ < 2 * a - 1)
    (h0 : 0 ≤ κ') (h : (1 - κ') * θ k p a ξ ≤ 1) : κ k p a ξ ≤ κ' := by
  have hθ := theta_pos hk hp ha1 h1 h2
  refine max_le h0 ?_
  have := (le_div_iff₀ hθ).2 h
  linarith

/-! ## The conditions -/

/-- (A) for `a ≤ 1/2`. -/
theorem condA_half {P p a₀ M η a : ℝ} (ha₀ : 1 / 2 < a₀) (hP : 0 < P) (hp : P ≤ p) (ha : 0 < a) (ha2 : a ≤ 1 / 2)
    (hl : M * a₀ ^ p ≤ (1 - η) * (((k - 1).factorial : ℝ) * lam k p)) (h : (1 / 2 / a₀) ^ P ≤ M) : CondA k p η a := by
  have hf := fact_pos k
  have ha₀' : 0 < a₀ := by linarith
  have h1 : (a / a₀) ^ p ≤ M :=
    rpow_le_of (by positivity) (div_le_div_of_nonneg_right ha2 ha₀'.le) ((div_le_one ha₀').2 ha₀.le) hP hp h
  rw [Real.div_rpow ha.le ha₀'.le, div_le_iff₀ (by positivity)] at h1
  rw [CondA, ← mul_le_mul_iff_right₀ hf, U_low ha2]
  nlinarith

/-- One box: `w` is a lower bound for the weight of the smaller power. -/
theorem box_core (hk : 3 ≤ k) {P p a₀ M η a₁ a₂ a α β κ' κ₀ : ℝ} (ha₁ : 1 / 2 ≤ a₁) (h1 : a₁ ≤ a) (h2 : a ≤ a₂) (h3 : a₂ ≤ a₀) (ha₀ : a₀ < 1)
    (hP : 0 < P) (hp : P ≤ p) (hα : (a₂ / a₀) ^ P ≤ α) (hβ : ((1 - a₁) / a₀) ^ P ≤ β) (h0 : 0 ≤ κ₀) (hκ : κ₀ ≤ κ') (hκ1 : κ' ≤ 1)
    (hl : M * a₀ ^ p ≤ (1 - η) * (((k - 1).factorial : ℝ) * lam k p))
    (h : (1 - ((1 - κ') * sP k a₁ + κ' * a₁ ^ (k - 1))) * α + ((1 - κ') * sP k a₁ + κ' * a₁ ^ (k - 1)) * β ≤ M) :
    (1 - κ₀) * F k p a + κ₀ * U k p a ≤ (1 - η) * lam k p := by
  have hf := fact_pos k
  have ha₀' : 0 < a₀ := by linarith
  have ha : 0 < a := by linarith
  have hp0 : 0 < p := by linarith
  have hF := F_le_sP (k := k) (by omega) hp0 (by linarith : a ≤ 1)
  have hU := U_high (k := k) (p := p) (by linarith : 1 / 2 ≤ a)
  set c := a₀ ^ p with hc
  have hcpos : 0 < c := by positivity
  set x := (a / a₀) ^ p with hx
  set y := ((1 - a) / a₀) ^ p with hy
  have ex : a ^ p = x * c := by rw [hx, hc, ← Real.mul_rpow (by positivity) ha₀'.le, div_mul_cancel₀ _ ha₀'.ne']
  have ey : (1 - a) ^ p = y * c := by
    rw [hy, hc, ← Real.mul_rpow (div_nonneg (by linarith) ha₀'.le) ha₀'.le, div_mul_cancel₀ _ ha₀'.ne']
  have hxα : x ≤ α := rpow_le_of (by positivity) (div_le_div_of_nonneg_right h2 ha₀'.le) ((div_le_one ha₀').2 h3) hP hp hα
  have hyβ : y ≤ β :=
    rpow_le_of (div_nonneg (by linarith) ha₀'.le) (div_le_div_of_nonneg_right (by linarith) ha₀'.le) ((div_le_one ha₀').2 (by linarith)) hP hp hβ
  have hyx : y ≤ x := Real.rpow_le_rpow (div_nonneg (by linarith) ha₀'.le) (div_le_div_of_nonneg_right (by linarith) ha₀'.le) hp0.le
  rw [ex, ey] at hF hU
  set s := sP k a
  set s₁ := sP k a₁
  set t := a ^ (k - 1)
  set t₁ := a₁ ^ (k - 1)
  have hs : s₁ ≤ s := sP_mono ha₁ h1
  have hs1 : s₁ ≤ 1 := sP_le_one ha₁ (by linarith)
  have ht : t₁ ≤ t := pow_le_pow_left₀ (by linarith) h1 _
  have ht1 : t₁ ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have ht0 : 0 ≤ t₁ := pow_nonneg (by linarith) _
  have hts : t₁ ≤ s₁ := pow_le_sP ha₁
  set w₁ := (1 - κ') * s₁ + κ' * t₁
  set w := (1 - κ₀) * s + κ₀ * t
  have hw : w₁ ≤ w := by
    have e1 : (κ' - κ₀) * (s₁ - t₁) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    have e2 : (1 - κ₀) * (s - s₁) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    have e3 : κ₀ * (t - t₁) ≥ 0 := mul_nonneg h0 (by linarith)
    simp only [w₁, w]; nlinarith
  have hw0 : 0 ≤ w₁ := add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) ht0)
  have hw1 : w₁ ≤ 1 := by
    have e1 := mul_le_mul_of_nonneg_left hs1 (by linarith : 0 ≤ 1 - κ')
    have e2 := mul_le_mul_of_nonneg_left ht1 (by linarith : 0 ≤ κ')
    simp only [w₁]; linarith
  have key : (1 - w) * x + w * y ≤ M := by
    have e1 := mul_nonneg (sub_nonneg.2 hw) (sub_nonneg.2 hyx)
    have e2 := mul_le_mul_of_nonneg_left hxα (by linarith : 0 ≤ 1 - w₁)
    have e3 := mul_le_mul_of_nonneg_left hyβ hw0
    nlinarith
  rw [← mul_le_mul_iff_right₀ hf]
  have e1 := mul_le_mul_of_nonneg_left hF (by linarith : 0 ≤ 1 - κ₀)
  have e2 := mul_le_mul_of_nonneg_right key hcpos.le
  calc ((k - 1).factorial : ℝ) * ((1 - κ₀) * F k p a + κ₀ * U k p a)
      = (1 - κ₀) * (((k - 1).factorial : ℝ) * F k p a) + κ₀ * (((k - 1).factorial : ℝ) * U k p a) := by ring
    _ ≤ (1 - κ₀) * ((1 - s) * (x * c) + s * (y * c)) + κ₀ * (t * (y * c) + (1 - t) * (x * c)) := by rw [hU]; linarith
    _ = ((1 - w) * x + w * y) * c := by simp only [w]; ring
    _ ≤ M * c := e2
    _ ≤ _ := hl
    _ = _ := by ring

end Powers.AdmPart
