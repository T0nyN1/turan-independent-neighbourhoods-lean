import Powers.Defs

/-!
# The unique maximiser of `F_{4,p}` on `[1/2, 1]`

With `x = (1 - a) / a` the derivative of `6 F_p` is `- a ^ (p + 2) E(x)`, `E(x) = A(x) + x ^ (p - 1) K(x)`,
`A(x) = 3 - 3 (p + 2) x + 3 x² - p x³` and `K(x) = p - 3 x + 3 (p + 2) x² - 3 x³ > 0` on `(0, 1]`.
The proof is shorter than in the paper (no power series of hyperbolic sines): for `q(x) = E(x) / (x ^ (p - 1) K(x))` we have
`q'(x) = - p x ^ (3 - p) c(t) / K(x)²` with `t = (1 - x)² / x` and
`c(t) = 3 (p - 1) t³ - 3 (p - 5) (p - 1) t² - 12 (p² - 4 p - 1) t - 16 p (p - 1)`.
The coefficients of the cubic `c` change sign exactly once, so `q` first decreases and then increases to `q(1) = 0`.
-/

namespace Powers.Sz

open Set Filter Topology

/-- `A(x)` -/
def pA (p x : ℝ) : ℝ := 3 - 3 * (p + 2) * x + 3 * x ^ 2 - p * x ^ 3

/-- `K(x)` -/
def pK (p x : ℝ) : ℝ := p - 3 * x + 3 * (p + 2) * x ^ 2 - 3 * x ^ 3

/-- `x³ c((1 - x)² / x)` -/
def pN (p x : ℝ) : ℝ :=
  3 * (p - 1) * (1 - x) ^ 6 - 3 * (p - 5) * (p - 1) * (1 - x) ^ 4 * x - 12 * (p ^ 2 - 4 * p - 1) * (1 - x) ^ 2 * x ^ 2 - 16 * p * (p - 1) * x ^ 3

/-- `q(x)` -/
noncomputable def qf (p x : ℝ) : ℝ := 1 + pA p x * x ^ (1 - p) / pK p x

lemma pK_ge {p : ℝ} (hp : 1 ≤ p) (x : ℝ) : pK 1 x ≤ pK p x := by
  unfold pK
  nlinarith [mul_nonneg (sub_nonneg.2 hp) (sq_nonneg x)]

lemma pK_one_pos {x : ℝ} (hx1 : x ≤ 1) : 0 < pK 1 x := by
  unfold pK
  have : 0 ≤ x ^ 2 * (1 - x) := mul_nonneg (sq_nonneg x) (by linarith)
  nlinarith [sq_nonneg (4 * x - 1)]

lemma pK_pos {p x : ℝ} (hp : 1 ≤ p) (hx1 : x ≤ 1) : 0 < pK p x := (pK_one_pos hx1).trans_le (pK_ge hp x)

lemma qf_hasDerivAt {p x : ℝ} (hp : 1 ≤ p) (hx : 0 < x) (hx1 : x ≤ 1) :
    HasDerivAt (qf p) (-(x ^ (-p) * (p * pN p x) / pK p x ^ 2)) x := by
  have hK := (pK_pos hp hx1).ne'
  have hid := hasDerivAt_id' x
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
  have dA : HasDerivAt (pA p) (-(3 * (p + 2)) + 6 * x - 3 * p * x ^ 2) x := by
    refine ((((hid.const_mul (3 * (p + 2))).const_sub 3).add (h2.const_mul 3)).sub (h3.const_mul p)).congr_deriv ?_
    ring
  have dK : HasDerivAt (pK p) (-3 + 6 * (p + 2) * x - 9 * x ^ 2) x := by
    refine ((((hid.const_mul 3).const_sub p).add (h2.const_mul (3 * (p + 2)))).sub (h3.const_mul 3)).congr_deriv ?_
    ring
  have dr : HasDerivAt (fun x : ℝ => x ^ (1 - p)) ((1 - p) * x ^ (-p)) x := by
    refine (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).congr_deriv ?_
    ring_nf
  have e : x ^ (1 - p) = x ^ (-p) * x := by rw [← Real.rpow_add_one hx.ne']; ring_nf
  refine (((dA.mul dr).div dK hK).const_add 1).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [e, neg_div', div_left_inj₀ (pow_ne_zero 2 hK)]
  unfold pA pK pN
  ring

/-- The cubic has only one positive zero. -/
lemma pN_sign {p x₁ : ℝ} (hp : 1 < p) (h0 : 0 < x₁) (h1 : x₁ < 1) (hz : pN p x₁ = 0) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    (x < x₁ → 0 < pN p x) ∧ (x₁ < x → pN p x < 0) := by
  set c : ℝ → ℝ := fun t => 3 * (p - 1) * t ^ 3 - 3 * (p - 5) * (p - 1) * t ^ 2 - 12 * (p ^ 2 - 4 * p - 1) * t - 16 * p * (p - 1) with hc
  have hN : ∀ x : ℝ, 0 < x → pN p x = x ^ 3 * c ((1 - x) ^ 2 / x) := by
    intro x hx
    simp only [hc, pN]
    field_simp
  have ht : ∀ x : ℝ, 0 < x → x < 1 → 0 < (1 - x) ^ 2 / x := fun x hx hx1 => div_pos (pow_pos (by linarith) 2) hx
  have hanti : ∀ x y : ℝ, 0 < x → x < y → y < 1 → (1 - y) ^ 2 / y < (1 - x) ^ 2 / x := by
    intro x y hx hxy hy
    rw [div_lt_div_iff₀ (by linarith) hx]
    nlinarith [mul_pos (sub_pos.2 hxy) (by nlinarith [mul_pos hx (hx.trans hxy)] : 0 < 1 - x * y)]
  have hcz : c ((1 - x₁) ^ 2 / x₁) = 0 := by
    rw [hN x₁ h0] at hz
    exact (mul_eq_zero.1 hz).resolve_left (pow_pos h0 3).ne'
  have hp1 : 0 < p - 1 := by linarith
  -- comparison of two arguments
  have key : ∀ s t : ℝ, 0 < s → s < t → (c s = 0 → 0 < c t) ∧ (c t = 0 → c s < 0) := by
    intro s t hs hst
    have ht0 : 0 < t := hs.trans hst
    have hd : 0 < t - s := by linarith
    have hpp : 0 < p * (p - 1) := mul_pos (by linarith) hp1
    rcases le_or_gt p 5 with h5 | h5
    · have hq : 0 ≤ (5 - p) * (p - 1) := mul_nonneg (by linarith) hp1.le
      have e : c t * s - c s * t =
          (t - s) * (3 * (p - 1) * (s * t * (s + t)) + 3 * ((5 - p) * (p - 1)) * (s * t) + 16 * (p * (p - 1))) := by
        simp only [hc]; ring
      have hpos : 0 < (t - s) * (3 * (p - 1) * (s * t * (s + t)) + 3 * ((5 - p) * (p - 1)) * (s * t) + 16 * (p * (p - 1))) := by
        refine mul_pos hd ?_
        have a1 : 0 < 3 * (p - 1) * (s * t * (s + t)) := by positivity
        have a2 : 0 ≤ 3 * ((5 - p) * (p - 1)) * (s * t) := by positivity
        have a3 : 0 < 16 * (p * (p - 1)) := by positivity
        linarith
      rw [← e] at hpos
      constructor
      · intro h
        rw [h, zero_mul, sub_zero] at hpos
        exact (pos_iff_pos_of_mul_pos hpos).2 hs
      · intro h
        rw [h, zero_mul, zero_sub] at hpos
        by_contra hcc
        nlinarith [mul_nonneg (not_lt.1 hcc) ht0.le]
    · -- all lower coefficients are negative
      have hq1 : 0 < (p - 5) * (p - 1) := mul_pos (by linarith) hp1
      have hq2 : 0 < p ^ 2 - 4 * p - 1 := by nlinarith
      have e : c t * s ^ 3 - c s * t ^ 3 =
          (t - s) * (3 * ((p - 5) * (p - 1)) * (s ^ 2 * t ^ 2) + 12 * (p ^ 2 - 4 * p - 1) * (s * t * (s + t)) +
            16 * (p * (p - 1)) * (s ^ 2 + s * t + t ^ 2)) := by
        simp only [hc]; ring
      have hpos : 0 < (t - s) * (3 * ((p - 5) * (p - 1)) * (s ^ 2 * t ^ 2) + 12 * (p ^ 2 - 4 * p - 1) * (s * t * (s + t)) +
            16 * (p * (p - 1)) * (s ^ 2 + s * t + t ^ 2)) := mul_pos hd (by positivity)
      rw [← e] at hpos
      constructor
      · intro h
        rw [h, zero_mul, sub_zero] at hpos
        exact (pos_iff_pos_of_mul_pos hpos).2 (by positivity)
      · intro h
        rw [h, zero_mul, zero_sub] at hpos
        by_contra hcc
        nlinarith [mul_nonneg (not_lt.1 hcc) (pow_pos ht0 3).le]
  constructor
  · intro h
    rw [hN x hx]
    exact mul_pos (pow_pos hx 3) ((key _ _ (ht x₁ h0 h1) (hanti x x₁ hx h h1)).1 hcz)
  · intro h
    rw [hN x hx]
    exact mul_neg_of_pos_of_neg (pow_pos hx 3) ((key _ _ (ht x hx hx1) (hanti x₁ x h0 h hx1)).2 hcz)

/-- The zero of the cubic. -/
lemma exists_cubic {p : ℝ} (hp : 1 < p) : ∃ x₁, 0 < x₁ ∧ x₁ < 1 ∧ pN p x₁ = 0 := by
  have hpp : 0 < p * (p - 1) := mul_pos (by linarith) (by linarith)
  have hc : ContinuousOn (pN p) (Icc 0 1) := by
    have : Continuous (pN p) := by unfold pN; fun_prop
    exact this.continuousOn
  have e0 : pN p 0 = 3 * (p - 1) := by unfold pN; ring
  have e1 : pN p 1 = -(16 * (p * (p - 1))) := by unfold pN; ring
  have hmem : (0 : ℝ) ∈ Icc (pN p 1) (pN p 0) := by
    rw [e0, e1]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨x, hx, hz⟩ := intermediate_value_Icc' zero_le_one hc hmem
  refine ⟨x, lt_of_le_of_ne hx.1 fun h => ?_, lt_of_le_of_ne hx.2 fun h => ?_, hz⟩
  · rw [← h, e0] at hz; linarith
  · rw [h, e1] at hz; linarith

/-- The zero of `E`. -/
lemma exists_zero {p : ℝ} (hp : 1 < p) :
    ∃ x, 0 < x ∧ x < 1 ∧ qf p x = 0 ∧ deriv (qf p) x < 0 ∧ (∀ y, 0 < y → y < x → 0 < qf p y) ∧ ∀ y, x < y → y < 1 → qf p y < 0 := by
  have hp1 : 0 < p - 1 := by linarith
  have hpp : 0 < p * (p - 1) := mul_pos (by linarith) hp1
  obtain ⟨x₁, h0, h1, hz⟩ := exists_cubic hp
  have hder : ∀ x, 0 < x → x ≤ 1 → HasDerivAt (qf p) (-(x ^ (-p) * (p * pN p x) / pK p x ^ 2)) x := fun x => qf_hasDerivAt hp.le
  have hfac : ∀ x, 0 < x → x ≤ 1 → 0 < x ^ (-p) * p / pK p x ^ 2 := fun x hx hx1 =>
    div_pos (mul_pos (Real.rpow_pos_of_pos hx _) (by linarith)) (pow_pos (pK_pos hp.le hx1) 2)
  have hform : ∀ x, -(x ^ (-p) * (p * pN p x) / pK p x ^ 2) = -(x ^ (-p) * p / pK p x ^ 2 * pN p x) := fun x => by ring
  have hdneg : ∀ x, 0 < x → x < x₁ → deriv (qf p) x < 0 := by
    intro x hx hxx
    rw [(hder x hx (hxx.trans h1).le).deriv, hform]
    exact neg_neg_of_pos (mul_pos (hfac x hx (hxx.trans h1).le) ((pN_sign hp h0 h1 hz hx (hxx.trans h1)).1 hxx))
  have hanti : StrictAntiOn (qf p) (Ioc 0 x₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
      (fun x hx => (hder x hx.1 (hx.2.trans h1.le)).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ioc] at hx
    exact hdneg x hx.1 hx.2
  have hmono : StrictMonoOn (qf p) (Icc x₁ 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx => (hder x (h0.trans_le hx.1) hx.2).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    have hx0 := h0.trans hx.1
    rw [(hder x hx0 hx.2.le).deriv, hform]
    exact neg_pos_of_neg (mul_neg_of_pos_of_neg (hfac x hx0 hx.2.le) ((pN_sign hp h0 h1 hz hx0 hx.2).2 hx.1))
  have hq1 : qf p 1 = 0 := by
    unfold qf pA pK
    rw [Real.one_rpow]
    have : p - 3 * 1 + 3 * (p + 2) * 1 ^ 2 - 3 * 1 ^ 3 = 4 * p := by ring
    rw [this]
    have : (4 : ℝ) * p ≠ 0 := by positivity
    field_simp
    ring
  have hneg : ∀ y, x₁ ≤ y → y < 1 → qf p y < 0 := fun y hy hy1 => by
    rw [← hq1]; exact hmono ⟨hy, hy1.le⟩ ⟨h1.le, le_rfl⟩ hy1
  -- a point with a positive value
  set x₀ : ℝ := 1 / (p + 3) with hx₀
  have h00 : 0 < x₀ := by positivity
  have h01 : x₀ * (p + 3) = 1 := by rw [hx₀]; field_simp
  have h02 : x₀ < 1 := by rw [hx₀, div_lt_one (by linarith)]; linarith
  have hpos : 0 < qf p x₀ := by
    have hA : 0 ≤ pA p x₀ := by
      have e : pA p x₀ = x₀ * (3 + 3 * x₀ - p * x₀ ^ 2) := by
        unfold pA
        linear_combination (-3 : ℝ) * h01
      rw [e]
      refine mul_nonneg h00.le ?_
      nlinarith [mul_nonneg h00.le h00.le]
    unfold qf
    have := div_nonneg (mul_nonneg hA (Real.rpow_nonneg h00.le (1 - p))) (pK_pos hp.le h02.le).le
    linarith
  have hx₀₁ : x₀ < x₁ := by
    by_contra h
    exact absurd hpos (not_lt.2 (hneg x₀ (not_lt.1 h) h02).le)
  have hc : ContinuousOn (qf p) (Icc x₀ x₁) :=
    fun x hx => (hder x (h00.trans_le hx.1) (hx.2.trans h1.le)).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hx₀₁.le hc ⟨(hneg x₁ le_rfl h1).le, hpos.le⟩
  have hxp : 0 < x := h00.trans_le hx.1
  have hx2 : x < x₁ := lt_of_le_of_ne hx.2 fun h => by rw [h] at hx0; exact (hneg x₁ le_rfl h1).ne hx0
  refine ⟨x, hxp, hx2.trans h1, hx0, hdneg x hxp hx2, fun y hy hyx => ?_, fun y hxy hy => ?_⟩
  · rw [← hx0]; exact hanti ⟨hy, (hyx.trans hx2).le⟩ ⟨hxp, hx2.le⟩ hyx
  · rcases le_or_gt y x₁ with h | h
    · rw [← hx0]; exact hanti ⟨hxp, hx2.le⟩ ⟨hxp.trans hxy, h⟩ hxy
    · exact hneg y h.le hy

/-! ## The function `F` -/

/-- `6 F_p(a)` -/
noncomputable def G (p a : ℝ) : ℝ :=
  a ^ 3 * (1 - a) ^ p + 3 * a ^ 2 * (1 - a) * a ^ p + 3 * a * (1 - a) ^ 2 * (1 - a) ^ p + (1 - a) ^ 3 * a ^ p

lemma F_eq_G (p a : ℝ) : F 4 p a = G p a / 6 := by
  unfold F G
  simp [Finset.sum_range_succ, g, Nat.factorial]
  norm_num [Nat.odd_iff]
  ring

lemma F_eq_G' (p : ℝ) : F 4 p = fun a => G p a / 6 := funext (F_eq_G p)

/-- The derivative of `6 F_p`. -/
noncomputable def Fd (p a : ℝ) : ℝ :=
  3 * a ^ 2 * (1 - a) ^ p - p * a ^ 3 * (1 - a) ^ (p - 1) + (6 * a * (1 - a) - 3 * a ^ 2) * a ^ p + 3 * p * a ^ 2 * (1 - a) * a ^ (p - 1) +
    (3 * (1 - a) ^ 2 - 6 * a * (1 - a)) * (1 - a) ^ p - 3 * p * a * (1 - a) ^ 2 * (1 - a) ^ (p - 1) -
    3 * (1 - a) ^ 2 * a ^ p + p * (1 - a) ^ 3 * a ^ (p - 1)

lemma G_hasDerivAt {p a : ℝ} (h0 : 0 < a) (h1 : a < 1) : HasDerivAt (G p) (Fd p a) a := by
  have hb : 0 < 1 - a := by linarith
  have hid := hasDerivAt_id' a
  have hv : HasDerivAt (fun a : ℝ => 1 - a) (-1) a := by simpa using hid.const_sub 1
  have d1 : HasDerivAt (fun a : ℝ => (1 - a) ^ p) (-1 * p * (1 - a) ^ (p - 1)) a := hv.rpow_const (Or.inl hb.ne')
  have d2 : HasDerivAt (fun a : ℝ => a ^ p) (p * a ^ (p - 1)) a := Real.hasDerivAt_rpow_const (Or.inl h0.ne')
  have a2 : HasDerivAt (fun a : ℝ => a ^ 2) (2 * a) a := by simpa using hasDerivAt_pow 2 a
  have a3 : HasDerivAt (fun a : ℝ => a ^ 3) (3 * a ^ 2) a := by simpa using hasDerivAt_pow 3 a
  have v2 : HasDerivAt (fun a : ℝ => (1 - a) ^ 2) (2 * (1 - a) * (-1)) a := by simpa using hv.fun_pow 2
  have v3 : HasDerivAt (fun a : ℝ => (1 - a) ^ 3) (3 * (1 - a) ^ 2 * (-1)) a := by simpa using hv.fun_pow 3
  refine ((((a3.mul d1).add (((a2.const_mul 3).mul hv).mul d2)).add (((hid.const_mul 3).mul v2).mul d1)).add (v3.mul d2)).congr_deriv ?_
  simp only [Pi.mul_apply]
  unfold Fd
  ring

lemma F_hasDerivAt {p a : ℝ} (h0 : 0 < a) (h1 : a < 1) : HasDerivAt (F 4 p) (Fd p a / 6) a := by
  rw [F_eq_G']
  exact (G_hasDerivAt h0 h1).div_const 6

/-- `x ^ (p - 1) K(x) q(x)` -/
noncomputable def Ef (p x : ℝ) : ℝ := pA p x + x ^ (p - 1) * pK p x

lemma Ef_eq {p x : ℝ} (hp : 1 ≤ p) (hx : 0 < x) (hx1 : x ≤ 1) : Ef p x = x ^ (p - 1) * pK p x * qf p x := by
  have hK := (pK_pos hp hx1).ne'
  have e : x ^ (p - 1) * x ^ (1 - p) = 1 := by
    rw [← Real.rpow_add hx]
    simp
  unfold Ef qf
  field_simp
  linear_combination (-pA p x) * e

lemma Fd_eq {p a : ℝ} (h0 : 0 < a) (h1 : a < 1) : Fd p a = -(a ^ (p + 2)) * Ef p ((1 - a) / a) := by
  have hb : 0 < 1 - a := by linarith
  have e1 : a ^ p = a ^ (p - 1) * a := by rw [← Real.rpow_add_one h0.ne']; ring_nf
  have e2 : (1 - a) ^ p = (1 - a) ^ (p - 1) * (1 - a) := by rw [← Real.rpow_add_one hb.ne']; ring_nf
  have e3 : a ^ (p + 2) = a ^ (p - 1) * a ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add h0]; congr 1; push_cast; ring
  have hp : a ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos h0 _).ne'
  unfold Ef Fd pA pK
  rw [e1, e2, e3, Real.div_rpow hb.le h0.le]
  field_simp
  ring

/-- The sign of `F_p'` and the second derivative. -/
lemma Fd_eq' {p a : ℝ} (hp : 1 ≤ p) (h0 : 1 / 2 ≤ a) (h1 : a < 1) :
    Fd p a = -(a ^ (p + 2) * (((1 - a) / a) ^ (p - 1) * pK p ((1 - a) / a))) * qf p ((1 - a) / a) := by
  have ha : 0 < a := by linarith
  rw [Fd_eq ha h1, Ef_eq hp (div_pos (by linarith) ha) (by rw [div_le_one ha]; linarith)]
  ring

lemma fac_pos {p a : ℝ} (hp : 1 ≤ p) (h0 : 1 / 2 ≤ a) (h1 : a < 1) :
    0 < a ^ (p + 2) * (((1 - a) / a) ^ (p - 1) * pK p ((1 - a) / a)) := by
  have ha : 0 < a := by linarith
  have hx : 0 < (1 - a) / a := div_pos (by linarith) ha
  exact mul_pos (Real.rpow_pos_of_pos ha _) (mul_pos (Real.rpow_pos_of_pos hx _) (pK_pos hp (by rw [div_le_one ha]; linarith)))

lemma ratio_deriv {a : ℝ} (h0 : 0 < a) : HasDerivAt (fun a : ℝ => (1 - a) / a) (-1 / a ^ 2) a := by
  refine (((hasDerivAt_id' a).const_sub 1).div (hasDerivAt_id' a) h0.ne').congr_deriv ?_
  simp; ring

lemma Fd_deriv_neg' {p a : ℝ} (hp : 1 ≤ p) (h0 : 1 / 2 < a) (h1 : a < 1) (hz : qf p ((1 - a) / a) = 0)
    (hd : deriv (qf p) ((1 - a) / a) < 0) : deriv (Fd p) a < 0 := by
  have ha : 0 < a := by linarith
  have hx : 0 < (1 - a) / a := div_pos (by linarith) ha
  have hx1 : (1 - a) / a ≤ 1 := by rw [div_le_one ha]; linarith
  have d1 := ratio_deriv ha
  have d2 : HasDerivAt (fun a : ℝ => qf p ((1 - a) / a)) (deriv (qf p) ((1 - a) / a) * (-1 / a ^ 2)) a :=
    HasDerivAt.comp (h := fun a : ℝ => (1 - a) / a) a (qf_hasDerivAt hp hx hx1).differentiableAt.hasDerivAt d1
  have d3 : DifferentiableAt ℝ (fun a : ℝ => -(a ^ (p + 2) * (((1 - a) / a) ^ (p - 1) * pK p ((1 - a) / a)))) a := by
    have r1 : DifferentiableAt ℝ (fun a : ℝ => a ^ (p + 2)) a := (Real.hasDerivAt_rpow_const (Or.inl ha.ne')).differentiableAt
    have r2 : DifferentiableAt ℝ (fun a : ℝ => ((1 - a) / a) ^ (p - 1)) a := (d1.rpow_const (Or.inl hx.ne')).differentiableAt
    have r3 : DifferentiableAt ℝ (fun a : ℝ => pK p ((1 - a) / a)) a := by
      have : Differentiable ℝ (pK p) := by unfold pK; fun_prop
      exact DifferentiableAt.comp (g := pK p) (f := fun a : ℝ => (1 - a) / a) a this.differentiableAt d1.differentiableAt
    exact (r1.mul (r2.mul r3)).neg
  have hF : HasDerivAt (Fd p) (-(a ^ (p + 2) * (((1 - a) / a) ^ (p - 1) * pK p ((1 - a) / a))) * (deriv (qf p) ((1 - a) / a) * (-1 / a ^ 2))) a := by
    refine ((d3.hasDerivAt.mul d2).congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [hz]; ring
    · filter_upwards [Ioo_mem_nhds h0 h1] with y hy
      exact Fd_eq' hp hy.1.le hy.2
  rw [hF.deriv]
  have h5 : 0 < deriv (qf p) ((1 - a) / a) * (-1 / a ^ 2) :=
    mul_pos_of_neg_of_neg hd (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have := mul_pos (fac_pos hp h0.le h1) h5
  linarith

/-- The zero of `F_p'`. -/
lemma exists_split {p : ℝ} (hp : 1 < p) :
    ∃ α, 1 / 2 < α ∧ α < 1 ∧ Fd p α = 0 ∧ deriv (Fd p) α < 0 ∧ (∀ a, 1 / 2 < a → a < α → 0 < Fd p a) ∧ ∀ a, α < a → a < 1 → Fd p a < 0 := by
  obtain ⟨x, h0, h1, h2, hd, h3, h4⟩ := exists_zero hp
  have hx1 : (1 - 1 / (1 + x)) / (1 / (1 + x)) = x := by field_simp; ring
  have hα : 1 / 2 < 1 / (1 + x) := by rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hα1 : 1 / (1 + x) < 1 := by rw [div_lt_one (by positivity)]; linarith
  refine ⟨1 / (1 + x), hα, hα1, ?_, ?_, fun a ha haα => ?_, fun a haα ha => ?_⟩
  · rw [Fd_eq' hp.le hα.le hα1, hx1, h2, mul_zero]
  · exact Fd_deriv_neg' hp.le hα hα1 (by rw [hx1, h2]) (by rw [hx1]; exact hd)
  · have ha0 : 0 < a := by linarith
    have ha1 := haα.trans hα1
    have hf := fac_pos hp.le ha.le ha1
    rw [lt_div_iff₀ (by positivity)] at haα
    rw [Fd_eq' hp.le ha.le ha1]
    have := h4 ((1 - a) / a) (by rw [lt_div_iff₀ ha0]; linarith) (by rw [div_lt_one ha0]; linarith)
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hf) this
  · have ha2 := hα.trans haα
    have ha0 : 0 < a := by linarith
    have hf := fac_pos hp.le ha2.le ha
    rw [div_lt_iff₀ (by positivity)] at haα
    rw [Fd_eq' hp.le ha2.le ha]
    have := h3 ((1 - a) / a) (div_pos (by linarith) ha0) (by rw [div_lt_iff₀ ha0]; linarith)
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hf) this

lemma G_continuous {p : ℝ} (hp : 0 ≤ p) : Continuous (G p) := by
  have h : Continuous fun t : ℝ => t ^ p := Real.continuous_rpow_const hp
  have h' : Continuous fun t : ℝ => (1 - t) ^ p := h.comp (continuous_const.sub continuous_id)
  unfold G
  fun_prop

/-- The zero of `F_p'` in `(1/2, 1)` is the unique maximiser. -/
lemma G_lt_of_zero {p α : ℝ} (hp : 1 < p) (hα : 1 / 2 < α) (hα1 : α < 1) (h1 : ∀ a, 1 / 2 < a → a < α → 0 < Fd p a)
    (h2 : ∀ a, α < a → a < 1 → Fd p a < 0) {a : ℝ} (ha : a ∈ Icc (1 / 2 : ℝ) 1) (hne : a ≠ α) : G p a < G p α := by
  have hc := G_continuous (p := p) (by linarith)
  have up : StrictMonoOn (G p) (Icc (1 / 2) α) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(G_hasDerivAt (by linarith [hx.1]) (hx.2.trans hα1)).deriv]
    exact h1 x hx.1 hx.2
  have down : StrictAntiOn (G p) (Icc α 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(G_hasDerivAt (by linarith [hx.1]) hx.2).deriv]
    exact h2 x hx.1 hx.2
  rcases lt_or_gt_of_ne hne with h'' | h''
  · exact up ⟨ha.1, h''.le⟩ ⟨hα.le, le_rfl⟩ h''
  · exact down ⟨le_rfl, hα1.le⟩ ⟨h''.le, ha.2⟩ h''

/-- What `IsSplit` says about `α p`. -/
lemma spec {α : ℝ → ℝ} (h : IsSplit α) {p : ℝ} (hp : 1 < p) :
    1 / 2 < α p ∧ α p < 1 ∧ Fd p (α p) = 0 ∧ deriv (Fd p) (α p) < 0 ∧ (∀ a, 1 / 2 < a → a < α p → 0 < Fd p a) ∧
      ∀ a, α p < a → a < 1 → Fd p a < 0 := by
  obtain ⟨β, h1, h2, h3, hd, h4, h5⟩ := exists_split hp
  have : α p = β := by
    by_contra hne
    have := (h p hp.le).2 β ⟨h1.le, h2.le⟩
    rw [F_eq_G, F_eq_G] at this
    linarith [G_lt_of_zero hp h1 h2 h4 h5 (h p hp.le).1 hne]
  rw [this]
  exact ⟨h1, h2, h3, hd, h4, h5⟩

lemma eq_of_zero {α : ℝ → ℝ} (h : IsSplit α) {p a : ℝ} (hp : 1 < p) (h0 : 1 / 2 < a) (h1 : a < 1)
    (hz : Fd p a = 0) : a = α p := by
  obtain ⟨_, _, _, _, h4, h5⟩ := spec h hp
  rcases lt_trichotomy a (α p) with h' | h' | h'
  · exact absurd hz (h4 a h0 h').ne'
  · exact h'
  · exact absurd hz (h5 a h' h1).ne

end Powers.Sz
