import PowersFive.Defs
import Powers.Sizes.Mono

/-!
# The unique maximiser of `F_{5,p}` on `[0, 1]`

As in Lemma A.1 of paper I: with `x = (1 - a) / a` the derivative of `24 F_p` is `- a ^ (p + 3) Ψ(x)`, `Ψ = 4 Ψ₁ + x ^ (p - 1) Ψ₂`,
`Ψ(x) / x` is strictly decreasing on `(0, 1/2]` and `Ψ < 0` on `(1/2, 1]`.
-/

namespace PowersFive.Sz

open Set Filter Topology Powers

/-- `Ψ₁` -/
def pA (p x : ℝ) : ℝ := 1 - (p + 3) * x + 3 * x ^ 2 - (p + 1) * x ^ 3

/-- `Ψ₂` -/
def pK (p x : ℝ) : ℝ := p - 4 * x + 6 * (p + 2) * x ^ 2 - 12 * x ^ 3

/-- `Ψ` -/
noncomputable def Psi (p x : ℝ) : ℝ := 4 * pA p x + x ^ (p - 1) * pK p x

/-- `Ψ(x) / x` -/
noncomputable def Tf (p x : ℝ) : ℝ := 4 * pA p x / x + x ^ (p - 2) * pK p x

lemma pK_pos {p x : ℝ} (hp : 1 ≤ p) (h1 : x ≤ 1) : 0 < pK p x := by
  unfold pK
  nlinarith [mul_nonneg (sub_nonneg.2 hp) (sq_nonneg x), mul_nonneg (sq_nonneg x) (sub_nonneg.2 h1), sq_nonneg (3 * x - 1)]

lemma Psi_eq_Tf {p x : ℝ} (hx : 0 < x) : Psi p x = x * Tf p x := by
  have e : x ^ (p - 1) = x ^ (p - 2) * x := by rw [← Real.rpow_add_one hx.ne']; ring_nf
  unfold Psi Tf
  rw [e]
  field_simp

/-- `B` as a function of `y = 2 x` -/
def cB (p y : ℝ) : ℝ := 4 - 3 * y ^ 2 + (p + 1) * y ^ 3

/-- `C` as a function of `y = 2 x` -/
noncomputable def cC (p y : ℝ) : ℝ := p * (p - 2) - 2 * (p - 1) * y + 3 / 2 * p * (p + 2) * y ^ 2 - 3 / 2 * (p + 1) * y ^ 3

lemma Tf_hasDerivAt {p x : ℝ} (hx : 0 < x) :
    HasDerivAt (Tf p) ((-cB p (2 * x) + x ^ (p - 1) * cC p (2 * x)) / x ^ 2) x := by
  have hid := hasDerivAt_id' x
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
  have dA : HasDerivAt (pA p) (-(p + 3) + 6 * x - 3 * (p + 1) * x ^ 2) x := by
    refine ((((hid.const_mul (p + 3)).const_sub 1).add (h2.const_mul 3)).sub (h3.const_mul (p + 1))).congr_deriv ?_
    ring
  have dK : HasDerivAt (pK p) (-4 + 12 * (p + 2) * x - 36 * x ^ 2) x := by
    refine ((((hid.const_mul 4).const_sub p).add (h2.const_mul (6 * (p + 2)))).sub (h3.const_mul 12)).congr_deriv ?_
    ring
  have dr : HasDerivAt (fun x : ℝ => x ^ (p - 2)) ((p - 2) * x ^ (p - 2 - 1)) x := Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have e1 : x ^ (p - 1) = x ^ (p - 3) * x ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_add hx]; congr 1; push_cast; ring
  have e2 : x ^ (p - 2) = x ^ (p - 3) * x := by rw [← Real.rpow_add_one hx.ne']; ring_nf
  have e3 : p - 2 - 1 = p - 3 := by ring
  refine (((dA.const_mul 4).div hid hx.ne').add (dr.mul dK)).congr_deriv ?_
  rw [e1, e2, e3]
  unfold pA pK cB cC
  field_simp
  ring

lemma two_rpow_ge {r : ℝ} (hr : 0 ≤ r) : 1 + 2 * r / 3 + 2 * r ^ 2 / 9 + 4 * r ^ 3 / 81 ≤ (2 : ℝ) ^ r := by
  have h1 : (2 / 3 : ℝ) * r ≤ Real.log 2 * r := mul_le_mul_of_nonneg_right (by linarith [Real.log_two_gt_d9]) hr
  have h2 := Real.sum_le_exp_of_nonneg (x := 2 / 3 * r) (by positivity) 4
  rw [Real.rpow_def_of_pos two_pos]
  refine le_trans (le_of_eq ?_) (h2.trans (Real.exp_le_exp.2 h1))
  simp [Finset.sum_range_succ, Nat.factorial]
  ring

lemma cB_pos {p y : ℝ} (hp : 1 ≤ p) (h0 : 0 ≤ y) (h1 : y ≤ 1) : 0 < cB p y := by
  unfold cB
  nlinarith [mul_nonneg (by linarith : 0 ≤ p + 1) (pow_nonneg h0 3), mul_nonneg h0 (sub_nonneg.2 h1)]

/-- The polynomial inequality of the paper, with its coefficients in the Bernstein basis. -/
lemma cC_lt {p y : ℝ} (hp : 1 ≤ p) (h0 : 0 ≤ y) (h1 : y ≤ 1) : cC p y < (2 : ℝ) ^ (p - 1) * cB p y := by
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by ring⟩
  have hr : 0 ≤ r := by linarith
  rw [add_sub_cancel_right]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right (two_rpow_ge hr) (cB_pos hp h0 h1).le)
  have k0 : 0 < 5 + 8 * r / 3 - r ^ 2 / 9 + 16 * r ^ 3 / 81 := by
    nlinarith [mul_nonneg hr (sq_nonneg (r - 1 / 4)), sq_nonneg r]
  have k1 : 0 < 5 + 10 * r / 3 - r ^ 2 / 9 + 16 * r ^ 3 / 81 := by linarith
  have k2 : 0 < 5 / 2 + r * (4 / 3 - 5 * r / 6 + 4 * r ^ 2 / 27) := by
    have : 0 ≤ 4 / 3 - 5 * r / 6 + 4 * r ^ 2 / 27 := by nlinarith [sq_nonneg (r - 45 / 16)]
    have := mul_nonneg hr this
    linarith
  have k3 : 0 < 5 / 2 + r / 2 - 7 * r ^ 2 / 6 + 10 * r ^ 3 / 27 + 4 * r ^ 4 / 81 := by
    have : 0 ≤ (r - 21 / 10) ^ 2 * (r + 21 / 20) := by positivity
    have h4 : 0 ≤ r ^ 4 := by positivity
    nlinarith
  have h1' : 0 ≤ 1 - y := by linarith
  have e : (1 + 2 * r / 3 + 2 * r ^ 2 / 9 + 4 * r ^ 3 / 81) * cB (r + 1) y - cC (r + 1) y =
      (5 + 8 * r / 3 - r ^ 2 / 9 + 16 * r ^ 3 / 81) * (1 - y) ^ 3 + (5 + 10 * r / 3 - r ^ 2 / 9 + 16 * r ^ 3 / 81) * (3 * y * (1 - y) ^ 2) +
        (5 / 2 + r * (4 / 3 - 5 * r / 6 + 4 * r ^ 2 / 27)) * (3 * y ^ 2 * (1 - y)) +
        (5 / 2 + r / 2 - 7 * r ^ 2 / 6 + 10 * r ^ 3 / 27 + 4 * r ^ 4 / 81) * y ^ 3 := by
    unfold cB cC
    ring
  rw [← sub_pos, e]
  rcases eq_or_lt_of_le h1 with h | h
  · subst h
    simpa using k3
  · have : 0 < 1 - y := by linarith
    positivity

lemma Tf_deriv_neg {p x : ℝ} (hp : 1 ≤ p) (h0 : 0 < x) (h1 : x ≤ 1 / 2) :
    (-cB p (2 * x) + x ^ (p - 1) * cC p (2 * x)) / x ^ 2 < 0 := by
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have hB := cB_pos (p := p) (y := 2 * x) hp (by linarith) (by linarith)
  have hC := cC_lt (p := p) (y := 2 * x) hp (by linarith) (by linarith)
  have hx : 0 < x ^ (p - 1) := Real.rpow_pos_of_pos h0 _
  have h2 : x ^ (p - 1) * (2 : ℝ) ^ (p - 1) ≤ 1 := by
    rw [← Real.mul_rpow h0.le (by norm_num)]
    exact Real.rpow_le_one (by linarith) (by linarith) (by linarith)
  have h3 : x ^ (p - 1) * cC p (2 * x) < x ^ (p - 1) * ((2 : ℝ) ^ (p - 1) * cB p (2 * x)) := mul_lt_mul_of_pos_left hC hx
  nlinarith

lemma Psi_alt (p x : ℝ) : Psi p x = (p + 4) * ((1 - x) ^ 4 - x ^ 4) - (1 - x ^ (p - 1)) * pK p x := by
  unfold Psi pA pK
  ring

lemma Psi_le {p x : ℝ} (hp : 1 ≤ p) (h0 : 0 < x) (h1 : x ≤ 1) : Psi p x ≤ (p + 4) * ((1 - x) ^ 4 - x ^ 4) := by
  rw [Psi_alt]
  have := mul_nonneg (sub_nonneg.2 (Real.rpow_le_one h0.le h1 (by linarith : 0 ≤ p - 1))) (pK_pos hp h1).le
  linarith

lemma Psi_half {p : ℝ} (hp : 1 ≤ p) : Psi p (1 / 2) ≤ 0 := (Psi_le hp (by norm_num) (by norm_num)).trans (by norm_num)

lemma Psi_neg {p x : ℝ} (hp : 1 ≤ p) (h0 : 1 / 2 < x) (h1 : x ≤ 1) : Psi p x < 0 := by
  refine (Psi_le hp (by linarith) h1).trans_lt ?_
  have e : (1 - x) ^ 4 - x ^ 4 = -((2 * x - 1) * ((1 - x) ^ 2 + x ^ 2)) := by ring
  rw [e]
  have : 0 < (2 * x - 1) * ((1 - x) ^ 2 + x ^ 2) := mul_pos (by linarith) (by positivity)
  nlinarith

/-- The zero of `Ψ`. -/
lemma exists_zero {p : ℝ} (hp : 1 ≤ p) :
    ∃ x, 0 < x ∧ x ≤ 1 / 2 ∧ Tf p x = 0 ∧ (∀ y, 0 < y → y < x → 0 < Psi p y) ∧ ∀ y, x < y → y ≤ 1 → Psi p y < 0 := by
  have hanti : StrictAntiOn (Tf p) (Ioc 0 (1 / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) (fun x hx => (Tf_hasDerivAt hx.1).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ioc] at hx
    rw [(Tf_hasDerivAt hx.1).deriv]
    exact Tf_deriv_neg hp hx.1 hx.2.le
  set x₀ : ℝ := 1 / (p + 3) with hx₀
  have h00 : 0 < x₀ := by positivity
  have h01 : x₀ * (p + 3) = 1 := by rw [hx₀]; field_simp
  have h02 : x₀ ≤ 1 / 4 := by rw [hx₀, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hpos : 0 < Psi p x₀ := by
    have e : pA p x₀ = x₀ ^ 2 * (3 - (p + 1) * x₀) := by
      unfold pA
      linear_combination (-1 : ℝ) * h01
    have : 0 < 3 - (p + 1) * x₀ := by nlinarith
    have h2 := mul_pos (Real.rpow_pos_of_pos h00 (p - 1)) (pK_pos hp (by linarith : x₀ ≤ 1))
    unfold Psi
    rw [e]
    positivity
  have h1 : 0 < Tf p x₀ := by
    rw [Psi_eq_Tf h00] at hpos
    exact (pos_iff_pos_of_mul_pos hpos).1 h00
  have h2 : Tf p (1 / 2) ≤ 0 := by
    have := Psi_half hp
    rw [Psi_eq_Tf (by norm_num)] at this
    linarith
  have hc : ContinuousOn (Tf p) (Icc x₀ (1 / 2)) := fun x hx => (Tf_hasDerivAt (h00.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' (by linarith) hc ⟨h2, h1.le⟩
  have hxp : 0 < x := h00.trans_le hx.1
  refine ⟨x, hxp, hx.2, hx0, fun y hy hyx => ?_, fun y hxy hy => ?_⟩
  · rw [Psi_eq_Tf hy]
    refine mul_pos hy ?_
    rw [← hx0]
    exact hanti ⟨hy, (hyx.trans_le hx.2).le⟩ ⟨hxp, hx.2⟩ hyx
  · rcases le_or_gt y (1 / 2) with h | h
    · rw [Psi_eq_Tf (hxp.trans hxy)]
      refine mul_neg_of_pos_of_neg (hxp.trans hxy) ?_
      rw [← hx0]
      exact hanti ⟨hxp, hx.2⟩ ⟨hxp.trans hxy, h⟩ hxy
    · exact Psi_neg hp h hy

/-! ## The function `F` -/

/-- `24 F_p(a)` -/
noncomputable def G (p a : ℝ) : ℝ :=
  (4 * a ^ 3 * (1 - a) + 4 * a * (1 - a) ^ 3) * a ^ p + (a ^ 4 + 6 * a ^ 2 * (1 - a) ^ 2) * (1 - a) ^ p

lemma F_eq_G {p : ℝ} (hp : 1 ≤ p) (a : ℝ) : F 5 p a = G p a / 24 := by
  have h0 : (0 : ℝ) ^ p = 0 := Real.zero_rpow (by linarith)
  unfold F G
  simp [Finset.sum_range_succ, g, Nat.factorial, h0]
  norm_num [Nat.odd_iff]
  ring

lemma F_eq_G' {p : ℝ} (hp : 1 ≤ p) : F 5 p = fun a => G p a / 24 := funext (F_eq_G hp)

/-- The derivative of `24 F_p`. -/
noncomputable def Fd (p a : ℝ) : ℝ :=
  (12 * a ^ 2 * (1 - a) - 4 * a ^ 3 + 4 * (1 - a) ^ 3 - 12 * a * (1 - a) ^ 2) * a ^ p +
    p * (4 * a ^ 3 * (1 - a) + 4 * a * (1 - a) ^ 3) * a ^ (p - 1) +
    (4 * a ^ 3 + 12 * a * (1 - a) ^ 2 - 12 * a ^ 2 * (1 - a)) * (1 - a) ^ p - p * (a ^ 4 + 6 * a ^ 2 * (1 - a) ^ 2) * (1 - a) ^ (p - 1)

lemma G_hasDerivAt {p a : ℝ} (h0 : 0 < a) (h1 : a < 1) : HasDerivAt (G p) (Fd p a) a := by
  have hb : 0 < 1 - a := by linarith
  have hid := hasDerivAt_id' a
  have hv : HasDerivAt (fun a : ℝ => 1 - a) (-1) a := by simpa using hid.const_sub 1
  have d1 : HasDerivAt (fun a : ℝ => (1 - a) ^ p) (-1 * p * (1 - a) ^ (p - 1)) a := hv.rpow_const (Or.inl hb.ne')
  have d2 : HasDerivAt (fun a : ℝ => a ^ p) (p * a ^ (p - 1)) a := Real.hasDerivAt_rpow_const (Or.inl h0.ne')
  have a2 : HasDerivAt (fun a : ℝ => a ^ 2) (2 * a) a := by simpa using hasDerivAt_pow 2 a
  have a3 : HasDerivAt (fun a : ℝ => a ^ 3) (3 * a ^ 2) a := by simpa using hasDerivAt_pow 3 a
  have a4 : HasDerivAt (fun a : ℝ => a ^ 4) (4 * a ^ 3) a := by simpa using hasDerivAt_pow 4 a
  have v2 : HasDerivAt (fun a : ℝ => (1 - a) ^ 2) (2 * (1 - a) * (-1)) a := by simpa using hv.fun_pow 2
  have v3 : HasDerivAt (fun a : ℝ => (1 - a) ^ 3) (3 * (1 - a) ^ 2 * (-1)) a := by simpa using hv.fun_pow 3
  refine ((((a3.const_mul 4).mul hv).add ((hid.const_mul 4).mul v3)).mul d2).add ((a4.add ((a2.const_mul 6).mul v2)).mul d1) |>.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply]
  unfold Fd
  ring

lemma Fd_eq {p a : ℝ} (h0 : 0 < a) (h1 : a < 1) : Fd p a = -(a ^ (p + 3)) * Psi p ((1 - a) / a) := by
  have hb : 0 < 1 - a := by linarith
  have e1 : a ^ p = a ^ (p - 1) * a := by rw [← Real.rpow_add_one h0.ne']; ring_nf
  have e2 : (1 - a) ^ p = (1 - a) ^ (p - 1) * (1 - a) := by rw [← Real.rpow_add_one hb.ne']; ring_nf
  have e3 : a ^ (p + 3) = a ^ (p - 1) * a ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add h0]; congr 1; push_cast; ring
  have hp : a ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos h0 _).ne'
  unfold Psi Fd pA pK
  rw [e1, e2, e3, Real.div_rpow hb.le h0.le]
  field_simp
  ring

lemma Fd_eq' {p a : ℝ} (h0 : 0 < a) (h1 : a < 1) : Fd p a = -(a ^ (p + 3) * ((1 - a) / a)) * Tf p ((1 - a) / a) := by
  rw [Fd_eq h0 h1, Psi_eq_Tf (div_pos (by linarith) h0)]
  ring

lemma Fd_deriv_neg {p a : ℝ} (hp : 1 ≤ p) (h0 : 2 / 3 ≤ a) (h1 : a < 1) (hz : Tf p ((1 - a) / a) = 0) : deriv (Fd p) a < 0 := by
  have ha : 0 < a := by linarith
  have hx : 0 < (1 - a) / a := div_pos (by linarith) ha
  have hx1 : (1 - a) / a ≤ 1 / 2 := by rw [div_le_iff₀ ha]; linarith
  have d1 := Powers.Sz.ratio_deriv ha
  have d2 : HasDerivAt (fun a : ℝ => Tf p ((1 - a) / a)) _ a := HasDerivAt.comp (h := fun a : ℝ => (1 - a) / a) a (Tf_hasDerivAt (p := p) hx) d1
  have hneg := Tf_deriv_neg hp hx hx1
  set d := (-cB p (2 * ((1 - a) / a)) + ((1 - a) / a) ^ (p - 1) * cC p (2 * ((1 - a) / a))) / ((1 - a) / a) ^ 2 with hd
  have d3 : DifferentiableAt ℝ (fun a : ℝ => -(a ^ (p + 3) * ((1 - a) / a))) a :=
    ((Real.hasDerivAt_rpow_const (Or.inl ha.ne')).differentiableAt.mul d1.differentiableAt).neg
  have hF : HasDerivAt (Fd p) (-(a ^ (p + 3) * ((1 - a) / a)) * (d * (-1 / a ^ 2))) a := by
    refine ((d3.hasDerivAt.mul d2).congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [hz]; ring
    · filter_upwards [Ioo_mem_nhds ha h1] with y hy
      exact Fd_eq' hy.1 hy.2
  rw [hF.deriv]
  have h5 : 0 < d * (-1 / a ^ 2) := mul_pos_of_neg_of_neg hneg (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have := mul_pos (mul_pos (Real.rpow_pos_of_pos ha (p + 3)) hx) h5
  linarith

/-- The zero of `F_p'`. -/
lemma exists_split {p : ℝ} (hp : 1 ≤ p) :
    ∃ α, 2 / 3 ≤ α ∧ α < 1 ∧ Fd p α = 0 ∧ deriv (Fd p) α < 0 ∧ (∀ a, 1 / 2 ≤ a → a < α → 0 < Fd p a) ∧ ∀ a, α < a → a < 1 → Fd p a < 0 := by
  obtain ⟨x, h0, h1, h2, h3, h4⟩ := exists_zero hp
  have hx1 : (1 - 1 / (1 + x)) / (1 / (1 + x)) = x := by field_simp; ring
  have hα : 2 / 3 ≤ 1 / (1 + x) := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hα1 : 1 / (1 + x) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hα0 : 0 < 1 / (1 + x) := by positivity
  refine ⟨1 / (1 + x), hα, hα1, ?_, ?_, fun a ha haα => ?_, fun a haα ha => ?_⟩
  · rw [Fd_eq' hα0 hα1, hx1, h2, mul_zero]
  · exact Fd_deriv_neg hp hα hα1 (by rw [hx1, h2])
  · have ha0 : 0 < a := by linarith
    rw [lt_div_iff₀ (by positivity)] at haα
    rw [Fd_eq ha0 (by nlinarith)]
    have := h4 ((1 - a) / a) (by rw [lt_div_iff₀ ha0]; linarith) (by rw [div_le_one ha0]; linarith)
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (Real.rpow_pos_of_pos ha0 _)) this
  · have ha0 : 0 < a := hα0.trans haα
    rw [div_lt_iff₀ (by positivity)] at haα
    rw [Fd_eq ha0 ha]
    have := h3 ((1 - a) / a) (div_pos (by linarith) ha0) (by rw [div_lt_iff₀ ha0]; linarith)
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.rpow_pos_of_pos ha0 _)) this

lemma G_continuous {p : ℝ} (hp : 0 ≤ p) : Continuous (G p) := by
  have h : Continuous fun t : ℝ => t ^ p := Real.continuous_rpow_const hp
  have h' : Continuous fun t : ℝ => (1 - t) ^ p := h.comp (continuous_const.sub continuous_id)
  unfold G
  fun_prop

/-- `F_p(b) < F_p(a)` for `0 < b < a`, `a + b = 1`. -/
lemma G_flip {p b : ℝ} (hp : 1 ≤ p) (h0 : 0 < b) (h1 : b < 1 / 2) : G p b < G p (1 - b) := by
  have hc : 0 < 1 - b := by linarith
  have e : G p (1 - b) - G p b = ((1 - b) ^ 4 - (1 - b - b) ^ 4) * ((1 - b) ^ p - b ^ p) + b ^ p * ((1 - b) ^ 4 - b ^ 4) := by
    unfold G
    rw [sub_sub_cancel]
    ring
  have a1 : 0 < (1 - b) ^ p - b ^ p := sub_pos.2 (Real.rpow_lt_rpow h0.le (by linarith) (by linarith))
  have a2 : 0 ≤ (1 - b) ^ 4 - (1 - b - b) ^ 4 := sub_nonneg.2 (pow_le_pow_left₀ (by linarith) (by linarith) 4)
  have a3 : 0 < (1 - b) ^ 4 - b ^ 4 := sub_pos.2 (pow_lt_pow_left₀ (by linarith) h0.le (by norm_num))
  have a4 : 0 < b ^ p := Real.rpow_pos_of_pos h0 _
  have := add_pos_of_nonneg_of_pos (mul_nonneg a2 a1.le) (mul_pos a4 a3)
  linarith

/-- The zero of `F_p'` in `(1/2, 1)` is the unique maximiser. -/
lemma G_lt_of_zero {p α : ℝ} (hp : 1 ≤ p) (hα : 2 / 3 ≤ α) (hα1 : α < 1) (h1 : ∀ a, 1 / 2 ≤ a → a < α → 0 < Fd p a)
    (h2 : ∀ a, α < a → a < 1 → Fd p a < 0) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hne : a ≠ α) : G p a < G p α := by
  have hc := G_continuous (p := p) (by linarith)
  have up : StrictMonoOn (G p) (Icc (1 / 2) α) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(G_hasDerivAt (by linarith [hx.1]) (hx.2.trans hα1)).deriv]
    exact h1 x hx.1.le hx.2
  have down : StrictAntiOn (G p) (Icc α 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(G_hasDerivAt (by linarith [hx.1]) hx.2).deriv]
    exact h2 x hx.1 hx.2
  have main : ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 1 → a ≠ α → G p a < G p α := by
    intro a h12 h11 hne
    rcases lt_or_gt_of_ne hne with h'' | h''
    · exact up ⟨h12, h''.le⟩ ⟨by linarith, le_rfl⟩ h''
    · exact down ⟨le_rfl, hα1.le⟩ ⟨h''.le, h11⟩ h''
  rcases le_or_gt (1 / 2) a with h | h
  · exact main a h ha.2 hne
  rcases eq_or_lt_of_le ha.1 with h' | h'
  · have e : G p a = G p 1 := by
      rw [← h']
      unfold G
      rw [sub_self, Real.zero_rpow (by linarith : p ≠ 0)]
      ring
    rw [e]
    exact main 1 (by norm_num) le_rfl hα1.ne'
  · refine (G_flip hp h' h).trans_le ?_
    by_cases h'' : 1 - a = α
    · rw [h'']
    · exact (main (1 - a) (by linarith) (by linarith) h'').le

/-- What `IsSplit` says about `α p`. -/
lemma spec {α : ℝ → ℝ} (h : IsSplit α) {p : ℝ} (hp : 1 ≤ p) :
    2 / 3 ≤ α p ∧ α p < 1 ∧ Fd p (α p) = 0 ∧ deriv (Fd p) (α p) < 0 ∧ (∀ a, 1 / 2 ≤ a → a < α p → 0 < Fd p a) ∧
      ∀ a, α p < a → a < 1 → Fd p a < 0 := by
  obtain ⟨β, h1, h2, h3, hd, h4, h5⟩ := exists_split hp
  have : α p = β := by
    by_contra hne
    have := (h p hp).2 β ⟨by linarith, h2.le⟩
    rw [F_eq_G hp, F_eq_G hp] at this
    linarith [G_lt_of_zero hp h1 h2 h4 h5 (h p hp).1 hne]
  rw [this]
  exact ⟨h1, h2, h3, hd, h4, h5⟩

lemma eq_of_zero {α : ℝ → ℝ} (h : IsSplit α) {p a : ℝ} (hp : 1 ≤ p) (h0 : 1 / 2 ≤ a) (h1 : a < 1)
    (hz : Fd p a = 0) : a = α p := by
  obtain ⟨_, _, _, _, h4, h5⟩ := spec h hp
  rcases lt_trichotomy a (α p) with h' | h' | h'
  · exact absurd hz (h4 a h0 h').ne'
  · exact h'
  · exact absurd hz (h5 a h' h1).ne

end PowersFive.Sz
