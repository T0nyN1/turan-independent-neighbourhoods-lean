import Three.Defs

/-!
# Lemma 5.1: the unique maximiser of `F_p`

With `x = (1 - a) / a` the derivative of `F_p` is `- a ^ (p + 1) E(x)`, `E(x) = 2 + p x ^ (p - 1) - 2 x ^ p - 2 (p + 1) x`.
The proof is shorter than in the paper: on `[1/2, 1]` we use
`E(x) = (1 - 2 x) (2 + x ^ (p - 1)) + (p - 1) (x ^ (p - 1) - 2 x) < 0`,
and on `(0, 1/2]` the quotient `E(x) / x` is strictly decreasing for every `p > 1`, because `p (p - 2) < 2 ^ p`.
-/

namespace Three

open Set Filter Topology

/-- `E(x) / x` -/
noncomputable def qf (p x : ℝ) : ℝ := 2 / x + p * x ^ (p - 2) - 2 * x ^ (p - 1) - 2 * (p + 1)

lemma mul_qf {p x : ℝ} (hx : 0 < x) :
    x * qf p x = 2 + p * x ^ (p - 1) - 2 * x ^ p - 2 * (p + 1) * x := by
  have h1 : x ^ (p - 1) = x ^ (p - 2) * x := by
    rw [← Real.rpow_add_one hx.ne']; ring_nf
  have h2 : x ^ p = x ^ (p - 1) * x := by
    rw [← Real.rpow_add_one hx.ne']; ring_nf
  unfold qf
  rw [h2, h1]
  field_simp

lemma mul_sub_two_lt {p : ℝ} (hp : 1 < p) : p * (p - 2) < 2 ^ p := by
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℝ, 0 < q ∧ p = q + 1 := ⟨p - 1, by linarith, by ring⟩
  have hl := Real.log_two_gt_d9
  have h1 := Real.sum_le_exp_of_nonneg (x := Real.log 2 * q) (by positivity) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
  norm_num at h1
  have hle : (0.69 : ℝ) * q ≤ Real.log 2 * q := by nlinarith
  have h2 : (0.69 * q) ^ 2 ≤ (Real.log 2 * q) ^ 2 := by gcongr
  have h3 : (0.69 * q) ^ 3 ≤ (Real.log 2 * q) ^ 3 := by gcongr
  rw [Real.rpow_add_one (by norm_num), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h4 : 0 ≤ q * (q - 2.4) ^ 2 := by positivity
  nlinarith

lemma qf_hasDerivAt {p x : ℝ} (hx : 0 < x) :
    HasDerivAt (qf p) ((-2 + p * (p - 2) * x ^ (p - 1) - 2 * (p - 1) * x ^ p) / x ^ 2) x := by
  have h1 : HasDerivAt (fun x : ℝ => 2 / x) (2 * (-(x ^ 2)⁻¹)) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hx.ne').const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => x ^ (p - 2)) ((p - 2) * x ^ (p - 2 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have h3 : HasDerivAt (fun x : ℝ => x ^ (p - 1)) ((p - 1) * x ^ (p - 1 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have e1 : x ^ (p - 1) = x ^ (p - 2 - 1) * x ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx]; congr 1; push_cast; ring
  have e2 : x ^ p = x ^ (p - 1 - 1) * x ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx]; congr 1; push_cast; ring
  refine ((((h1.add (h2.const_mul p)).sub (h3.const_mul 2)).sub_const (2 * (p + 1))).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun y => by simp [qf])
  rw [e1, e2]
  field_simp

lemma qf_deriv_neg {p x : ℝ} (hp : 1 < p) (hx : 0 < x) (hx2 : x ≤ 1 / 2) :
    (-2 + p * (p - 2) * x ^ (p - 1) - 2 * (p - 1) * x ^ p) / x ^ 2 < 0 := by
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have h1 : 0 < x ^ (p - 1) := Real.rpow_pos_of_pos hx _
  have h2 : 0 < x ^ p := Real.rpow_pos_of_pos hx _
  have h3 : x ^ (p - 1) ≤ (1 / 2) ^ (p - 1) := Real.rpow_le_rpow hx.le hx2 (by linarith)
  have h4 : ((1 : ℝ) / 2) ^ (p - 1) * 2 ^ p = 2 := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
    norm_num
  have h5 := mul_sub_two_lt hp
  have h6 : 0 < ((1 : ℝ) / 2) ^ (p - 1) := by positivity
  have h7 : 0 < (p - 1) * x ^ p := mul_pos (by linarith) h2
  rcases le_or_gt (p * (p - 2)) 0 with h | h
  · nlinarith [mul_nonneg (neg_nonneg.2 h) h1.le]
  · nlinarith [mul_le_mul_of_nonneg_left h3 h.le, mul_lt_mul_of_pos_left h5 h6]

lemma qf_antitone {p : ℝ} (hp : 1 < p) : StrictAntiOn (qf p) (Ioc 0 (1 / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    (fun x hx => (qf_hasDerivAt hx.1).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioc] at hx
  rw [(qf_hasDerivAt hx.1).deriv]
  exact qf_deriv_neg hp hx.1 hx.2.le

lemma qf_neg {p x : ℝ} (hp : 1 < p) (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1) : qf p x < 0 := by
  have h0 : 0 < x := by linarith
  have h1 : 0 < x ^ (p - 1) := Real.rpow_pos_of_pos h0 _
  have h2 : x ^ (p - 1) ≤ 1 := Real.rpow_le_one h0.le hx1 (by linarith)
  have h3 : x ^ (p - 1) < 2 * x := by
    rcases eq_or_lt_of_le hx with h | h
    · rw [← h]
      have := Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (by linarith : 0 < p - 1)
      linarith
    · linarith
  have h4 : x ^ p = x ^ (p - 1) * x := by rw [← Real.rpow_add_one h0.ne']; ring_nf
  have h5 := mul_qf (p := p) h0
  rw [h4] at h5
  have h6 : x * qf p x < 0 := by
    rw [h5]
    nlinarith [mul_pos (sub_pos.2 hp) (sub_pos.2 h3), mul_nonneg (by linarith : 0 ≤ 2 * x - 1) h1.le]
  by_contra hc
  exact absurd h6 (not_lt.2 (mul_nonneg h0.le (not_lt.1 hc)))

/-- The zero of `E`. -/
lemma exists_zero {p : ℝ} (hp : 1 < p) :
    ∃ x, 0 < x ∧ x < 1 / 2 ∧ qf p x = 0 ∧ (∀ y, 0 < y → y < x → 0 < qf p y) ∧ ∀ y, x < y → y ≤ 1 → qf p y < 0 := by
  set x₀ : ℝ := 1 / (p + 3) with hx₀
  have h0 : 0 < x₀ := by positivity
  have h01 : x₀ ≤ 1 / 2 := by rw [hx₀]; gcongr; linarith
  have hpos : 0 < qf p x₀ := by
    have h1 := mul_qf (p := p) h0
    have h2 : 0 < x₀ ^ (p - 1) := Real.rpow_pos_of_pos h0 _
    have h3 : x₀ ^ p ≤ x₀ := by
      simpa using Real.rpow_le_rpow_of_exponent_ge h0 (by linarith) hp.le
    have h4 : x₀ * (p + 3) = 1 := by rw [hx₀]; field_simp
    have h5 : 0 < x₀ * qf p x₀ := by
      rw [h1]; nlinarith [mul_pos (by linarith : 0 < p) h2]
    exact (pos_iff_pos_of_mul_pos h5).1 h0
  have hneg := qf_neg hp le_rfl (by norm_num)
  have hc : ContinuousOn (qf p) (Icc x₀ (1 / 2)) :=
    fun x hx => (qf_hasDerivAt (h0.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' h01 hc ⟨hneg.le, hpos.le⟩
  have hxp : 0 < x := h0.trans_le hx.1
  have hx2 : x < 1 / 2 := lt_of_le_of_ne hx.2 fun h => by rw [h] at hx0; exact hneg.ne hx0
  refine ⟨x, hxp, hx2, hx0, fun y hy hyx => ?_, fun y hxy hy => ?_⟩
  · rw [← hx0]; exact qf_antitone hp ⟨hy, by linarith⟩ ⟨hxp, hx2.le⟩ hyx
  · rcases le_or_gt y (1 / 2) with h | h
    · rw [← hx0]; exact qf_antitone hp ⟨hxp, hx2.le⟩ ⟨hxp.trans hxy, h⟩ hxy
    · exact qf_neg hp h.le hy

/-- The derivative of `F_p`. -/
noncomputable def Fd (p a : ℝ) : ℝ :=
  2 * a * (1 - a) ^ p - p * a ^ 2 * (1 - a) ^ (p - 1) + 2 * a ^ p * ((p + 1) * (1 - a) - a)

lemma F_hasDerivAt {p a : ℝ} (h0 : 0 < a) (h1 : a < 1) : HasDerivAt (F fun t => t ^ p) (Fd p a) a := by
  have hb : 0 < 1 - a := by linarith
  have d1 : HasDerivAt (fun a : ℝ => (1 - a) ^ p) (-1 * p * (1 - a) ^ (p - 1)) a :=
    ((hasDerivAt_id a).const_sub 1).rpow_const (Or.inl hb.ne')
  have d2 : HasDerivAt (fun a : ℝ => a ^ p) (p * a ^ (p - 1)) a := Real.hasDerivAt_rpow_const (Or.inl h0.ne')
  have d3 : HasDerivAt (fun a : ℝ => a ^ 2) (2 * a) a := by simpa using hasDerivAt_pow 2 a
  have d4 : HasDerivAt (fun a : ℝ => 2 * a * (1 - a)) (2 * (1 - a) + 2 * a * (-1)) a := by
    refine (((hasDerivAt_id' a).const_mul 2).mul ((hasDerivAt_id' a).const_sub 1)).congr_deriv ?_
    ring
  refine ((d3.mul d1).add (d4.mul d2)).congr_deriv ?_
  have e : a ^ p = a ^ (p - 1) * a := by rw [← Real.rpow_add_one h0.ne']; ring_nf
  unfold Fd
  rw [e]
  ring

lemma Fd_eq {p a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    Fd p a = -(a ^ p * (1 - a)) * qf p ((1 - a) / a) := by
  have hb : 0 < 1 - a := by linarith
  have h := mul_qf (p := p) (div_pos hb h0)
  have e : a ^ p = a ^ (p - 1) * a := by rw [← Real.rpow_add_one h0.ne']; ring_nf
  have hp : 0 < a ^ (p - 1) := Real.rpow_pos_of_pos h0 _
  have h2 : (1 - a) * qf p ((1 - a) / a) = a * ((1 - a) / a * qf p ((1 - a) / a)) := by field_simp
  rw [neg_mul, mul_assoc, h2, h, Real.div_rpow hb.le h0.le, Real.div_rpow hb.le h0.le, e]
  unfold Fd
  rw [e]
  field_simp
  ring

lemma Fd_hasDerivAt {p a : ℝ} (h0 : 0 < a) (h1 : a < 1) (hz : Fd p a = 0) :
    HasDerivAt (Fd p) (a ^ p * (1 - a) / a ^ 2 * deriv (qf p) ((1 - a) / a)) a := by
  have hb : 0 < 1 - a := by linarith
  have hx : 0 < (1 - a) / a := div_pos hb h0
  have hap : 0 < a ^ p := Real.rpow_pos_of_pos h0 _
  have hq : qf p ((1 - a) / a) = 0 := by
    rw [Fd_eq h0 h1] at hz
    exact (mul_eq_zero.1 hz).resolve_left (neg_ne_zero.2 (mul_pos hap hb).ne')
  have d1 : HasDerivAt (fun a : ℝ => (1 - a) / a) (-1 / a ^ 2) a := by
    refine (((hasDerivAt_id a).const_sub 1).div (hasDerivAt_id a) h0.ne').congr_deriv ?_
    simp; ring
  have d2 : HasDerivAt (fun a : ℝ => qf p ((1 - a) / a)) (deriv (qf p) ((1 - a) / a) * (-1 / a ^ 2)) a :=
    HasDerivAt.comp (h := fun a : ℝ => (1 - a) / a) a (qf_hasDerivAt hx).differentiableAt.hasDerivAt d1
  have d3 : DifferentiableAt ℝ (fun a : ℝ => -(a ^ p * (1 - a))) a :=
    (((Real.hasDerivAt_rpow_const (Or.inl h0.ne')).differentiableAt).mul (by fun_prop)).neg
  refine ((d3.hasDerivAt.mul d2).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [hq]; ring
  · filter_upwards [Ioo_mem_nhds h0 h1] with y hy
    exact Fd_eq hy.1 hy.2

lemma Fd_deriv_neg {p a : ℝ} (hp : 1 < p) (h0 : 2 / 3 ≤ a) (h1 : a < 1) (hz : Fd p a = 0) : deriv (Fd p) a < 0 := by
  have h0' : 0 < a := by linarith
  have hb : 0 < 1 - a := by linarith
  have hx : 0 < (1 - a) / a := div_pos hb h0'
  rw [(Fd_hasDerivAt h0' h1 hz).deriv, (qf_hasDerivAt hx).deriv]
  exact mul_neg_of_pos_of_neg (div_pos (mul_pos (Real.rpow_pos_of_pos h0' _) hb) (by positivity))
    (qf_deriv_neg hp hx (by rw [div_le_iff₀ h0']; linarith))

/-- The zero of `F_p'`. -/
lemma exists_split {p : ℝ} (hp : 1 < p) :
    ∃ α, 2 / 3 < α ∧ α < 1 ∧ Fd p α = 0 ∧ (∀ a, 1 / 2 ≤ a → a < α → 0 < Fd p a) ∧ ∀ a, α < a → a < 1 → Fd p a < 0 := by
  obtain ⟨x, h0, h1, h2, h3, h4⟩ := exists_zero hp
  have hx1 : (1 - 1 / (1 + x)) / (1 / (1 + x)) = x := by field_simp; ring
  have hα : 2 / 3 < 1 / (1 + x) := by rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hα1 : 1 / (1 + x) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hfac : ∀ a : ℝ, 0 < a → a < 1 → 0 < a ^ p * (1 - a) := fun a ha ha1 =>
    mul_pos (Real.rpow_pos_of_pos ha _) (by linarith)
  refine ⟨1 / (1 + x), hα, hα1, ?_, fun a ha haα => ?_, fun a haα ha => ?_⟩
  · rw [Fd_eq (by positivity) hα1, hx1, h2, mul_zero]
  · have ha0 : 0 < a := by linarith
    have ha1 := haα.trans hα1
    rw [lt_div_iff₀ (by positivity)] at haα
    rw [Fd_eq ha0 ha1]
    have := h4 ((1 - a) / a) (by rw [lt_div_iff₀ ha0]; linarith) (by rw [div_le_one ha0]; linarith)
    nlinarith [hfac a ha0 ha1]
  · have ha0 : 0 < a := lt_trans (by positivity) haα
    rw [div_lt_iff₀ (by positivity)] at haα
    rw [Fd_eq ha0 ha]
    have := h3 ((1 - a) / a) (div_pos (by linarith) ha0) (by rw [div_lt_iff₀ ha0]; linarith)
    nlinarith [hfac a ha0 ha]

lemma F_continuous {p : ℝ} (hp : 1 < p) : Continuous (F fun t => t ^ p) := by
  have h : Continuous fun t : ℝ => t ^ p := Real.continuous_rpow_const (by linarith)
  unfold F
  fun_prop

lemma F_reflect {p a : ℝ} (hp : 1 < p) (h0 : 0 < a) (h1 : a < 1 / 2) :
    F (fun t => t ^ p) a < F (fun t => t ^ p) (1 - a) := by
  have hb : 0 < 1 - a := by linarith
  have e1 : a ^ p = a ^ (p - 1) * a := by rw [← Real.rpow_add_one h0.ne']; ring_nf
  have e2 : (1 - a) ^ p = (1 - a) ^ (p - 1) * (1 - a) := by rw [← Real.rpow_add_one hb.ne']; ring_nf
  have h2 : a ^ (p - 1) < (1 - a) ^ (p - 1) := Real.rpow_lt_rpow h0.le (by linarith) (by linarith)
  have h3 : 0 < a ^ (p - 1) := Real.rpow_pos_of_pos h0 _
  unfold F
  simp only [sub_sub_cancel]
  rw [e1, e2]
  have key : 0 < a * (1 - a) * ((1 - a) ^ (p - 1) * (2 * (1 - a) - a) - a ^ (p - 1) * (2 * a - (1 - a))) := by
    refine mul_pos (mul_pos h0 hb) ?_
    nlinarith [mul_pos (sub_pos.2 h2) (by linarith : 0 < 2 * (1 - a) - a), mul_pos h3 (by linarith : 0 < 1 - 2 * a)]
  nlinarith

/-- The zero of `F_p'` in `(1/2, 1)` is the unique maximiser. -/
lemma F_lt_of_zero {p α : ℝ} (hp : 1 < p) (hα : 2 / 3 < α) (hα1 : α < 1) (h1 : ∀ a, 1 / 2 ≤ a → a < α → 0 < Fd p a)
    (h2 : ∀ a, α < a → a < 1 → Fd p a < 0) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hne : a ≠ α) :
    F (fun t => t ^ p) a < F (fun t => t ^ p) α := by
  have up : StrictMonoOn (F fun t => t ^ p) (Icc (1 / 2) α) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (F_continuous hp).continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(F_hasDerivAt (by linarith [hx.1]) (hx.2.trans hα1)).deriv]
    exact h1 x hx.1.le hx.2
  have down : StrictAntiOn (F fun t => t ^ p) (Icc α 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (F_continuous hp).continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(F_hasDerivAt (by linarith [hx.1]) hx.2).deriv]
    exact h2 x hx.1 hx.2
  have big : ∀ a, 1 / 2 ≤ a → a ≤ 1 → a ≠ α → F (fun t => t ^ p) a < F (fun t => t ^ p) α := by
    intro a h h' hne
    rcases lt_or_gt_of_ne hne with h'' | h''
    · exact up ⟨h, h''.le⟩ ⟨by linarith, le_rfl⟩ h''
    · exact down ⟨le_rfl, hα1.le⟩ ⟨h''.le, h'⟩ h''
  rcases le_or_gt (1 / 2) a with h | h
  · exact big a h ha.2 hne
  · rcases eq_or_lt_of_le ha.1 with h0 | h0
    · have h3 := big 1 (by norm_num) le_rfl hα1.ne'
      have h4 : F (fun t : ℝ => t ^ p) a = F (fun t => t ^ p) 1 := by
        rw [← h0]; simp [F, Real.zero_rpow (by linarith : p ≠ 0)]
      rwa [h4]
    · have h3 := F_reflect hp h0 h
      by_cases h4 : 1 - a = α
      · rwa [h4] at h3
      · exact h3.trans (big (1 - a) (by linarith) (by linarith) h4)

/-- Lemma 5.1. -/
theorem splitUnique : SplitUnique := by
  intro p hp
  obtain ⟨α, h1, h2, h3, h4, h5⟩ := exists_split hp
  refine ⟨α, h1, h2, fun a ha hne => F_lt_of_zero hp h1 h2 h4 h5 ha hne, ?_⟩
  have : deriv (F fun t => t ^ p) =ᶠ[𝓝 α] Fd p := by
    filter_upwards [Ioo_mem_nhds (by linarith : 0 < α) h2] with y hy
    exact (F_hasDerivAt hy.1 hy.2).deriv
  rw [this.deriv_eq]
  exact Fd_deriv_neg hp h1.le h2 h3

/-- What `IsSplit` says about `α p`. -/
lemma IsSplit.spec {α : ℝ → ℝ} (h : IsSplit α) {p : ℝ} (hp : 1 < p) :
    2 / 3 < α p ∧ α p < 1 ∧ Fd p (α p) = 0 ∧ (∀ a, 1 / 2 ≤ a → a < α p → 0 < Fd p a) ∧ ∀ a, α p < a → a < 1 → Fd p a < 0 := by
  obtain ⟨β, h1, h2, h3, h4, h5⟩ := exists_split hp
  have : α p = β := by
    by_contra hne
    exact absurd ((h p hp).2 β ⟨by linarith, h2.le⟩) (not_le.2 (F_lt_of_zero hp h1 h2 h4 h5 (h p hp).1 hne))
  rw [this]
  exact ⟨h1, h2, h3, h4, h5⟩

lemma IsSplit.eq_of_zero {α : ℝ → ℝ} (h : IsSplit α) {p a : ℝ} (hp : 1 < p) (h0 : 1 / 2 ≤ a) (h1 : a < 1)
    (hz : Fd p a = 0) : a = α p := by
  obtain ⟨_, _, _, h4, h5⟩ := h.spec hp
  rcases lt_trichotomy a (α p) with h' | h' | h'
  · exact absurd hz (h4 a h0 h').ne'
  · exact h'
  · exact absurd hz (h5 a h' h1).ne

end Three
