import Powers.Sizes.Split

/-!
# `α_p` is continuous on `[1, ∞)`, analytic on `(1, ∞)` and has a positive derivative

The first three lemmas are copied from `Three/Sizes/Mono.lean`.
-/

namespace Powers.Sz

open Set Filter Topology
open scoped ContDiff

lemma analyticAt_rpow' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {x : E}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (h : 0 < f x) : AnalyticAt ℝ (fun y => f y ^ g y) x := by
  refine ((((analyticAt_log h).comp (g := Real.log) hf)).mul hg).rexp'.congr ?_
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds h)] with y hy
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [Real.rpow_def_of_pos hy]

/-- The implicit function theorem for an equation `f (e, u) = 0` with one real unknown `u`. -/
lemma implicit_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : E × ℝ → ℝ} {e₀ : E} {u₀ : ℝ}
    (hf : AnalyticAt ℝ f (e₀, u₀)) (h0 : f (e₀, u₀) = 0) (hd : deriv (fun u => f (e₀, u)) u₀ ≠ 0) :
    ∃ ψ : E → ℝ, AnalyticAt ℝ ψ e₀ ∧ ψ e₀ = u₀ ∧ (∀ᶠ e in 𝓝 e₀, f (e, ψ e) = 0) ∧
      ∀ᶠ v in 𝓝 (e₀, u₀), f v = 0 ↔ ψ v.1 = v.2 := by
  have hc : ContDiffAt ℝ ω f (e₀, u₀) := hf.contDiffAt
  have hinr : HasDerivAt (fun u : ℝ => (e₀, u)) ((0 : E), (1 : ℝ)) u₀ := (hasDerivAt_const u₀ e₀).prodMk (hasDerivAt_id' u₀)
  have hder : deriv (fun u => f (e₀, u)) u₀ = fderiv ℝ f (e₀, u₀) (0, 1) :=
    (HasFDerivAt.comp_hasDerivAt (l := f) u₀ hf.differentiableAt.hasFDerivAt hinr).deriv
  have hinv : (fderiv ℝ f (e₀, u₀) ∘L .inr ℝ E ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd), ?_⟩
    ext
    simp [hder]
  refine ⟨hc.implicitFunction (by simp) hinv, ?_, hc.implicitFunction_apply_self _ hinv, ?_, ?_⟩
  · exact (hc.contDiffAt_implicitFunction (by simp) hinv).analyticAt
  · filter_upwards [hc.eventually_apply_implicitFunction (by simp) hinv] with e he
    rw [he, h0]
  · filter_upwards [hc.eventually_apply_eq_iff_implicitFunction (by simp) hinv] with v hv
    rw [← hv, h0]

/-- The derivative of an implicit function of one variable. -/
lemma implicit_deriv {f : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ} {p : ℝ} (hf : DifferentiableAt ℝ f (p, ψ p)) (hψ : DifferentiableAt ℝ ψ p)
    (h : ∀ᶠ e in 𝓝 p, f (e, ψ e) = 0) :
    deriv (fun e => f (e, ψ p)) p + deriv ψ p * deriv (fun u => f (p, u)) (ψ p) = 0 := by
  have h1 : HasDerivAt (fun e => f (e, ψ e)) (fderiv ℝ f (p, ψ p) (1, deriv ψ p)) p :=
    HasFDerivAt.comp_hasDerivAt (l := f) p hf.hasFDerivAt ((hasDerivAt_id' p).prodMk hψ.hasDerivAt)
  have h2 : HasDerivAt (fun e => f (e, ψ p)) (fderiv ℝ f (p, ψ p) (1, 0)) p :=
    HasFDerivAt.comp_hasDerivAt (l := f) p hf.hasFDerivAt ((hasDerivAt_id' p).prodMk (hasDerivAt_const p _))
  have h3 : HasDerivAt (fun u => f (p, u)) (fderiv ℝ f (p, ψ p) (0, 1)) (ψ p) :=
    HasFDerivAt.comp_hasDerivAt (l := f) (ψ p) hf.hasFDerivAt ((hasDerivAt_const _ p).prodMk (hasDerivAt_id' _))
  have h4 : deriv (fun e => f (e, ψ e)) p = 0 := by
    have : (fun e => f (e, ψ e)) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := h
    rw [this.deriv_eq, deriv_const]
  rw [h1.deriv] at h4
  have h5 : ((1 : ℝ), deriv ψ p) = (1, 0) + deriv ψ p • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [h5, map_add, map_smul, smul_eq_mul] at h4
  rw [h2.deriv, h3.deriv, h4]

lemma Fd_analyticAt {p a : ℝ} (h0 : 0 < a) (h1 : a < 1) : AnalyticAt ℝ (fun v : ℝ × ℝ => Fd v.1 v.2) (p, a) := by
  have ha : AnalyticAt ℝ (fun v : ℝ × ℝ => v.2) (p, a) := analyticAt_snd
  have hp : AnalyticAt ℝ (fun v : ℝ × ℝ => v.1) (p, a) := analyticAt_fst
  have hb : AnalyticAt ℝ (fun v : ℝ × ℝ => 1 - v.2) (p, a) := analyticAt_const.sub ha
  have hb0 : (0 : ℝ) < 1 - a := by linarith
  have hp1 : AnalyticAt ℝ (fun v : ℝ × ℝ => v.1 - 1) (p, a) := hp.sub analyticAt_const
  have r1 : AnalyticAt ℝ (fun v : ℝ × ℝ => (1 - v.2) ^ v.1) (p, a) := analyticAt_rpow' hb hp hb0
  have r2 : AnalyticAt ℝ (fun v : ℝ × ℝ => (1 - v.2) ^ (v.1 - 1)) (p, a) := analyticAt_rpow' hb hp1 hb0
  have r3 : AnalyticAt ℝ (fun v : ℝ × ℝ => v.2 ^ v.1) (p, a) := analyticAt_rpow' ha hp h0
  have r4 : AnalyticAt ℝ (fun v : ℝ × ℝ => v.2 ^ (v.1 - 1)) (p, a) := analyticAt_rpow' ha hp1 h0
  have t1 : AnalyticAt ℝ (fun v : ℝ × ℝ => 3 * v.2 ^ 2) (p, a) := by fun_prop
  have t2 : AnalyticAt ℝ (fun v : ℝ × ℝ => v.1 * v.2 ^ 3) (p, a) := by fun_prop
  have t3 : AnalyticAt ℝ (fun v : ℝ × ℝ => 6 * v.2 * (1 - v.2) - 3 * v.2 ^ 2) (p, a) := by fun_prop
  have t4 : AnalyticAt ℝ (fun v : ℝ × ℝ => 3 * v.1 * v.2 ^ 2 * (1 - v.2)) (p, a) := by fun_prop
  have t5 : AnalyticAt ℝ (fun v : ℝ × ℝ => 3 * (1 - v.2) ^ 2 - 6 * v.2 * (1 - v.2)) (p, a) := by fun_prop
  have t6 : AnalyticAt ℝ (fun v : ℝ × ℝ => 3 * v.1 * v.2 * (1 - v.2) ^ 2) (p, a) := by fun_prop
  have t7 : AnalyticAt ℝ (fun v : ℝ × ℝ => 3 * (1 - v.2) ^ 2) (p, a) := by fun_prop
  have t8 : AnalyticAt ℝ (fun v : ℝ × ℝ => v.1 * (1 - v.2) ^ 3) (p, a) := by fun_prop
  exact (((((((t1.mul r1).sub (t2.mul r2)).add (t3.mul r3)).add (t4.mul r4)).add (t5.mul r1)).sub (t6.mul r2)).sub (t7.mul r3)).add (t8.mul r4)

/-- The derivative of `E` with respect to the exponent is negative on `(0, 1)`. Instead of `log (1 / x) > y + y² / 2`, `y = 1 - x`,
we use `log (1 / x) ≥ 2 y / (2 - y)`. -/
lemma Ef_deriv_exponent {p x : ℝ} (hp : 1 ≤ p) (h0 : 0 < x) (h1 : x < 1) :
    ∃ d < 0, HasDerivAt (fun p => Ef p x) d p := by
  have hid := hasDerivAt_id' p
  have d1 : HasDerivAt (fun p : ℝ => x ^ (p - 1)) (x ^ (p - 1) * Real.log x) p :=
    ((hid.sub_const 1).const_rpow h0).congr_deriv (by ring)
  have dA : HasDerivAt (fun p : ℝ => pA p x) (-3 * x - x ^ 3) p := by
    refine (((((hid.add_const 2).const_mul 3).mul_const x).const_sub 3).add_const (3 * x ^ 2)).sub (hid.mul_const (x ^ 3)) |>.congr_deriv ?_
    ring
  have dK : HasDerivAt (fun p : ℝ => pK p x) (1 + 3 * x ^ 2) p := by
    refine ((((hid.sub_const (3 * x)).add (((hid.add_const 2).const_mul 3).mul_const (x ^ 2)))).sub_const (3 * x ^ 3)).congr_deriv ?_
    ring
  refine ⟨_, ?_, dA.add (d1.mul dK)⟩
  have hy : 0 < x ^ (p - 1) := Real.rpow_pos_of_pos h0 _
  have hy1 : x ^ (p - 1) ≤ 1 := Real.rpow_le_one h0.le h1.le (by linarith)
  have hK := pK_ge hp x
  have hK1 := pK_one_pos h1.le
  have hl : Real.log x * (1 + x) ≤ -(2 * (1 - x)) := by
    have hX : 0 ≤ (1 - x) / x := div_nonneg (by linarith) h0.le
    have h := Real.le_log_one_add_of_nonneg hX
    have e1 : 1 + (1 - x) / x = x⁻¹ := by field_simp; ring
    have e2 : 2 * ((1 - x) / x) / ((1 - x) / x + 2) = 2 * (1 - x) / (1 + x) := by field_simp; ring
    rw [e1, e2, Real.log_inv, div_le_iff₀ (by linarith)] at h
    linarith
  have hl0 : Real.log x < 0 := Real.log_neg h0 h1
  have e : -3 * x - x ^ 3 + (x ^ (p - 1) * Real.log x * pK p x + x ^ (p - 1) * (1 + 3 * x ^ 2)) =
      x ^ (p - 1) * (1 + 3 * x ^ 2 + Real.log x * pK p x) - (3 * x + x ^ 3) := by ring
  rw [e]
  have hpos : 0 < 3 * x + x ^ 3 := by positivity
  rcases le_or_gt (1 + 3 * x ^ 2 + Real.log x * pK p x) 0 with h | h
  · nlinarith [mul_nonneg hy.le (neg_nonneg.2 h)]
  · have b1 : x ^ (p - 1) * (1 + 3 * x ^ 2 + Real.log x * pK p x) ≤ 1 + 3 * x ^ 2 + Real.log x * pK p x := by nlinarith
    have b2 : Real.log x * pK p x ≤ Real.log x * pK 1 x := by nlinarith
    have b3 : Real.log x * pK 1 x * (1 + x) ≤ -(2 * (1 - x)) * pK 1 x := by nlinarith
    have b4 : (1 - x) ^ 3 * (1 + x) < 2 * (1 - x) * pK 1 x := by
      have : 0 < 2 * pK 1 x - (1 - x) ^ 2 * (1 + x) := by
        unfold pK
        have h2 : 0 ≤ x ^ 2 * (1 - x) := mul_nonneg (sq_nonneg x) (by linarith)
        nlinarith [sq_nonneg (4 * x - 1)]
      nlinarith [mul_pos (sub_pos.2 h1) this]
    have b5 : (1 - x) ^ 3 + Real.log x * pK 1 x < 0 := by
      by_contra hc
      nlinarith [mul_nonneg (not_lt.1 hc) (by linarith : 0 ≤ 1 + x)]
    nlinarith

/-- `∂_p F_p' > 0` at the zero of `F_p'`. -/
lemma Fd_deriv_exponent {p a : ℝ} (hp : 1 ≤ p) (h0 : 1 / 2 < a) (h1 : a < 1) (hz : Fd p a = 0) :
    0 < deriv (fun p => Fd p a) p := by
  have ha : 0 < a := by linarith
  have hap : 0 < a ^ (p + 2) := Real.rpow_pos_of_pos ha _
  obtain ⟨d, hd, hE⟩ := Ef_deriv_exponent hp (div_pos (by linarith) ha : 0 < (1 - a) / a) (by rw [div_lt_one ha]; linarith)
  have hEz : Ef p ((1 - a) / a) = 0 := by
    rw [Fd_eq ha h1] at hz
    exact (mul_eq_zero.1 hz).resolve_left (neg_ne_zero.2 hap.ne')
  have d1 : HasDerivAt (fun p : ℝ => -(a ^ (p + 2))) (-(a ^ (p + 2) * Real.log a)) p :=
    ((((hasDerivAt_id' p).add_const 2).const_rpow ha).congr_deriv (by ring)).neg
  have hF : HasDerivAt (fun p => Fd p a) (-(a ^ (p + 2)) * d) p := by
    have h := d1.mul hE
    rw [hEz, mul_zero, zero_add] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun q => Fd_eq ha h1)
  rw [hF.deriv]
  nlinarith

lemma alpha_main {α : ℝ → ℝ} (hα : IsSplit α) {p : ℝ} (hp : 1 < p) : AnalyticAt ℝ α p ∧ 0 < deriv α p := by
  obtain ⟨h1, h2, h3, hneg, -, -⟩ := spec hα hp
  have hF := Fd_analyticAt (p := p) (by linarith : 0 < α p) h2
  obtain ⟨ψ, hψ, hψ0, hψz, -⟩ := implicit_analytic hF h3 hneg.ne
  have hev : ψ =ᶠ[𝓝 p] α := by
    have hr : ∀ᶠ e in 𝓝 p, ψ e ∈ Ioo (1 / 2 : ℝ) 1 :=
      hψ.continuousAt.eventually_mem (by rw [hψ0]; exact Ioo_mem_nhds h1 h2)
    filter_upwards [hψz, hr, lt_mem_nhds hp] with e he hr he1
    exact eq_of_zero hα he1 hr.1 hr.2 he
  have hαa : AnalyticAt ℝ α p := hψ.congr hev
  refine ⟨hαa, ?_⟩
  have hz : ∀ᶠ e in 𝓝 p, Fd e (α e) = 0 := by
    filter_upwards [lt_mem_nhds hp] with e he
    exact (spec hα he).2.2.1
  have h := implicit_deriv (f := fun v : ℝ × ℝ => Fd v.1 v.2) hF.differentiableAt hαa.differentiableAt hz
  have hpos := Fd_deriv_exponent hp.le h1 h2 h3
  have hneg' : deriv (fun u => Fd p u) (α p) < 0 := hneg
  simp only at h
  by_contra hc
  nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hc) hneg'.le]

/-! ## The exponent `1` -/

lemma G_one (a : ℝ) : G 1 a = 1 / 2 - (2 * a - 1) ^ 4 / 2 := by
  unfold G
  simp only [Real.rpow_one]
  ring

lemma G_one_lt {a : ℝ} (h : a ≠ 1 / 2) : G 1 a < G 1 (1 / 2) := by
  have : 0 < (2 * a - 1) ^ 4 := by
    have h1 : 2 * a - 1 ≠ 0 := fun h' => h (by linarith)
    positivity
  rw [G_one, G_one]
  norm_num
  linarith

lemma alpha_one {α : ℝ → ℝ} (hα : IsSplit α) : α 1 = 1 / 2 := by
  by_contra h
  have h1 := (hα 1 le_rfl).2 (1 / 2) ⟨le_rfl, by norm_num⟩
  rw [F_eq_G, F_eq_G] at h1
  linarith [G_one_lt h]

lemma G_continuousAt {X : Type*} [TopologicalSpace X] {A U : X → ℝ} {x : X} (hA : ContinuousAt A x) (hU : ContinuousAt U x)
    (h : 0 < A x) : ContinuousAt (fun y => G (A y) (U y)) x := by
  have r1 : ContinuousAt (fun y => (1 - U y) ^ A y) x := (continuousAt_const.sub hU).rpow hA (Or.inr h)
  have r2 : ContinuousAt (fun y => U y ^ A y) x := hU.rpow hA (Or.inr h)
  unfold G
  fun_prop

lemma alpha_cont_one {α : ℝ → ℝ} (hα : IsSplit α) : ContinuousWithinAt α (Ici 1) 1 := by
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  rw [alpha_one hα]
  have hK : IsCompact (Icc (1 / 2 + ε) 1 : Set ℝ) := isCompact_Icc
  have h : ∀ᶠ p in 𝓝 (1 : ℝ), ∀ a ∈ Icc (1 / 2 + ε) 1, G p a < G p (1 / 2) := by
    refine hK.eventually_forall_of_forall_eventually (P := fun p a => G p a < G p (1 / 2)) fun a ha => ?_
    have c1 : ContinuousAt (fun z : ℝ × ℝ => G z.1 z.2) (1, a) := G_continuousAt continuousAt_fst continuousAt_snd one_pos
    have c2 : ContinuousAt (fun z : ℝ × ℝ => G z.1 (1 / 2)) (1, a) := G_continuousAt continuousAt_fst continuousAt_const one_pos
    exact c1.eventually_lt c2 (G_one_lt (by linarith [ha.1]))
  filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with p hp hp1
  obtain ⟨h1, h2⟩ := hα p hp1
  rw [Real.dist_eq, abs_of_nonneg (by linarith [h1.1])]
  by_contra hc
  have h3 := h2 (1 / 2) ⟨le_rfl, by norm_num⟩
  rw [F_eq_G, F_eq_G] at h3
  linarith [hp (α p) ⟨by linarith, h1.2⟩]

lemma alpha_continuousAt {α : ℝ → ℝ} (hα : IsSplit α) {p : ℝ} (hp : 1 < p) : ContinuousAt α p := (alpha_main hα hp).1.continuousAt

lemma alpha_strictMono {α : ℝ → ℝ} (hα : IsSplit α) : StrictMonoOn α (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) (fun p hp => ?_) fun p hp => ?_
  · rcases eq_or_lt_of_le (mem_Ici.1 hp) with h | h
    · rw [← h]; exact alpha_cont_one hα
    · exact (alpha_continuousAt hα h).continuousWithinAt
  · rw [interior_Ici] at hp
    exact (alpha_main hα hp).2

lemma F_deriv2 {p a : ℝ} (h0 : 0 < a) (h1 : a < 1) : deriv (deriv (F 4 p)) a = deriv (Fd p) a / 6 := by
  have : deriv (F 4 p) =ᶠ[𝓝 a] fun a => Fd p a / 6 := by
    filter_upwards [Ioo_mem_nhds h0 h1] with y hy
    exact (F_hasDerivAt hy.1 hy.2).deriv
  rw [this.deriv_eq, deriv_div_const]

end Powers.Sz

namespace Powers

open Set Sz

/-- Lemma 8.2 and the lemma on monotonicity. -/
theorem splitFour : SplitFour := by
  refine ⟨fun p hp => ?_, fun α hα => ⟨alpha_one hα, fun p hp => ?_, fun p hp => (alpha_main hα hp).1, fun p hp => ?_⟩⟩
  · rcases eq_or_lt_of_le hp with h | h
    · subst h
      refine ⟨1 / 2, ⟨⟨le_rfl, by norm_num⟩, fun a _ => ?_⟩, fun a ha => ?_⟩
      · rw [F_eq_G, F_eq_G]
        by_cases h : a = 1 / 2
        · rw [h]
        · linarith [G_one_lt h]
      · by_contra h
        have := ha.2 (1 / 2) ⟨le_rfl, by norm_num⟩
        rw [F_eq_G, F_eq_G] at this
        linarith [G_one_lt h]
    · obtain ⟨β, h1, h2, -, -, h4, h5⟩ := exists_split h
      refine ⟨β, ⟨⟨h1.le, h2.le⟩, fun a ha => ?_⟩, fun a ha => ?_⟩
      · rw [F_eq_G, F_eq_G]
        by_cases hne : a = β
        · rw [hne]
        · linarith [G_lt_of_zero h h1 h2 h4 h5 ha hne]
      · by_contra hne
        have := ha.2 β ⟨h1.le, h2.le⟩
        rw [F_eq_G, F_eq_G] at this
        linarith [G_lt_of_zero h h1 h2 h4 h5 ha.1 hne]
  · rcases eq_or_lt_of_le (mem_Ici.1 hp) with h | h
    · rw [← h]; exact alpha_cont_one hα
    · exact (alpha_continuousAt hα h).continuousWithinAt
  · obtain ⟨h1, h2, h3, hneg, -, -⟩ := spec hα hp
    refine ⟨h1, h2, ?_, (alpha_main hα hp).2⟩
    rw [F_deriv2 (by linarith) h2]
    linarith

end Powers
