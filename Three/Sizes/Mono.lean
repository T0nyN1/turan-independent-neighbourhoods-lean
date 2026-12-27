import Three.Sizes.Split

/-!
# Lemma 5.2: `α_p` is analytic and strictly increasing in `p`

The implicit function theorem for analytic functions is `ContDiffAt.contDiffAt_implicitFunction` with the smoothness exponent `ω`.
-/

namespace Three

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
  have r1 := analyticAt_rpow' hb hp hb0
  have r2 := analyticAt_rpow' hb (hp.sub analyticAt_const (f := fun v : ℝ × ℝ => v.1) (g := fun _ => (1 : ℝ))) hb0
  have r3 := analyticAt_rpow' ha hp h0
  unfold Fd
  exact (((analyticAt_const.mul ha).mul r1).sub ((hp.mul (ha.pow 2)).mul r2)).add
    ((analyticAt_const.mul r3).mul (((hp.add analyticAt_const).mul hb).sub ha))

/-- `∂_p F_p' > 0` at the zero of `F_p'`. -/
lemma Fd_deriv_exponent {p a : ℝ} (hp : 1 < p) (h0 : 2 / 3 < a) (h1 : a < 1) (hz : Fd p a = 0) :
    0 < deriv (fun p => Fd p a) p := by
  have ha0 : 0 < a := by linarith
  have hb : 0 < 1 - a := by linarith
  have d1 : HasDerivAt (fun p : ℝ => (1 - a) ^ p) ((1 - a) ^ p * Real.log (1 - a)) p := (Real.hasStrictDerivAt_const_rpow hb p).hasDerivAt
  have d2 : HasDerivAt (fun p : ℝ => a ^ p) (a ^ p * Real.log a) p := (Real.hasStrictDerivAt_const_rpow ha0 p).hasDerivAt
  have d3 : HasDerivAt (fun p : ℝ => (1 - a) ^ (p - 1)) ((1 - a) ^ (p - 1) * Real.log (1 - a)) p := by
    exact (((hasDerivAt_id' p).sub_const 1).const_rpow hb).congr_deriv (by ring)
  have d : HasDerivAt (fun p => Fd p a) (2 * a * ((1 - a) ^ p * Real.log (1 - a)) -
      (a ^ 2 * (1 - a) ^ (p - 1) + p * a ^ 2 * ((1 - a) ^ (p - 1) * Real.log (1 - a))) +
      (2 * (a ^ p * Real.log a) * ((p + 1) * (1 - a) - a) + 2 * a ^ p * (1 - a))) p := by
    unfold Fd
    refine (((d1.const_mul (2 * a)).sub ((((hasDerivAt_id' p).mul_const (a ^ 2)).mul d3))).add
      ((d2.const_mul 2).mul ((((hasDerivAt_id' p).add_const 1).mul_const (1 - a)).sub_const a))).congr_deriv ?_
    ring
  rw [d.deriv]
  have e1 : a ^ p = a ^ (p - 1) * a := by rw [← Real.rpow_add_one ha0.ne']; ring_nf
  have e2 : (1 - a) ^ p = (1 - a) ^ (p - 1) * (1 - a) := by rw [← Real.rpow_add_one hb.ne']; ring_nf
  unfold Fd at hz
  rw [e1, e2] at hz ⊢
  set A := a ^ (p - 1) with hA
  set B := (1 - a) ^ (p - 1) with hB
  have hA0 : 0 < A := Real.rpow_pos_of_pos ha0 _
  have hB0 : 0 < B := Real.rpow_pos_of_pos hb _
  have hBA : B < A := Real.rpow_lt_rpow hb.le (by linarith) (by linarith)
  set l := Real.log a - Real.log (1 - a) with hl
  have hl0 : 0 < l := sub_pos.2 (Real.log_lt_log hb (by linarith))
  -- the derivative is `a` times the bracket below
  have hz' : 2 * A * ((p + 1) * (1 - a) - a) = p * a * B - 2 * (1 - a) * B := by
    have : a * (2 * A * ((p + 1) * (1 - a) - a) - (p * a * B - 2 * (1 - a) * B)) = 0 := by linear_combination hz
    have := (mul_eq_zero.1 this).resolve_left ha0.ne'
    linarith
  have key : 2 * a * (B * (1 - a) * Real.log (1 - a)) - (a ^ 2 * B + p * a ^ 2 * (B * Real.log (1 - a))) +
      (2 * (A * a * Real.log a) * ((p + 1) * (1 - a) - a) + 2 * (A * a) * (1 - a)) =
      a * (B * (p * a - 2 * (1 - a)) * l + 2 * A * (1 - a) - a * B) := by
    rw [hl]
    linear_combination (a * Real.log a) * hz'
  rw [key]
  refine mul_pos ha0 ?_
  have h3 : 0 < p * a - 2 * (1 - a) := by nlinarith
  have h4 : 0 < B * (p * a - 2 * (1 - a)) * l := mul_pos (mul_pos hB0 h3) hl0
  have h5 : (p + 1) * (2 * A * (1 - a) - a * B) = 2 * A * a - B * (a + 2 * (1 - a)) := by linear_combination hz'
  have h6 : 0 < (p + 1) * (2 * A * (1 - a) - a * B) := by rw [h5]; nlinarith
  have h7 := (pos_iff_pos_of_mul_pos h6).1 (by linarith)
  linarith

/-- Lemma 5.2. -/
theorem splitMonotone : SplitMonotone := by
  intro α hα
  have main : ∀ p : ℝ, 1 < p → AnalyticAt ℝ α p ∧ 0 < deriv α p := by
    intro p hp
    obtain ⟨h1, h2, h3, -, -⟩ := hα.spec hp
    have hF := Fd_analyticAt (p := p) (by linarith : 0 < α p) h2
    have hneg : deriv (fun u => Fd p u) (α p) < 0 := Fd_deriv_neg hp h1.le h2 h3
    obtain ⟨ψ, hψ, hψ0, hψz, -⟩ := implicit_analytic hF h3 hneg.ne
    have hev : ψ =ᶠ[𝓝 p] α := by
      have hr : ∀ᶠ e in 𝓝 p, ψ e ∈ Ioo (1 / 2 : ℝ) 1 :=
        hψ.continuousAt.eventually_mem (by rw [hψ0]; exact Ioo_mem_nhds (by linarith) h2)
      filter_upwards [hψz, hr, lt_mem_nhds hp] with e he hr he1
      exact hα.eq_of_zero he1 hr.1.le hr.2 he
    have hαa : AnalyticAt ℝ α p := hψ.congr hev
    refine ⟨hαa, ?_⟩
    have hz : ∀ᶠ e in 𝓝 p, Fd e (α e) = 0 := by
      filter_upwards [lt_mem_nhds hp] with e he
      exact (hα.spec he).2.2.1
    have h := implicit_deriv (f := fun v : ℝ × ℝ => Fd v.1 v.2) hF.differentiableAt hαa.differentiableAt hz
    have hpos := Fd_deriv_exponent hp h1 h2 h3
    simp only at h
    by_contra hc
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hc) hneg.le]
  exact ⟨fun p hp => (main p hp).1, fun p hp => (main p hp).2⟩

end Three
