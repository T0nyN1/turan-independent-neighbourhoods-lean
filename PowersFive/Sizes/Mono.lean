import PowersFive.Sizes.Split
import PowersFive.More

/-!
# `α_p` is the restriction of an analytic function with a positive derivative

In contrast to 4-graphs this holds up to the exponent `1`, since `F_1''(2/3) < 0`.
-/

namespace PowersFive.Sz

open Set Filter Topology Powers
open Powers.Sz (analyticAt_rpow' implicit_analytic implicit_deriv)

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
  have t1 : AnalyticAt ℝ (fun v : ℝ × ℝ => 12 * v.2 ^ 2 * (1 - v.2) - 4 * v.2 ^ 3 + 4 * (1 - v.2) ^ 3 - 12 * v.2 * (1 - v.2) ^ 2) (p, a) := by
    fun_prop
  have t2 : AnalyticAt ℝ (fun v : ℝ × ℝ => v.1 * (4 * v.2 ^ 3 * (1 - v.2) + 4 * v.2 * (1 - v.2) ^ 3)) (p, a) := by fun_prop
  have t3 : AnalyticAt ℝ (fun v : ℝ × ℝ => 4 * v.2 ^ 3 + 12 * v.2 * (1 - v.2) ^ 2 - 12 * v.2 ^ 2 * (1 - v.2)) (p, a) := by fun_prop
  have t4 : AnalyticAt ℝ (fun v : ℝ × ℝ => v.1 * (v.2 ^ 4 + 6 * v.2 ^ 2 * (1 - v.2) ^ 2)) (p, a) := by fun_prop
  exact (((t1.mul r3).add (t2.mul r4)).add (t3.mul r1)).sub (t4.mul r2)

/-- At a zero of `Ψ` its derivative with respect to the exponent is negative. -/
lemma Psi_deriv_exponent {p x : ℝ} (hp : 1 ≤ p) (h0 : 0 < x) (h1 : x < 1) (hz : Psi p x = 0) :
    ∃ d < 0, HasDerivAt (fun p => Psi p x) d p := by
  have hid := hasDerivAt_id' p
  have d1 : HasDerivAt (fun p : ℝ => x ^ (p - 1)) (x ^ (p - 1) * Real.log x) p :=
    ((hid.sub_const 1).const_rpow h0).congr_deriv (by ring)
  have dA : HasDerivAt (fun p : ℝ => pA p x) (-x - x ^ 3) p := by
    refine ((((hid.add_const 3).mul_const x).const_sub 1).add_const (3 * x ^ 2)).sub ((hid.add_const 1).mul_const (x ^ 3)) |>.congr_deriv ?_
    ring
  have dK : HasDerivAt (fun p : ℝ => pK p x) (1 + 6 * x ^ 2) p := by
    refine ((hid.sub_const (4 * x)).add (((hid.add_const 2).const_mul 6).mul_const (x ^ 2))).sub_const (12 * x ^ 3) |>.congr_deriv ?_
    ring
  refine ⟨_, ?_, (dA.const_mul 4).add (d1.mul dK)⟩
  have hy : 0 < x ^ (p - 1) := Real.rpow_pos_of_pos h0 _
  have hy1 : x ^ (p - 1) ≤ 1 := Real.rpow_le_one h0.le h1.le (by linarith)
  have hl0 : Real.log x < 0 := Real.log_neg h0 h1
  have hK := pK_pos hp h1.le
  have e : (p + 4) * (4 * (-x - x ^ 3) + (x ^ (p - 1) * Real.log x * pK p x + x ^ (p - 1) * (1 + 6 * x ^ 2))) =
      Psi p x + (p + 4) * (x ^ (p - 1) * pK p x) * Real.log x - (1 - x ^ (p - 1)) * (4 * (1 + x) * (1 + 3 * x ^ 2)) := by
    unfold Psi pA pK
    ring
  have b1 : (p + 4) * (x ^ (p - 1) * pK p x) * Real.log x < 0 := mul_neg_of_pos_of_neg (by positivity) hl0
  have b2 : 0 ≤ (1 - x ^ (p - 1)) * (4 * (1 + x) * (1 + 3 * x ^ 2)) := mul_nonneg (by linarith) (by positivity)
  rw [hz] at e
  by_contra hc
  have := mul_nonneg (by linarith : 0 ≤ p + 4) (not_lt.1 hc)
  linarith

/-- `∂_p F_p' > 0` at the zero of `F_p'`. -/
lemma Fd_deriv_exponent {p a : ℝ} (hp : 1 ≤ p) (h0 : 1 / 2 < a) (h1 : a < 1) (hz : Fd p a = 0) :
    0 < deriv (fun p => Fd p a) p := by
  have ha : 0 < a := by linarith
  have hap : 0 < a ^ (p + 3) := Real.rpow_pos_of_pos ha _
  have hEz : Psi p ((1 - a) / a) = 0 := by
    rw [Fd_eq ha h1] at hz
    exact (mul_eq_zero.1 hz).resolve_left (neg_ne_zero.2 hap.ne')
  obtain ⟨d, hd, hE⟩ := Psi_deriv_exponent hp (div_pos (by linarith) ha : 0 < (1 - a) / a) (by rw [div_lt_one ha]; linarith) hEz
  have d1 : HasDerivAt (fun p : ℝ => -(a ^ (p + 3))) (-(a ^ (p + 3) * Real.log a)) p :=
    ((((hasDerivAt_id' p).add_const 3).const_rpow ha).congr_deriv (by ring)).neg
  have hF : HasDerivAt (fun p => Fd p a) (-(a ^ (p + 3)) * d) p := by
    have h := d1.mul hE
    rw [hEz, mul_zero, zero_add] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun q => Fd_eq ha h1)
  rw [hF.deriv]
  nlinarith

/-- The local analytic function through `α p`, also for `p = 1`. -/
lemma local_ext {α : ℝ → ℝ} (hα : IsSplit α) {p : ℝ} (hp : 1 ≤ p) :
    ∃ ψ : ℝ → ℝ, AnalyticAt ℝ ψ p ∧ 0 < deriv ψ p ∧ (∀ᶠ q in 𝓝 p, Fd q (ψ q) = 0) ∧ ∀ᶠ q in 𝓝 p, 1 ≤ q → ψ q = α q := by
  obtain ⟨h1, h2, h3, hneg, -, -⟩ := spec hα hp
  have hF := Fd_analyticAt (p := p) (by linarith : 0 < α p) h2
  obtain ⟨ψ, hψ, hψ0, hψz, -⟩ := implicit_analytic hF h3 hneg.ne
  refine ⟨ψ, hψ, ?_, hψz, ?_⟩
  · have h := implicit_deriv (f := fun v : ℝ × ℝ => Fd v.1 v.2) (by rw [hψ0]; exact hF.differentiableAt) hψ.differentiableAt hψz
    have hpos := Fd_deriv_exponent hp (by linarith) h2 h3
    have hneg' : deriv (fun u => Fd p u) (α p) < 0 := hneg
    simp only [hψ0] at h
    by_contra hc
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hc) hneg'.le]
  · have hr : ∀ᶠ e in 𝓝 p, ψ e ∈ Ioo (1 / 2 : ℝ) 1 :=
      hψ.continuousAt.eventually_mem (by rw [hψ0]; exact Ioo_mem_nhds (by linarith) h2)
    filter_upwards [hψz, hr] with e he hr he1
    exact eq_of_zero hα he1 hr.1.le hr.2 he

/-- `β` is an analytic extension of `α` to a neighbourhood of `[1, ∞)`. -/
def Ext (α β : ℝ → ℝ) : Prop :=
  (∀ p, 1 ≤ p → β p = α p) ∧ ∀ p, 1 ≤ p → AnalyticAt ℝ β p ∧ 0 < deriv β p ∧ ∀ᶠ q in 𝓝 p, Fd q (β q) = 0

lemma exists_ext {α : ℝ → ℝ} (hα : IsSplit α) : ∃ β : ℝ → ℝ, Ext α β := by
  classical
  obtain ⟨ψ, h1, h2, h3, h4⟩ := local_ext hα le_rfl
  refine ⟨fun p => if 1 ≤ p then α p else ψ p, fun p hp => ite_eq_left hp, fun p hp => ?_⟩
  have key : ∀ φ : ℝ → ℝ, AnalyticAt ℝ φ p → 0 < deriv φ p → (∀ᶠ q in 𝓝 p, Fd q (φ q) = 0) →
      φ =ᶠ[𝓝 p] (fun p => if 1 ≤ p then α p else ψ p) → AnalyticAt ℝ (fun p => if 1 ≤ p then α p else ψ p) p ∧
        0 < deriv (fun p => if 1 ≤ p then α p else ψ p) p ∧ ∀ᶠ q in 𝓝 p, Fd q ((fun p => if 1 ≤ p then α p else ψ p) q) = 0 := by
    intro φ a1 a2 a3 a4
    refine ⟨a1.congr a4, by rwa [← a4.deriv_eq], ?_⟩
    filter_upwards [a3, a4] with q b1 b2
    rw [← b2]; exact b1
  rcases eq_or_lt_of_le hp with h | h
  · subst h
    refine key ψ h1 h2 h3 ?_
    filter_upwards [h4] with q hq
    by_cases hq1 : 1 ≤ q
    · simp only [hq1, ite_true]; exact hq hq1
    · simp only [hq1, ite_false]
  · obtain ⟨φ, a1, a2, a3, a4⟩ := local_ext hα hp
    refine key φ a1 a2 a3 ?_
    filter_upwards [a4, lt_mem_nhds h] with q hq hq1
    simp only [hq1.le, ite_true]
    exact hq hq1.le

section ext

variable {α β : ℝ → ℝ}

lemma Ext.continuousOn (h : Ext α β) : ContinuousOn α (Ici 1) := by
  have : ContinuousOn β (Ici 1) := fun p hp => (h.2 p hp).1.continuousAt.continuousWithinAt
  exact this.congr fun p hp => (h.1 p hp).symm

lemma Ext.eventuallyEq (h : Ext α β) {p : ℝ} (hp : 1 < p) : β =ᶠ[𝓝 p] α := by
  filter_upwards [lt_mem_nhds hp] with q hq
  exact h.1 q hq.le

lemma Ext.analytic (h : Ext α β) {p : ℝ} (hp : 1 < p) : AnalyticAt ℝ α p := (h.2 p hp.le).1.congr (h.eventuallyEq hp)

lemma Ext.deriv_pos (h : Ext α β) {p : ℝ} (hp : 1 < p) : 0 < deriv α p := by
  rw [← (h.eventuallyEq hp).deriv_eq]
  exact (h.2 p hp.le).2.1

lemma Ext.strictMono (h : Ext α β) : StrictMonoOn α (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) h.continuousOn fun p hp => ?_
  rw [interior_Ici] at hp
  exact h.deriv_pos hp

end ext

lemma alpha_one {α : ℝ → ℝ} (hα : IsSplit α) : α 1 = 2 / 3 := by
  refine (eq_of_zero hα le_rfl (by norm_num) (by norm_num) ?_).symm
  unfold Fd
  norm_num

lemma F_hasDerivAt {p a : ℝ} (hp : 1 ≤ p) (h0 : 0 < a) (h1 : a < 1) : HasDerivAt (F 5 p) (Fd p a / 24) a := by
  rw [F_eq_G' hp]
  exact (G_hasDerivAt h0 h1).div_const 24

lemma F_deriv2 {p a : ℝ} (hp : 1 ≤ p) (h0 : 0 < a) (h1 : a < 1) : deriv (deriv (F 5 p)) a = deriv (Fd p) a / 24 := by
  have : deriv (F 5 p) =ᶠ[𝓝 a] fun a => Fd p a / 24 := by
    filter_upwards [Ioo_mem_nhds h0 h1] with y hy
    exact (F_hasDerivAt hp hy.1 hy.2).deriv
  rw [this.deriv_eq, deriv_div_const]

/-- `3/4 < α_p` for `p = 8/5`. -/
lemma alpha_eight_fifth {α : ℝ → ℝ} (hα : IsSplit α) : 3 / 4 < α (8 / 5) := by
  have hr : (1 / 3 : ℝ) ^ (8 / 5 - 1 : ℝ) < 8 / 15 := by
    have h0 : 0 < (1 / 3 : ℝ) ^ (8 / 5 - 1 : ℝ) := by positivity
    refine lt_of_pow_lt_pow_left₀ 5 (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : ((8 / 5 - 1 : ℝ) * ((5 : ℕ) : ℝ)) = ((3 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_natCast]
    norm_num
  have hneg : Psi (8 / 5) (1 / 3) < 0 := by
    unfold Psi pA pK
    norm_num at hr ⊢
    linarith
  have hpos : 0 < Fd (8 / 5) (3 / 4) := by
    rw [Fd_eq (by norm_num) (by norm_num), show ((1 : ℝ) - 3 / 4) / (3 / 4) = 1 / 3 by norm_num]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (Real.rpow_pos_of_pos (by norm_num) _)) hneg
  obtain ⟨h1, h2, h3, -, -, h5⟩ := spec hα (by norm_num : (1 : ℝ) ≤ 8 / 5)
  by_contra hc
  rcases eq_or_lt_of_le (not_lt.1 hc) with h | h
  · rw [h] at h3; linarith
  · linarith [h5 (3 / 4) h (by norm_num)]

end PowersFive.Sz

namespace PowersFive

open Set Sz Powers

/-- Lemma 2.3. -/
theorem splitFive : SplitFive := by
  refine ⟨fun p hp => ?_, fun α hα => ?_⟩
  · obtain ⟨β, h1, h2, -, -, h4, h5⟩ := exists_split hp
    refine ⟨β, ⟨⟨by linarith, h2.le⟩, fun a ha => ?_⟩, fun a ha => ?_⟩
    · rw [F_eq_G hp, F_eq_G hp]
      by_cases hne : a = β
      · rw [hne]
      · linarith [G_lt_of_zero hp h1 h2 h4 h5 ha hne]
    · by_contra hne
      have := ha.2 β ⟨by linarith, h2.le⟩
      rw [F_eq_G hp, F_eq_G hp] at this
      linarith [G_lt_of_zero hp h1 h2 h4 h5 ha.1 hne]
  · obtain ⟨β, hβ⟩ := exists_ext hα
    refine ⟨alpha_one hα, hβ.continuousOn, fun p hp => hβ.analytic hp, fun p hp => ?_, hβ.strictMono, fun p hp => ?_⟩
    · exact (alpha_eight_fifth hα).trans_le (hβ.strictMono.monotoneOn (mem_Ici.2 (by norm_num)) (mem_Ici.2 (by linarith)) hp)
    · obtain ⟨h1, h2, h3, hneg, -, -⟩ := spec hα hp
      refine ⟨h1, h2, ?_, fun h => hβ.deriv_pos h⟩
      rw [F_deriv2 hp (by linarith) h2]
      linarith

/-- Lemma 2.3 with the end point `p = 1`. -/
theorem splitFiveFull : SplitFiveFull := by
  refine ⟨splitFive.1, fun α hα => ?_⟩
  obtain ⟨h1, -, -, h4, -, h6⟩ := splitFive.2 α hα
  obtain ⟨β, hβ⟩ := exists_ext hα
  have hβα : EqOn α β (Ici 1) := fun p hp => (hβ.1 p hp).symm
  refine ⟨h1, ?_, h4, fun p hp => ⟨(h6 p hp).2.1, (h6 p hp).2.2.1, ?_⟩⟩
  · have : AnalyticOn ℝ β (Ici 1) := fun p hp => (hβ.2 p hp).1.analyticWithinAt
    exact this.congr hβα
  · rw [derivWithin_congr hβα (hβα hp), (hβ.2 p hp).1.differentiableAt.derivWithin (uniqueDiffOn_Ici 1 p hp)]
    exact (hβ.2 p hp).2.1

end PowersFive
