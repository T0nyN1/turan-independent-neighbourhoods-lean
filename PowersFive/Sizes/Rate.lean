import PowersFive.Sizes.Hat
import PowersFive.Sizes.Rule
import Powers.Sizes.Rate

/-!
# Lemma 2.4 without the expansion of the maximum

`sizes : Sizes`, adapted from `Powers/Sizes/Rate.lean`; the interval is `[1, P]`.
-/

namespace PowersFive.Sz

open Set Filter Topology
open Powers.Sz (Nearest unif taylor_unif implicit_deriv)

lemma Hp_continuousAt {X : Type*} [TopologicalSpace X] {A U H : X → ℝ} {x : X} (hA : ContinuousAt A x) (hU : ContinuousAt U x)
    (hH : ContinuousAt H x) (h : 0 < A x) : ContinuousAt (fun y => Hp (A y) (U y) (H y)) x := by
  have r1 : ContinuousAt (fun y => (1 - U y) ^ A y) x := (continuousAt_const.sub hU).rpow hA (Or.inr h)
  have r2 : ContinuousAt (fun y => (U y - 3 * H y) ^ A y) x := (hU.sub (continuousAt_const.mul hH)).rpow hA (Or.inr h)
  have r3 : ContinuousAt (fun y => (1 - U y - 2 * H y) ^ A y) x :=
    ((continuousAt_const.sub hU).sub (continuousAt_const.mul hH)).rpow hA (Or.inr h)
  have r4 : ContinuousAt (fun y => (U y - H y) ^ A y) x := (hU.sub hH).rpow hA (Or.inr h)
  unfold Hp
  fun_prop

/-- A size that is at least as good as one close to `α_p n` is itself close to `α_p n`, uniformly in `p`. -/
lemma concentration {α β : ℝ → ℝ} (hα : IsSplit α) (hβ : Ext α β) {P r : ℝ} (hr : 0 < r) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ x ∈ Icc 1 P ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), |x.2.2 - β x.1| ≤ |h| →
      Hp x.1 x.2.2 h ≤ Hp x.1 x.2.1 h → |x.2.1 - β x.1| < r := by
  refine unif (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    (P := fun (x : ℝ × ℝ × ℝ) h => |x.2.2 - β x.1| ≤ |h| → Hp x.1 x.2.2 h ≤ Hp x.1 x.2.1 h → |x.2.1 - β x.1| < r) ?_
  rintro ⟨p, u, u'⟩ ⟨hp, hu, hu'⟩
  simp only at hp hu hu'
  obtain ⟨a1, a2, a3, -, a4, a5⟩ := spec hα hp.1
  rw [← hβ.1 p hp.1] at a1 a2 a3 a4 a5
  have cp : ContinuousAt (fun z : (ℝ × ℝ × ℝ) × ℝ => z.1.1) ((p, u, u'), 0) := by fun_prop
  have cu : ContinuousAt (fun z : (ℝ × ℝ × ℝ) × ℝ => z.1.2.1) ((p, u, u'), 0) := by fun_prop
  have cu' : ContinuousAt (fun z : (ℝ × ℝ × ℝ) × ℝ => z.1.2.2) ((p, u, u'), 0) := by fun_prop
  have ch : ContinuousAt (fun z : (ℝ × ℝ × ℝ) × ℝ => z.2) ((p, u, u'), 0) := by fun_prop
  have cβ : ContinuousAt (fun z : (ℝ × ℝ × ℝ) × ℝ => β z.1.1) ((p, u, u'), 0) :=
    ContinuousAt.comp (g := β) (f := fun z : (ℝ × ℝ × ℝ) × ℝ => z.1.1) (hβ.2 p hp.1).1.continuousAt cp
  by_cases hc : |u - β p| < r
  · filter_upwards [(cu.sub cβ).abs.eventually (gt_mem_nhds hc)] with z hz _ _
    exact hz
  by_cases hc' : u' = β p
  · have hu0 : u ≠ β p := fun h => hc (by rw [h, sub_self, abs_zero]; exact hr)
    have hlt : Hp p u 0 < Hp p u' 0 := by
      have e : ∀ x, Hp p x 0 = G p x := fun x => congrFun (Hp_zero p) x
      rw [e, e, hc']
      exact G_lt_of_zero hp.1 a1 a2 a4 a5 hu hu0
    have hp0 : 0 < p := by linarith [hp.1]
    have c1 := Hp_continuousAt cp cu ch hp0
    have c2 := Hp_continuousAt cp cu' ch hp0
    filter_upwards [c1.eventually_lt c2 hlt] with z hz _ h2
    exact absurd h2 (not_le.2 hz)
  · have hlt : |(0 : ℝ)| < |u' - β p| := by rw [abs_zero]; exact abs_pos.2 (sub_ne_zero.2 hc')
    filter_upwards [ch.abs.eventually_lt (cu'.sub cβ).abs hlt] with z hz h1 _
    exact absurd h1 (not_le.2 hz)

/-- The coefficient `γ_p`. -/
noncomputable def gam (p a : ℝ) : ℝ := -(deriv (fun u => deriv (fun h => Hp p u h) 0) a / deriv (deriv fun u => Hp p u 0) a)

lemma hat_deriv {η : ℝ × ℝ → ℝ} {p a : ℝ} (a0 : 0 < a) (a1 : a < 1) (hneg : deriv (Fd p) a < 0) (ha : AnalyticAt ℝ η (p, 0))
    (h0 : η (p, 0) = a) (hz : ∀ᶠ v : ℝ × ℝ in 𝓝 (p, 0), Dp v.1 (η v) v.2 = 0) :
    fderiv ℝ η (p, 0) (0, 1) = gam p a := by
  unfold gam
  rw [← Dp_deriv a0 a1, Hp_deriv2 a0 a1]
  have hψ : HasDerivAt (fun h => η (p, h)) (fderiv ℝ η (p, 0) (0, 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := η) (f := fun h : ℝ => (p, h)) 0 ha.differentiableAt.hasFDerivAt
      ((hasDerivAt_const (0 : ℝ) p).prodMk (hasDerivAt_id' (0 : ℝ)))
  have hD : DifferentiableAt ℝ (fun v : ℝ × ℝ => Dp p v.2 v.1) (0, η (p, 0)) := by
    rw [h0]
    exact (Dp_analyticAt' (P := fun _ => p) (U := fun v : ℝ × ℝ => v.2) (H := fun v : ℝ × ℝ => v.1) analyticAt_const analyticAt_snd
      analyticAt_fst rfl a0 a1).differentiableAt
  have hz' : ∀ᶠ h in 𝓝 (0 : ℝ), Dp p (η (p, h)) h = 0 :=
    ((by fun_prop : Continuous fun h : ℝ => (p, h)).tendsto 0).eventually hz
  have h := implicit_deriv (f := fun v : ℝ × ℝ => Dp p v.2 v.1) (ψ := fun h => η (p, h)) hD hψ.differentiableAt hz'
  simp only [h0, hψ.deriv] at h
  have hev : (fun u => Dp p u 0) =ᶠ[𝓝 a] Fd p := by
    filter_upwards [Ioo_mem_nhds a0 a1] with y hy
    exact Dp_zero hy.1 hy.2
  rw [hev.deriv_eq] at h
  rw [← neg_div, eq_div_iff hneg.ne]
  linarith

theorem sizes_aux : Sizes := by
  intro α hα P hP
  obtain ⟨β, hβ⟩ := exists_ext hα
  obtain ⟨r, η, hr, hwin, hanti, hloc⟩ := exists_hat hα hβ P
  have h0 : ∀ p ∈ Icc 1 P, η (p, 0) = β p := fun p hp => (hloc p hp).2.self_of_nhds.2.2
  have hKc : IsCompact (Icc 1 P) := isCompact_Icc
  have hspec : ∀ p ∈ Icc 1 P, 2 / 3 ≤ β p ∧ β p < 1 ∧ deriv (Fd p) (β p) < 0 := by
    intro p hp
    obtain ⟨a1, a2, -, a4, -, -⟩ := spec hα hp.1
    rw [hβ.1 p hp.1]
    exact ⟨a1, a2, a4⟩
  have hγ : ∀ p ∈ Icc 1 P, fderiv ℝ η (p, 0) (0, 1) = gam p (β p) := by
    intro p hp
    obtain ⟨a1, a2, a4⟩ := hspec p hp
    exact hat_deriv (by linarith) a2 a4 (hloc p hp).1 (h0 p hp) ((hloc p hp).2.mono fun v hv => hv.2.1)
  -- uniform statements for small `h`
  have e1 : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ p ∈ Icc 1 P, |η (p, h) - β p| < r ∧ Dp p (η (p, h)) h = 0 :=
    unif hKc (P := fun p h => |η (p, h) - β p| < r ∧ Dp p (η (p, h)) h = 0) fun p hp =>
      (hloc p hp).2.mono fun v hv => ⟨hv.1, hv.2.1⟩
  have e2 := concentration hα hβ (P := P) (half_pos hr)
  obtain ⟨C, hC, e3⟩ := taylor_unif hKc fun p hp => (hloc p hp).1
  have e4 : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ p ∈ Icc 1 P, AnalyticAt ℝ η (p, h) ∧ 0 < fderiv ℝ η (p, h) (1, 0) := by
    refine unif hKc (P := fun p h => AnalyticAt ℝ η (p, h) ∧ 0 < fderiv ℝ η (p, h) (1, 0)) fun p hp => ?_
    have ha := (hloc p hp).1
    have hd : HasDerivAt (fun q => η (q, 0)) (fderiv ℝ η (p, 0) (1, 0)) p :=
      HasFDerivAt.comp_hasDerivAt (l := η) (f := fun q : ℝ => (q, (0 : ℝ))) p ha.differentiableAt.hasFDerivAt
        ((hasDerivAt_id' p).prodMk (hasDerivAt_const p (0 : ℝ)))
    have hev : (fun q => η (q, 0)) =ᶠ[𝓝 p] β := by
      have := ((by fun_prop : Continuous fun q : ℝ => (q, (0 : ℝ))).tendsto p).eventually (hloc p hp).2
      exact this.mono fun q hq => hq.2.2
    have hpos : 0 < fderiv ℝ η (p, 0) (1, 0) := by
      rw [← hd.deriv, hev.deriv_eq]
      exact (hβ.2 p hp.1).2.1
    have hc : ContinuousAt (fun v => fderiv ℝ η v (1, 0)) (p, 0) := ha.fderiv.continuousAt.clm_apply continuousAt_const
    exact ha.eventually_analyticAt.and (hc.eventually (lt_mem_nhds hpos))
  have e5 : ∀ᶠ h in 𝓝 (0 : ℝ), |h| < r / 16 := by
    have : ContinuousAt (fun h : ℝ => |h|) 0 := continuous_abs.continuousAt
    exact this.eventually (gt_mem_nhds (by simpa using hr))
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (e1.and (e2.and (e3.and (e4.and e5)))))
  refine ⟨max N 1, C, η, ?_, fun p hp => (h0 p hp).trans (hβ.1 p hp.1), ?_, ?_, ?_⟩
  · rintro ⟨p, h⟩ ⟨hp, hh⟩
    simp only [mem_singleton_iff] at hh
    subst hh
    exact (hloc p hp).1
  · intro n hn p hp
    obtain ⟨f1, f2, f3, f4, f5⟩ := hN n (le_trans (le_max_left _ _) hn)
    have hn1 : 0 < n := le_trans (le_max_right _ _) hn
    have hn0 : (0 : ℝ) < n := by positivity
    have hh0 : (0 : ℝ) < 1 / n := by positivity
    rw [abs_of_pos hh0] at f5
    refine nearest_rule hn1 hp.1 f5 (hwin p hp) (hanti p hp _ (by rw [abs_of_pos hh0]; linarith)) (f1 p hp).1 (f1 p hp).2 fun m hm => ?_
    obtain ⟨a1, a2, -⟩ := hspec p hp
    set k := ⌈β p * n⌉₊ with hk
    have k1 : β p * n ≤ k := Nat.le_ceil _
    have k2 : (k : ℝ) < β p * n + 1 := Nat.ceil_lt_add_one (by nlinarith)
    have k3 : k ≤ n := Nat.ceil_le.2 (by nlinarith)
    obtain ⟨m2, m3⟩ := (bestSize_iff hn1 hp.1).1 hm
    have hdiv : ∀ j : ℕ, j ≤ n → (j : ℝ) / n ∈ Icc (0 : ℝ) 1 := fun j hj =>
      ⟨by positivity, by rw [div_le_one hn0]; exact_mod_cast hj⟩
    refine f2 (p, (m : ℝ) / n, (k : ℝ) / n) ⟨hp, hdiv m m2, hdiv k k3⟩ ?_ ?_
    · simp only
      rw [abs_of_pos hh0, abs_le]
      have e : (k : ℝ) / n - β p = (k - β p * n) / n := by field_simp
      rw [e]
      constructor
      · have : 0 ≤ ((k : ℝ) - β p * n) / n := div_nonneg (by linarith) hn0.le
        linarith
      · gcongr; linarith
    · exact m3 k k3
  · intro n hn p hp
    obtain ⟨f1, f2, f3, f4, f5⟩ := hN n (le_trans (le_max_left _ _) hn)
    have hn1 : 0 < n := le_trans (le_max_right _ _) hn
    have hn0 : (0 : ℝ) < n := by positivity
    have h2 := f3 p hp
    rw [h0 p hp, hγ p hp] at h2
    rw [← hβ.1 p hp.1]
    change |n * η (p, 1 / n) - (β p * n + gam p (β p))| ≤ C / n
    have e : (n : ℝ) * η (p, 1 / n) - (β p * n + gam p (β p)) = n * (η (p, 1 / n) - β p - 1 / n * gam p (β p)) := by field_simp; ring
    rw [e, abs_mul, abs_of_pos hn0]
    calc (n : ℝ) * |η (p, 1 / n) - β p - 1 / n * gam p (β p)| ≤ n * (C * (1 / n) ^ 2) := by gcongr
      _ = C / n := by field_simp
  · intro n hn
    obtain ⟨f1, f2, f3, f4, f5⟩ := hN n (le_trans (le_max_left _ _) hn)
    have hn1 : 0 < n := le_trans (le_max_right _ _) hn
    have hn0 : (0 : ℝ) < n := by positivity
    have hder : ∀ p ∈ Icc 1 P, HasDerivAt (fun p => n * η (p, 1 / n)) (n * fderiv ℝ η (p, 1 / n) (1, 0)) p := fun p hp =>
      (HasFDerivAt.comp_hasDerivAt (l := η) (f := fun q : ℝ => (q, 1 / (n : ℝ))) p (f4 p hp).1.differentiableAt.hasFDerivAt
        ((hasDerivAt_id' p).prodMk (hasDerivAt_const p (1 / (n : ℝ))))).const_mul (n : ℝ)
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun p hp => (hder p hp).continuousAt.continuousWithinAt) fun p hp => ?_
    have hp' := interior_subset hp
    rw [(hder p hp').deriv]
    exact mul_pos hn0 (f4 p hp').2

end PowersFive.Sz

namespace PowersFive

/-- Lemma 2.4 without the expansion of the maximum. -/
theorem sizes : Sizes := Sz.sizes_aux

end PowersFive
