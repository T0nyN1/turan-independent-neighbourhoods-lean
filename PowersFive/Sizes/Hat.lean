import PowersFive.Sizes.Diff
import Powers.Sizes.Hat

/-!
# The function `η(p, h)` and its uniform properties on `[1, P]`

Adapted from `Powers/Sizes/Hat.lean`; `β` is the analytic extension of `α` beyond the exponent `1`.
-/

namespace PowersFive.Sz

open Set Filter Topology
open Powers.Sz (unif implicit_analytic)

/-- `D` as a function of `((p, h), u)` -/
noncomputable def Phi (v : (ℝ × ℝ) × ℝ) : ℝ := Dp v.1.1 v.2 v.1.2

/-- The set in which `D` is analytic and decreasing in `u`. -/
def Good : Set ((ℝ × ℝ) × ℝ) := {v | AnalyticAt ℝ Phi v ∧ fderiv ℝ Phi v (0, 1) < 0 ∧ 1 / 2 < v.2 ∧ v.2 < 1}

lemma hasDerivAt_Phi {v : ℝ × ℝ} {u : ℝ} (h : AnalyticAt ℝ Phi (v, u)) :
    HasDerivAt (fun u => Dp v.1 u v.2) (fderiv ℝ Phi (v, u) (0, 1)) u :=
  HasFDerivAt.comp_hasDerivAt (l := Phi) (f := fun u : ℝ => (v, u)) u h.differentiableAt.hasFDerivAt
    ((hasDerivAt_const u v).prodMk (hasDerivAt_id' u))

lemma good_nhds {p a : ℝ} (h0 : 1 / 2 < a) (h1 : a < 1) (hd : deriv (Fd p) a < 0) : Good ∈ 𝓝 ((p, (0 : ℝ)), a) := by
  have ha0 : 0 < a := by linarith
  have ha : AnalyticAt ℝ Phi ((p, 0), a) := by unfold Phi; exact Dp_analyticAt ha0 h1
  have hneg : fderiv ℝ Phi ((p, 0), a) (0, 1) < 0 := by
    have h2 : HasDerivAt (fun u => Dp p u 0) _ a := hasDerivAt_Phi (v := (p, 0)) ha
    rw [← h2.deriv]
    have : (fun u => Dp p u 0) =ᶠ[𝓝 a] Fd p := by
      filter_upwards [Ioo_mem_nhds (by linarith : 0 < a) h1] with y hy
      exact Dp_zero hy.1 hy.2
    rw [this.deriv_eq]
    exact hd
  have hc : ContinuousAt (fun v => fderiv ℝ Phi v (0, 1)) ((p, 0), a) :=
    ha.fderiv.continuousAt.clm_apply continuousAt_const
  have hs : ContinuousAt (fun v : (ℝ × ℝ) × ℝ => v.2) ((p, 0), a) := continuousAt_snd
  exact (ha.eventually_analyticAt.and ((hc.eventually (gt_mem_nhds hneg)).and
    ((hs.eventually (lt_mem_nhds h0)).and (hs.eventually (gt_mem_nhds h1)))))

lemma anti_of_good {p h a r : ℝ} (hg : ∀ u, |u - a| < r → ((p, h), u) ∈ Good) :
    StrictAntiOn (fun u => Dp p u h) {u | |u - a| < r} := by
  have hset : {u | |u - a| < r} = Metric.ball a r := by ext u; simp [Real.dist_eq]
  have hd : ∀ u, |u - a| < r → HasDerivAt (fun u => Dp p u h) (fderiv ℝ Phi ((p, h), u) (0, 1)) u :=
    fun u hu => hasDerivAt_Phi (v := (p, h)) (hg u hu).1
  refine strictAntiOn_of_deriv_neg (by rw [hset]; exact convex_ball _ _)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt) fun u hu => ?_
  have hu' := interior_subset hu
  rw [(hd u hu').deriv]
  exact (hg u hu').2.1

lemma exists_hat {α β : ℝ → ℝ} (hα : IsSplit α) (hβ : Ext α β) (P : ℝ) :
    ∃ (r : ℝ) (η : ℝ × ℝ → ℝ), 0 < r ∧ (∀ p ∈ Icc 1 P, ∀ u, |u - β p| < r → 1 / 2 < u ∧ u < 1) ∧
      (∀ p ∈ Icc 1 P, ∀ h, |h| < r → StrictAntiOn (fun u => Dp p u h) {u | |u - β p| < r}) ∧
      ∀ p ∈ Icc 1 P, AnalyticAt ℝ η (p, 0) ∧
        ∀ᶠ v : ℝ × ℝ in 𝓝 (p, 0), |η v - β v.1| < r ∧ Dp v.1 (η v) v.2 = 0 ∧ η (v.1, 0) = β v.1 := by
  have hspec : ∀ p, 1 ≤ p → 2 / 3 ≤ β p ∧ β p < 1 ∧ Fd p (β p) = 0 ∧ deriv (Fd p) (β p) < 0 := by
    intro p hp
    obtain ⟨a1, a2, a3, a4, -, -⟩ := spec hα hp
    rw [hβ.1 p hp]
    exact ⟨a1, a2, a3, a4⟩
  have hβc : ∀ p, 1 ≤ p → ContinuousAt β p := fun p hp => (hβ.2 p hp).1.continuousAt
  set K : Set ((ℝ × ℝ) × ℝ) := (fun p => ((p, (0 : ℝ)), β p)) '' Icc 1 P with hK
  have hKc : IsCompact K := by
    refine isCompact_Icc.image_of_continuousOn fun p hp => ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_id.prodMk continuousAt_const).prodMk (hβc p hp.1)
  have hKG : K ⊆ interior Good := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨a1, a2, a3, a4⟩ := hspec p hp.1
    exact mem_interior_iff_mem_nhds.2 (good_nhds (by linarith) a2 a4)
  obtain ⟨ρ, hρ, hthick⟩ := hKc.exists_thickening_subset_open isOpen_interior hKG
  have hgood : ∀ p ∈ Icc 1 P, ∀ p' h u, |p' - p| < ρ → |h| < ρ → |u - β p| < ρ → ((p', h), u) ∈ Good := by
    intro p hp p' h u a1 a2 a3
    refine interior_subset (hthick (Metric.mem_thickening_iff.2 ⟨_, ⟨p, hp, rfl⟩, ?_⟩))
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
    exact ⟨⟨a1, a2⟩, a3⟩
  classical
  set r : ℝ := ρ / 2 with hr
  have hr0 : 0 < r := by positivity
  set η : ℝ × ℝ → ℝ := fun v => if h : ∃ u, |u - β v.1| < r ∧ Dp v.1 u v.2 = 0 then h.choose else 0 with hη
  refine ⟨r, η, hr0, ?_, ?_, ?_⟩
  · intro p hp u hu
    have := hgood p hp p 0 u (by simpa) (by simpa) (by linarith)
    exact ⟨this.2.2.1, this.2.2.2⟩
  · intro p hp h hh
    exact anti_of_good fun u hu => hgood p hp p h u (by simpa) (by linarith) (by linarith)
  · intro p hp
    obtain ⟨a1, a2, a3, -⟩ := hspec p hp.1
    have hG : ((p, (0 : ℝ)), β p) ∈ Good := hgood p hp p 0 (β p) (by simpa) (by simpa) (by simpa)
    have hz : Phi ((p, 0), β p) = 0 := by
      show Dp p (β p) 0 = 0
      rw [Dp_zero (by linarith) a2, a3]
    obtain ⟨ψ, hψ, hψ0, hψz, -⟩ := implicit_analytic hG.1 hz (by
      have h2 : HasDerivAt (fun u => Phi ((p, 0), u)) _ (β p) := hasDerivAt_Phi (v := (p, 0)) hG.1
      rw [h2.deriv]
      exact hG.2.1.ne)
    have hβ1 : ContinuousAt (fun v : ℝ × ℝ => β v.1) (p, 0) :=
      ContinuousAt.comp (g := β) (f := Prod.fst) (hβc p hp.1) continuousAt_fst
    have hclose : ∀ᶠ v in 𝓝 (p, (0 : ℝ)), |ψ v - β v.1| < r := by
      have : ContinuousAt (fun v => |ψ v - β v.1|) (p, (0 : ℝ)) := (hψ.continuousAt.sub hβ1).abs
      exact this.eventually (gt_mem_nhds (by simpa [hψ0] using hr0))
    have hαp : ∀ᶠ v in 𝓝 (p, (0 : ℝ)), |β v.1 - β p| < r := by
      have : ContinuousAt (fun v : ℝ × ℝ => |β v.1 - β p|) (p, (0 : ℝ)) := (hβ1.sub continuousAt_const).abs
      exact this.eventually (gt_mem_nhds (by simpa using hr0))
    have hpp : ∀ᶠ v in 𝓝 (p, (0 : ℝ)), |v.1 - p| < ρ := by
      have : ContinuousAt (fun v : ℝ × ℝ => |v.1 - p|) (p, (0 : ℝ)) := (continuousAt_fst.sub continuousAt_const).abs
      exact this.eventually (gt_mem_nhds (by simpa using hρ))
    have hhh : ∀ᶠ v in 𝓝 (p, (0 : ℝ)), |v.2| < ρ := by
      have : ContinuousAt (fun v : ℝ × ℝ => |v.2|) (p, (0 : ℝ)) := continuousAt_snd.abs
      exact this.eventually (gt_mem_nhds (by simpa using hρ))
    have hbz : ∀ᶠ v : ℝ × ℝ in 𝓝 (p, (0 : ℝ)), Fd v.1 (β v.1) = 0 :=
      (continuousAt_fst (p := (p, (0 : ℝ)))).eventually (hβ.2 p hp.1).2.2
    have hbr : ∀ᶠ v : ℝ × ℝ in 𝓝 (p, (0 : ℝ)), β v.1 ∈ Ioo (1 / 2 : ℝ) 1 :=
      hβ1.eventually_mem (Ioo_mem_nhds (by simp only; linarith) a2)
    have heq : ∀ᶠ v in 𝓝 (p, (0 : ℝ)), η v = ψ v ∧ |η v - β v.1| < r ∧ Dp v.1 (η v) v.2 = 0 ∧ (v.2 = 0 → η v = β v.1) := by
      filter_upwards [hψz, hclose, hαp, hpp, hhh, hbz, hbr] with v b1 b2 b3 b4 b5 b6 b7
      have hex : ∃ u, |u - β v.1| < r ∧ Dp v.1 u v.2 = 0 := ⟨ψ v, b2, b1⟩
      have hv : η v = hex.choose := by rw [hη]; exact dite_eq_left hex
      have hs := hex.choose_spec
      rw [← hv] at hs
      have hanti := anti_of_good (p := v.1) (h := v.2) (a := β v.1) (r := r) fun u hu =>
        hgood p hp v.1 v.2 u b4 b5 (by
          calc |u - β p| = |(u - β v.1) + (β v.1 - β p)| := by ring_nf
            _ ≤ |u - β v.1| + |β v.1 - β p| := abs_add_le _ _
            _ < ρ := by linarith)
      refine ⟨hanti.injOn hs.1 b2 (hs.2.trans b1.symm), hs.1, hs.2, fun h0 => ?_⟩
      have h5 : Dp v.1 (β v.1) v.2 = 0 := by rw [h0, Dp_zero (by linarith [b7.1]) b7.2, b6]
      exact hanti.injOn hs.1 (show |β v.1 - β v.1| < r by simpa using hr0) (hs.2.trans h5.symm)
    have hana : AnalyticAt ℝ η (p, 0) := hψ.congr (heq.mono fun v hv => hv.1.symm)
    refine ⟨hana, ?_⟩
    have hproj : Tendsto (fun v : ℝ × ℝ => (v.1, (0 : ℝ))) (𝓝 (p, 0)) (𝓝 (p, 0)) :=
      (continuous_fst.prodMk continuous_const).tendsto' _ _ rfl
    filter_upwards [heq, hproj.eventually heq] with v b1 b2
    exact ⟨b1.2.1, b1.2.2.1, b2.2.2.2 rfl⟩

end PowersFive.Sz
