import Three.Sizes.Rule

/-!
# The function `αh(p, h)` and its uniform properties
-/

namespace Three

open Set Filter Topology

/-- A property that holds near every point of `K × {0}` holds for all small `h` uniformly on the compact set `K`. -/
lemma unif {Y : Type*} [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K) {P : Y → ℝ → Prop}
    (h : ∀ y ∈ K, ∀ᶠ z : Y × ℝ in 𝓝 (y, 0), P z.1 z.2) : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ K, P y t := by
  refine hK.eventually_forall_of_forall_eventually (P := fun t y => P y t) fun y hy => ?_
  exact (continuous_swap.tendsto ((0 : ℝ), y)).eventually (h y hy)

/-- `D` as a function of `((p, h), u)` -/
noncomputable def Phi (v : (ℝ × ℝ) × ℝ) : ℝ := Dp v.1.1 v.2 v.1.2

/-- The set in which `D` is analytic and decreasing in `u`. -/
def Good : Set ((ℝ × ℝ) × ℝ) := {v | AnalyticAt ℝ Phi v ∧ fderiv ℝ Phi v (0, 1) < 0 ∧ 1 / 2 < v.2 ∧ v.2 < 1}

lemma hasDerivAt_Phi {v : ℝ × ℝ} {u : ℝ} (h : AnalyticAt ℝ Phi (v, u)) :
    HasDerivAt (fun u => Dp v.1 u v.2) (fderiv ℝ Phi (v, u) (0, 1)) u :=
  HasFDerivAt.comp_hasDerivAt (l := Phi) (f := fun u : ℝ => (v, u)) u h.differentiableAt.hasFDerivAt
    ((hasDerivAt_const u v).prodMk (hasDerivAt_id' u))

lemma good_nhds {p a : ℝ} (hp : 1 < p) (h0 : 2 / 3 < a) (h1 : a < 1) (hz : Fd p a = 0) : Good ∈ 𝓝 ((p, (0 : ℝ)), a) := by
  have ha0 : 0 < a := by linarith
  have ha : AnalyticAt ℝ Phi ((p, 0), a) := by unfold Phi; exact Dp_analyticAt ha0 h1
  have hneg : fderiv ℝ Phi ((p, 0), a) (0, 1) < 0 := by
    have h2 : HasDerivAt (fun u => Dp p u 0) _ a := hasDerivAt_Phi (v := (p, 0)) ha
    rw [← h2.deriv]
    have : (fun u => Dp p u 0) =ᶠ[𝓝 a] Fd p := by
      filter_upwards [Ioo_mem_nhds (by linarith : 0 < a) h1] with y hy
      exact Dp_zero hy.1 hy.2
    rw [this.deriv_eq]
    exact Fd_deriv_neg hp h0.le h1 hz
  have hc : ContinuousAt (fun v => fderiv ℝ Phi v (0, 1)) ((p, 0), a) :=
    ha.fderiv.continuousAt.clm_apply continuousAt_const
  have hs : ContinuousAt (fun v : (ℝ × ℝ) × ℝ => v.2) ((p, 0), a) := continuousAt_snd
  have ha2 : 1 / 2 < a := by linarith
  exact (ha.eventually_analyticAt.and ((hc.eventually (gt_mem_nhds hneg)).and
    ((hs.eventually (lt_mem_nhds ha2)).and (hs.eventually (gt_mem_nhds h1)))))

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

lemma exists_hat {α : ℝ → ℝ} (hα : IsSplit α) {P₀ P : ℝ} (h1 : 1 < P₀) :
    ∃ (r : ℝ) (αh : ℝ × ℝ → ℝ), 0 < r ∧ (∀ p ∈ Icc P₀ P, ∀ u, |u - α p| < r → 1 / 2 < u ∧ u < 1) ∧
      (∀ p ∈ Icc P₀ P, ∀ h, |h| < r → StrictAntiOn (fun u => Dp p u h) {u | |u - α p| < r}) ∧
      ∀ p ∈ Icc P₀ P, AnalyticAt ℝ αh (p, 0) ∧
        ∀ᶠ v : ℝ × ℝ in 𝓝 (p, 0), |αh v - α v.1| < r ∧ Dp v.1 (αh v) v.2 = 0 ∧ αh (v.1, 0) = α v.1 := by
  have hgt : ∀ p ∈ Icc P₀ P, 1 < p := fun p hp => h1.trans_le hp.1
  have hαc : ∀ p, 1 < p → ContinuousAt α p := fun p hp => ((splitMonotone α hα).1 p hp).continuousAt
  set K : Set ((ℝ × ℝ) × ℝ) := (fun p => ((p, (0 : ℝ)), α p)) '' Icc P₀ P with hK
  have hKc : IsCompact K := by
    refine isCompact_Icc.image_of_continuousOn fun p hp => ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_id.prodMk continuousAt_const).prodMk (hαc p (hgt p hp))
  have hKG : K ⊆ interior Good := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨a1, a2, a3, -, -⟩ := hα.spec (hgt p hp)
    exact mem_interior_iff_mem_nhds.2 (good_nhds (hgt p hp) a1 a2 a3)
  obtain ⟨ρ, hρ, hthick⟩ := hKc.exists_thickening_subset_open isOpen_interior hKG
  have hgood : ∀ p ∈ Icc P₀ P, ∀ p' h u, |p' - p| < ρ → |h| < ρ → |u - α p| < ρ → ((p', h), u) ∈ Good := by
    intro p hp p' h u a1 a2 a3
    refine interior_subset (hthick (Metric.mem_thickening_iff.2 ⟨_, ⟨p, hp, rfl⟩, ?_⟩))
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
    exact ⟨⟨a1, a2⟩, a3⟩
  classical
  set r : ℝ := ρ / 2 with hr
  have hr0 : 0 < r := by positivity
  set αh : ℝ × ℝ → ℝ := fun v => if h : ∃ u, |u - α v.1| < r ∧ Dp v.1 u v.2 = 0 then h.choose else 0 with hαh
  refine ⟨r, αh, hr0, ?_, ?_, ?_⟩
  · intro p hp u hu
    have := hgood p hp p 0 u (by simpa) (by simpa) (by linarith)
    exact ⟨this.2.2.1, this.2.2.2⟩
  · intro p hp h hh
    exact anti_of_good fun u hu => hgood p hp p h u (by simpa) (by linarith) (by linarith)
  · intro p hp
    have hp1 := hgt p hp
    obtain ⟨a1, a2, a3, -, -⟩ := hα.spec hp1
    have hG : ((p, (0 : ℝ)), α p) ∈ Good := hgood p hp p 0 (α p) (by simpa) (by simpa) (by simpa)
    have hz : Phi ((p, 0), α p) = 0 := by
      show Dp p (α p) 0 = 0
      rw [Dp_zero (by linarith) a2, a3]
    obtain ⟨ψ, hψ, hψ0, hψz, -⟩ := implicit_analytic hG.1 hz (by
      have h2 : HasDerivAt (fun u => Phi ((p, 0), u)) _ (α p) := hasDerivAt_Phi (v := (p, 0)) hG.1
      rw [h2.deriv]
      exact hG.2.1.ne)
    have hα1 : ContinuousAt (fun v : ℝ × ℝ => α v.1) (p, 0) :=
      ContinuousAt.comp (g := α) (f := Prod.fst) (hαc p hp1) continuousAt_fst
    have hclose : ∀ᶠ v in 𝓝 (p, (0 : ℝ)), |ψ v - α v.1| < r := by
      have : ContinuousAt (fun v => |ψ v - α v.1|) (p, (0 : ℝ)) := (hψ.continuousAt.sub hα1).abs
      exact this.eventually (gt_mem_nhds (by simpa [hψ0] using hr0))
    have hαp : ∀ᶠ v in 𝓝 (p, (0 : ℝ)), |α v.1 - α p| < r := by
      have : ContinuousAt (fun v : ℝ × ℝ => |α v.1 - α p|) (p, (0 : ℝ)) := (hα1.sub continuousAt_const).abs
      exact this.eventually (gt_mem_nhds (by simpa using hr0))
    have hpp : ∀ᶠ v in 𝓝 (p, (0 : ℝ)), |v.1 - p| < ρ := by
      have : ContinuousAt (fun v : ℝ × ℝ => |v.1 - p|) (p, (0 : ℝ)) := (continuousAt_fst.sub continuousAt_const).abs
      exact this.eventually (gt_mem_nhds (by simpa using hρ))
    have hhh : ∀ᶠ v in 𝓝 (p, (0 : ℝ)), |v.2| < ρ := by
      have : ContinuousAt (fun v : ℝ × ℝ => |v.2|) (p, (0 : ℝ)) := continuousAt_snd.abs
      exact this.eventually (gt_mem_nhds (by simpa using hρ))
    have heq : ∀ᶠ v in 𝓝 (p, (0 : ℝ)), αh v = ψ v ∧ |αh v - α v.1| < r ∧ Dp v.1 (αh v) v.2 = 0 := by
      filter_upwards [hψz, hclose, hαp, hpp, hhh] with v b1 b2 b3 b4 b5
      have hex : ∃ u, |u - α v.1| < r ∧ Dp v.1 u v.2 = 0 := ⟨ψ v, b2, b1⟩
      have hv : αh v = hex.choose := by rw [hαh]; exact dite_eq_left hex
      have hs := hex.choose_spec
      rw [← hv] at hs
      have hanti := anti_of_good (p := v.1) (h := v.2) (a := α v.1) (r := r) fun u hu =>
        hgood p hp v.1 v.2 u b4 b5 (by
          calc |u - α p| = |(u - α v.1) + (α v.1 - α p)| := by ring_nf
            _ ≤ |u - α v.1| + |α v.1 - α p| := abs_add_le _ _
            _ < ρ := by linarith)
      refine ⟨hanti.injOn hs.1 b2 ?_, hs⟩
      exact hs.2.trans b1.symm
    have hana : AnalyticAt ℝ αh (p, 0) := hψ.congr (heq.mono fun v hv => hv.1.symm)
    refine ⟨hana, ?_⟩
    have hαh0 : αh (p, 0) = α p := by rw [heq.self_of_nhds.1, hψ0]
    have hproj : Tendsto (fun v : ℝ × ℝ => (v.1, (0 : ℝ))) (𝓝 (p, 0)) (𝓝 (p, 0)) :=
      (continuous_fst.prodMk continuous_const).tendsto' _ _ rfl
    have hrange : ∀ᶠ v in 𝓝 (p, (0 : ℝ)), αh v ∈ Ioo (1 / 2 : ℝ) 1 :=
      hana.continuousAt.eventually_mem (by rw [hαh0]; exact Ioo_mem_nhds (by linarith) a2)
    have hgt1 : ∀ᶠ v in 𝓝 (p, (0 : ℝ)), 1 < v.1 := continuousAt_fst.eventually (lt_mem_nhds hp1)
    filter_upwards [heq, hproj.eventually heq, hproj.eventually hrange, hgt1] with v b1 b2 b3 b4
    refine ⟨b1.2.1, b1.2.2, hα.eq_of_zero b4 b3.1.le b3.2 ?_⟩
    rw [← Dp_zero (by linarith [b3.1]) b3.2]
    exact b2.2.2

/-- Taylor expansion of first order in the second variable, uniformly near a point. -/
lemma taylor_local {g : ℝ × ℝ → ℝ} {p : ℝ} (hg : AnalyticAt ℝ g (p, 0)) :
    ∃ C : ℝ, ∀ᶠ v : ℝ × ℝ in 𝓝 (p, 0), |g v - g (v.1, 0) - v.2 * fderiv ℝ g (v.1, 0) (0, 1)| ≤ C * v.2 ^ 2 := by
  have hγ : AnalyticAt ℝ (fun v => fderiv ℝ g v (0, 1)) (p, 0) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).analyticAt _).comp hg.fderiv
  obtain ⟨L, s, hs, hL⟩ := (hγ.contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hs hg.eventually_analyticAt)
  refine ⟨L, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (p, (0 : ℝ)) hr] with v hv
  have hmem : ∀ t ∈ uIcc 0 v.2, (v.1, t) ∈ Metric.ball (p, (0 : ℝ)) r := by
    intro t ht
    simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff] at hv ⊢
    have := abs_sub_left_of_mem_uIcc ht
    simp only [sub_zero] at this
    exact ⟨hv.1, this.trans_lt hv.2⟩
  have hder : ∀ t ∈ uIcc 0 v.2, HasDerivWithinAt (fun t => g (v.1, t) - t * fderiv ℝ g (v.1, 0) (0, 1))
      (fderiv ℝ g (v.1, t) (0, 1) - fderiv ℝ g (v.1, 0) (0, 1)) (uIcc 0 v.2) t := by
    intro t ht
    have h1 : AnalyticAt ℝ g (v.1, t) := (hball (hmem t ht)).2
    have h2 : HasDerivAt (fun t => g (v.1, t)) (fderiv ℝ g (v.1, t) (0, 1)) t :=
      HasFDerivAt.comp_hasDerivAt (l := g) (f := fun t : ℝ => (v.1, t)) t h1.differentiableAt.hasFDerivAt
        ((hasDerivAt_const t v.1).prodMk (hasDerivAt_id' t))
    have h3 := h2.sub ((hasDerivAt_id' t).mul_const (fderiv ℝ g (v.1, 0) (0, 1)))
    rw [one_mul] at h3
    exact h3.hasDerivWithinAt
  have hbd : ∀ t ∈ uIcc 0 v.2, ‖fderiv ℝ g (v.1, t) (0, 1) - fderiv ℝ g (v.1, 0) (0, 1)‖ ≤ L * |v.2| := by
    intro t ht
    have h1 := hL.dist_le_mul _ (hball (hmem t ht)).1 _ (hball (hmem 0 left_mem_uIcc)).1
    rw [dist_eq_norm] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ L.2)
    have := abs_sub_left_of_mem_uIcc ht
    simpa [Prod.dist_eq, Real.dist_eq] using this
  have := (convex_uIcc 0 v.2).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd left_mem_uIcc right_mem_uIcc
  simp only [zero_mul, sub_zero, Real.norm_eq_abs] at this
  calc _ = |g (v.1, v.2) - v.2 * fderiv ℝ g (v.1, 0) (0, 1) - g (v.1, 0)| := by congr 1; ring
    _ ≤ L * |v.2| * |v.2| := this
    _ = L * v.2 ^ 2 := by rw [mul_assoc, abs_mul_abs_self]; ring

lemma taylor_unif {g : ℝ × ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K) (hg : ∀ p ∈ K, AnalyticAt ℝ g (p, 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝 (0 : ℝ), ∀ p ∈ K, |g (p, h) - g (p, 0) - h * fderiv ℝ g (p, 0) (0, 1)| ≤ C * h ^ 2 := by
  refine hK.induction_on (p := fun K => ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝 (0 : ℝ), ∀ p ∈ K,
    |g (p, h) - g (p, 0) - h * fderiv ℝ g (p, 0) (0, 1)| ≤ C * h ^ 2) ⟨0, le_rfl, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨C, hC, h⟩
    exact ⟨C, hC, h.mono fun x hx p hp => hx p (hst hp)⟩
  · rintro s t ⟨C, hC, h⟩ ⟨C', hC', h'⟩
    refine ⟨C + C', by positivity, ?_⟩
    filter_upwards [h, h'] with x hx hx' p hp
    rcases hp with hp | hp
    · exact (hx p hp).trans (by nlinarith [mul_nonneg hC' (sq_nonneg x)])
    · exact (hx' p hp).trans (by nlinarith [mul_nonneg hC (sq_nonneg x)])
  · intro p hp
    obtain ⟨C, hC⟩ := taylor_local (hg p hp)
    rw [nhds_prod_eq, eventually_prod_iff] at hC
    obtain ⟨pa, ha, pb, hb, hab⟩ := hC
    refine ⟨{x | pa x}, mem_nhdsWithin_of_mem_nhds ha, |C|, abs_nonneg _, ?_⟩
    filter_upwards [hb] with h hh q hq
    exact (hab hq hh).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg h))

end Three
