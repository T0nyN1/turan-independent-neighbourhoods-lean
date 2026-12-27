import PowersFive.Sizes.Mono

/-!
# Second derivatives, and a Taylor expansion of second order that is uniform on compact sets
-/

namespace PowersFive.Sz

open Set Filter Topology

section line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma line_hasDerivAt {f : E → ℝ} {x v : E} {t : ℝ} (hf : AnalyticAt ℝ f (x + t • v)) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f (x + t • v) v) t := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • v) v t := by simpa using ((hasDerivAt_id' t).smul_const v).const_add x
  exact HasFDerivAt.comp_hasDerivAt (l := f) t hf.differentiableAt.hasFDerivAt h1

/-- The second derivative along a line. -/
lemma line_deriv2 {f : E → ℝ} {x v : E} (hf : AnalyticAt ℝ f x) :
    deriv (deriv fun t : ℝ => f (x + t • v)) 0 = fderiv ℝ (fderiv ℝ f) x v v := by
  have hc : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    have : Continuous fun t : ℝ => x + t • v := by fun_prop
    exact this.tendsto' _ _ (by simp)
  have hev : deriv (fun t : ℝ => f (x + t • v)) =ᶠ[𝓝 0] fun t => fderiv ℝ f (x + t • v) v := by
    filter_upwards [hc.eventually hf.eventually_analyticAt] with t ht
    exact (line_hasDerivAt ht).deriv
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have h2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (x + (0 : ℝ) • v) := by
    simpa using hf.fderiv.differentiableAt.hasFDerivAt
  have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v)) (fderiv ℝ (fderiv ℝ f) x v) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ f) (0 : ℝ) h2 h1
  simpa using (h3.clm_apply (hasDerivAt_const (0 : ℝ) v)).deriv

end line

/-- First and second derivatives of `f(u + z t, t)` at `t = 0`. -/
lemma second {f : ℝ × ℝ → ℝ} {u : ℝ} (hf : AnalyticAt ℝ f (u, 0)) (z : ℝ) :
    deriv (fun t => f (u + z * t, t)) 0 = z * deriv (fun u => f (u, 0)) u + deriv (fun h => f (u, h)) 0 ∧
      deriv (deriv fun t => f (u + z * t, t)) 0 = z ^ 2 * deriv (deriv fun u => f (u, 0)) u +
        2 * z * deriv (fun u => deriv (fun h => f (u, h)) 0) u + deriv (deriv fun h => f (u, h)) 0 := by
  set B := fderiv ℝ (fderiv ℝ f) (u, 0) with hB
  have e : ∀ z : ℝ, (fun t : ℝ => f (u + z * t, t)) = fun t : ℝ => f ((u, 0) + t • (z, (1 : ℝ))) := by
    intro z; funext t; congr 1; ext <;> simp [mul_comm]
  have e0 : (fun h : ℝ => f (u, h)) = fun t : ℝ => f ((u, 0) + t • ((0 : ℝ), (1 : ℝ))) := by
    funext t; congr 1; ext <;> simp
  have e1 : ∀ w : ℝ, HasDerivAt (fun u : ℝ => (u, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) w := fun w =>
    (hasDerivAt_id' w).prodMk (hasDerivAt_const w (0 : ℝ))
  have hx0 : AnalyticAt ℝ f ((u, 0) + (0 : ℝ) • (z, (1 : ℝ))) := by simpa using hf
  have dz : ((z, 1) : ℝ × ℝ) = z • ((1 : ℝ), (0 : ℝ)) + (0, 1) := by simp
  have hc : Tendsto (fun w : ℝ => (w, (0 : ℝ))) (𝓝 u) (𝓝 (u, 0)) := (by fun_prop : Continuous fun w : ℝ => (w, (0 : ℝ))).tendsto' _ _ rfl
  have du : ∀ᶠ w in 𝓝 u, HasDerivAt (fun u => f (u, 0)) (fderiv ℝ f (w, 0) (1, 0)) w := by
    filter_upwards [hc.eventually hf.eventually_analyticAt] with w hw
    exact HasFDerivAt.comp_hasDerivAt (l := f) w hw.differentiableAt.hasFDerivAt (e1 w)
  have dh : ∀ᶠ w in 𝓝 u, HasDerivAt (fun h => f (w, h)) (fderiv ℝ f (w, 0) (0, 1)) 0 := by
    filter_upwards [hc.eventually hf.eventually_analyticAt] with w hw
    exact HasFDerivAt.comp_hasDerivAt (l := f) (0 : ℝ) hw.differentiableAt.hasFDerivAt ((hasDerivAt_const (0 : ℝ) w).prodMk (hasDerivAt_id' (0 : ℝ)))
  have dF : ∀ v : ℝ × ℝ, HasDerivAt (fun w : ℝ => fderiv ℝ f (w, 0) v) (B (1, 0) v) u := by
    intro v
    have h3 : HasDerivAt (fun w : ℝ => fderiv ℝ f (w, 0)) (B (1, 0)) u :=
      HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ f) u hf.fderiv.differentiableAt.hasFDerivAt (e1 u)
    simpa using h3.clm_apply (hasDerivAt_const u v)
  have huu : deriv (deriv fun u => f (u, 0)) u = B (1, 0) (1, 0) := by
    have : deriv (fun u => f (u, 0)) =ᶠ[𝓝 u] fun w => fderiv ℝ f (w, 0) (1, 0) := du.mono fun w hw => hw.deriv
    rw [this.deriv_eq]; exact (dF _).deriv
  have huh : deriv (fun u => deriv (fun h => f (u, h)) 0) u = B (1, 0) (0, 1) := by
    have : (fun u => deriv (fun h => f (u, h)) 0) =ᶠ[𝓝 u] fun w => fderiv ℝ f (w, 0) (0, 1) := dh.mono fun w hw => hw.deriv
    rw [this.deriv_eq]; exact (dF _).deriv
  have hhh : deriv (deriv fun h => f (u, h)) 0 = B (0, 1) (0, 1) := by rw [e0]; exact line_deriv2 hf
  have hsymm : B (0, 1) (1, 0) = B (1, 0) (0, 1) :=
    (hf.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp) (0, 1) (1, 0)
  constructor
  · rw [e z, (line_hasDerivAt hx0).deriv, du.self_of_nhds.deriv, dh.self_of_nhds.deriv]
    simp only [zero_smul, add_zero]
    rw [dz, map_add, map_smul, smul_eq_mul]
  · rw [e z, line_deriv2 hf, huu, huh, hhh, ← hB, dz]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsymm]
    ring

section taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The partial derivative in the last variable. -/
noncomputable def dl (g : E × ℝ → ℝ) (v : E × ℝ) : ℝ := fderiv ℝ g v (0, 1)

lemma dl_hasDerivAt {g : E × ℝ → ℝ} {y : E} {t : ℝ} (h : AnalyticAt ℝ g (y, t)) : HasDerivAt (fun t => g (y, t)) (dl g (y, t)) t :=
  HasFDerivAt.comp_hasDerivAt (l := g) (f := fun t : ℝ => (y, t)) t h.differentiableAt.hasFDerivAt
    ((hasDerivAt_const t y).prodMk (hasDerivAt_id' t))

lemma dl_analyticAt {g : E × ℝ → ℝ} {x : E × ℝ} (h : AnalyticAt ℝ g x) : AnalyticAt ℝ (dl g) x :=
  ((ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))).analyticAt _).comp h.fderiv

omit [NormedSpace ℝ E] in
lemma mem_ball_seg {y₀ : E} {r t : ℝ} {v : E × ℝ} (hv : v ∈ Metric.ball (y₀, (0 : ℝ)) r) (ht : t ∈ uIcc 0 v.2) :
    (v.1, t) ∈ Metric.ball (y₀, (0 : ℝ)) r := by
  simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff] at hv ⊢
  have := abs_sub_left_of_mem_uIcc ht
  simp only [sub_zero] at this
  exact ⟨hv.1, this.trans_lt hv.2⟩

/-- Taylor expansion of first order in the second variable, uniformly near a point. -/
lemma taylor_one {g : E × ℝ → ℝ} {y₀ : E} (hg : AnalyticAt ℝ g (y₀, 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v : E × ℝ in 𝓝 (y₀, 0), |g v - g (v.1, 0) - v.2 * dl g (v.1, 0)| ≤ C * v.2 ^ 2 := by
  obtain ⟨L, s, hs, hL⟩ := ((dl_analyticAt hg).contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hs hg.eventually_analyticAt)
  refine ⟨L, L.2, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (y₀, (0 : ℝ)) hr] with v hv
  have hder : ∀ t ∈ uIcc 0 v.2, HasDerivWithinAt (fun t => g (v.1, t) - t * dl g (v.1, 0)) (dl g (v.1, t) - dl g (v.1, 0)) (uIcc 0 v.2) t := by
    intro t ht
    have h3 := (dl_hasDerivAt (hball (mem_ball_seg hv ht)).2).sub ((hasDerivAt_id' t).mul_const (dl g (v.1, 0)))
    rw [one_mul] at h3
    exact h3.hasDerivWithinAt
  have hbd : ∀ t ∈ uIcc 0 v.2, ‖dl g (v.1, t) - dl g (v.1, 0)‖ ≤ L * |v.2| := by
    intro t ht
    have h1 := hL.dist_le_mul _ (hball (mem_ball_seg hv ht)).1 _ (hball (mem_ball_seg hv left_mem_uIcc)).1
    rw [dist_eq_norm] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ L.2)
    have := abs_sub_left_of_mem_uIcc ht
    simpa [Prod.dist_eq, Real.dist_eq] using this
  have := (convex_uIcc 0 v.2).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd left_mem_uIcc right_mem_uIcc
  simp only [zero_mul, sub_zero, Real.norm_eq_abs] at this
  calc _ = |g (v.1, v.2) - v.2 * dl g (v.1, 0) - g (v.1, 0)| := by congr 1; ring
    _ ≤ L * |v.2| * |v.2| := this
    _ = L * v.2 ^ 2 := by rw [mul_assoc, abs_mul_abs_self]; ring

/-- Taylor expansion of second order in the second variable, uniformly near a point. -/
lemma taylor_two {g : E × ℝ → ℝ} {y₀ : E} (hg : AnalyticAt ℝ g (y₀, 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v : E × ℝ in 𝓝 (y₀, 0),
      |g v - g (v.1, 0) - v.2 * dl g (v.1, 0) - v.2 ^ 2 / 2 * dl (dl g) (v.1, 0)| ≤ C * |v.2| ^ 3 := by
  obtain ⟨C, hC, h⟩ := taylor_one (dl_analyticAt hg)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem h hg.eventually_analyticAt)
  refine ⟨C, hC, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (y₀, (0 : ℝ)) hr] with v hv
  have hder : ∀ t ∈ uIcc 0 v.2, HasDerivWithinAt (fun t => g (v.1, t) - t * dl g (v.1, 0) - t ^ 2 / 2 * dl (dl g) (v.1, 0))
      (dl g (v.1, t) - dl g (v.1, 0) - t * dl (dl g) (v.1, 0)) (uIcc 0 v.2) t := by
    intro t ht
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by simp)
    have h3 := ((dl_hasDerivAt (hball (mem_ball_seg hv ht)).2).sub ((hasDerivAt_id' t).mul_const (dl g (v.1, 0)))).sub
      (h2.mul_const (dl (dl g) (v.1, 0)))
    rw [one_mul] at h3
    exact h3.hasDerivWithinAt
  have hbd : ∀ t ∈ uIcc 0 v.2, ‖dl g (v.1, t) - dl g (v.1, 0) - t * dl (dl g) (v.1, 0)‖ ≤ C * v.2 ^ 2 := by
    intro t ht
    refine (hball (mem_ball_seg hv ht)).1.trans (mul_le_mul_of_nonneg_left ?_ hC)
    have := abs_sub_left_of_mem_uIcc ht
    simp only [sub_zero] at this
    exact sq_le_sq.2 this
  have := (convex_uIcc 0 v.2).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd left_mem_uIcc right_mem_uIcc
  simp only [zero_mul, sub_zero, Real.norm_eq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at this
  calc _ = |g (v.1, v.2) - v.2 * dl g (v.1, 0) - v.2 ^ 2 / 2 * dl (dl g) (v.1, 0) - g (v.1, 0)| := by congr 1; ring
    _ ≤ C * v.2 ^ 2 * |v.2| := this
    _ = C * |v.2| ^ 3 := by rw [← sq_abs]; ring

/-- The expansion of second order, uniformly on a compact set. -/
lemma taylor_two_unif {g : E × ℝ → ℝ} {K : Set E} (hK : IsCompact K) (hg : ∀ y ∈ K, AnalyticAt ℝ g (y, 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝 (0 : ℝ), ∀ y ∈ K,
      |g (y, h) - g (y, 0) - h * deriv (fun t => g (y, t)) 0 - h ^ 2 / 2 * deriv (deriv fun t => g (y, t)) 0| ≤ C * |h| ^ 3 := by
  have key : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝 (0 : ℝ), ∀ y ∈ K,
      |g (y, h) - g (y, 0) - h * dl g (y, 0) - h ^ 2 / 2 * dl (dl g) (y, 0)| ≤ C * |h| ^ 3 := by
    refine hK.induction_on (p := fun K => ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝 (0 : ℝ), ∀ y ∈ K,
      |g (y, h) - g (y, 0) - h * dl g (y, 0) - h ^ 2 / 2 * dl (dl g) (y, 0)| ≤ C * |h| ^ 3) ⟨0, le_rfl, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨C, hC, h⟩
      exact ⟨C, hC, h.mono fun x hx p hp => hx p (hst hp)⟩
    · rintro s t ⟨C, hC, h⟩ ⟨C', hC', h'⟩
      refine ⟨C + C', by positivity, ?_⟩
      filter_upwards [h, h'] with x hx hx' p hp
      have hx3 : 0 ≤ |x| ^ 3 := by positivity
      rcases hp with hp | hp
      · exact (hx p hp).trans (by nlinarith [mul_nonneg hC' hx3])
      · exact (hx' p hp).trans (by nlinarith [mul_nonneg hC hx3])
    · intro p hp
      obtain ⟨C, hC, h⟩ := taylor_two (hg p hp)
      rw [nhds_prod_eq, eventually_prod_iff] at h
      obtain ⟨pa, ha, pb, hb, hab⟩ := h
      refine ⟨{x | pa x}, mem_nhdsWithin_of_mem_nhds ha, C, hC, ?_⟩
      filter_upwards [hb] with h hh q hq
      exact hab hq hh
  obtain ⟨C, hC, h⟩ := key
  refine ⟨C, hC, h.mono fun t ht y hy => ?_⟩
  have ha := hg y hy
  have h1 := (dl_hasDerivAt ha).deriv
  have h2 : deriv (deriv fun t => g (y, t)) 0 = dl (dl g) (y, 0) := by
    have hc : Tendsto (fun t : ℝ => (y, t)) (𝓝 0) (𝓝 (y, 0)) := (by fun_prop : Continuous fun t : ℝ => (y, t)).tendsto' _ _ rfl
    have : deriv (fun t => g (y, t)) =ᶠ[𝓝 0] fun t => dl g (y, t) := by
      filter_upwards [hc.eventually ha.eventually_analyticAt] with t ht
      exact (dl_hasDerivAt ht).deriv
    rw [this.deriv_eq]
    exact (dl_hasDerivAt (dl_analyticAt ha)).deriv
  rw [h1, h2]
  exact ht y hy

end taylor

end PowersFive.Sz
