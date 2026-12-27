import Three.Sizes.Mono

/-!
# The divided difference `D_p(u, h)` of Section 5

`h D_p(u, h) = H_p(u + h/2, h) - H_p(u - h/2, h)`, and `D_p(u, h)` is analytic in `(p, u, h)` also at `h = 0`.
We write it with the divided differences of `exp` and `log` instead of the integral in the paper.
-/

namespace Three

open Set Filter Topology

/-- `(exp z - 1) / z` -/
noncomputable def expS : ℝ → ℝ := dslope Real.exp 0

/-- `log ((1 + s) / (1 - s))` -/
noncomputable def logR (s : ℝ) : ℝ := Real.log (1 + s) - Real.log (1 - s)

/-- `log ((1 + s) / (1 - s)) / s` -/
noncomputable def logS : ℝ → ℝ := dslope logR 0

lemma expS_analyticAt : AnalyticAt ℝ expS 0 := analyticAt_rexp.dslope 0

lemma logR_analyticAt : AnalyticAt ℝ logR 0 := by
  have h1 : AnalyticAt ℝ (fun s : ℝ => 1 + s) 0 := analyticAt_const.add analyticAt_id
  have h2 : AnalyticAt ℝ (fun s : ℝ => 1 - s) 0 := analyticAt_const.sub analyticAt_id
  exact (h1.log (by norm_num)).sub (h2.log (by norm_num))

lemma logS_analyticAt : AnalyticAt ℝ logS 0 := logR_analyticAt.dslope 0

lemma expS_zero : expS 0 = 1 := by simp [expS, dslope_same]

lemma logS_zero : logS 0 = 2 := by
  have h1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + 0)) 0 := ((hasDerivAt_id' (0 : ℝ)).const_add 1).log (by norm_num)
  have h2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - 0)) 0 := ((hasDerivAt_id' (0 : ℝ)).const_sub 1).log (by norm_num)
  have h3 : HasDerivAt logR (1 / (1 + 0) - -1 / (1 - 0)) 0 := h1.sub h2
  rw [logS, dslope_same, h3.deriv]
  norm_num

lemma mul_expS (z : ℝ) : z * expS z = Real.exp z - 1 := by
  simpa [expS] using sub_smul_dslope Real.exp 0 z

lemma mul_logS (s : ℝ) : s * logS s = logR s := by
  simpa [logS, logR] using sub_smul_dslope logR 0 s

/-- `((w + h/2) ^ p - (w - h/2) ^ p) / h` -/
noncomputable def Qs (p w h : ℝ) : ℝ :=
  (w - h / 2) ^ p * (expS (p * logR (h / (2 * w))) * (p * logS (h / (2 * w)))) / (2 * w)

lemma Qs_mul {p w h : ℝ} (h1 : -(2 * w) < h) (h2 : h < 2 * w) :
    h * Qs p w h = (w + h / 2) ^ p - (w - h / 2) ^ p := by
  have hw : 0 < w := by linarith
  have hm : 0 < w - h / 2 := by linarith
  have hp : 0 < w + h / 2 := by linarith
  set s := h / (2 * w) with hs
  have hs1 : 1 + s = (w + h / 2) / w := by rw [hs]; field_simp
  have hs2 : 1 - s = (w - h / 2) / w := by rw [hs]; field_simp
  have e1 : h * Qs p w h = (w - h / 2) ^ p * ((p * logR s) * expS (p * logR s)) := by
    rw [← mul_logS s]
    unfold Qs
    rw [← hs, ← mul_logS s]
    have : h = s * (2 * w) := by rw [hs]; field_simp
    field_simp
    rw [this]
    ring
  have e2 : (w - h / 2) ^ p * Real.exp (p * logR s) = (w + h / 2) ^ p := by
    rw [Real.rpow_def_of_pos hm, Real.rpow_def_of_pos hp, ← Real.exp_add, logR, hs1, hs2,
      Real.log_div hp.ne' hw.ne', Real.log_div hm.ne' hw.ne']
    ring_nf
  rw [e1, mul_expS, mul_sub, e2, mul_one]

lemma Qs_zero {p w : ℝ} (hw : 0 < w) : Qs p w 0 = p * w ^ (p - 1) := by
  have e : w ^ p = w ^ (p - 1) * w := by rw [← Real.rpow_add_one hw.ne']; ring_nf
  simp only [Qs, zero_div, sub_zero, logR, add_zero, sub_self, mul_zero, expS_zero, logS_zero]
  rw [e]
  field_simp

lemma Qs_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P W H : E → ℝ} {x : E}
    (hP : AnalyticAt ℝ P x) (hW : AnalyticAt ℝ W x) (hH : AnalyticAt ℝ H x) (h0 : H x = 0) (hw : 0 < W x) :
    AnalyticAt ℝ (fun y => Qs (P y) (W y) (H y)) x := by
  have hs : AnalyticAt ℝ (fun y => H y / (2 * W y)) x := hH.div (analyticAt_const.mul hW) (by positivity)
  have hs0 : H x / (2 * W x) = 0 := by rw [h0, zero_div]
  have h1 : AnalyticAt ℝ (fun y => logR (H y / (2 * W y))) x :=
    AnalyticAt.comp (g := logR) (f := fun y => H y / (2 * W y)) (by rw [hs0]; exact logR_analyticAt) hs
  have h2 : AnalyticAt ℝ (fun y => logS (H y / (2 * W y))) x :=
    AnalyticAt.comp (g := logS) (f := fun y => H y / (2 * W y)) (by rw [hs0]; exact logS_analyticAt) hs
  have h3 : AnalyticAt ℝ (fun y => expS (P y * logR (H y / (2 * W y)))) x :=
    AnalyticAt.comp (g := expS) (f := fun y => P y * logR (H y / (2 * W y)))
      (by simp only [hs0]; simpa [logR] using expS_analyticAt) (hP.mul h1)
  have h4 : AnalyticAt ℝ (fun y => (W y - H y / 2) ^ P y) x :=
    analyticAt_rpow' (hW.sub (hH.div analyticAt_const (by norm_num))) hP (by simpa [h0] using hw)
  exact ((h4.mul (h3.mul (hP.mul h2))).div (analyticAt_const.mul hW) (by positivity))

lemma Qs_deriv {p w : ℝ} (hw : 0 < w) : HasDerivAt (fun h => Qs p w h) 0 0 := by
  have hd : DifferentiableAt ℝ (fun h => Qs p w h) 0 :=
    (Qs_analyticAt (P := fun _ => p) (W := fun _ => w) (H := fun h => h) analyticAt_const analyticAt_const analyticAt_id rfl hw).differentiableAt
  have hev : (fun h => Qs p w (-h)) =ᶠ[𝓝 0] fun h => Qs p w h := by
    filter_upwards [Ioo_mem_nhds (by linarith : -(2 * w) < 0) (by linarith : 0 < 2 * w)] with h hh
    by_cases h0 : h = 0
    · simp [h0]
    · have h1 := Qs_mul (p := p) hh.1 hh.2
      have h2 := Qs_mul (p := p) (w := w) (h := -h) (by linarith [hh.2]) (by linarith [hh.1])
      have h3 : h * (Qs p w (-h) - Qs p w h) = 0 := by
        rw [mul_sub, h1]
        have e1 : w + -h / 2 = w - h / 2 := by ring
        have e2 : w - -h / 2 = w + h / 2 := by ring
        rw [e1, e2] at h2
        linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left h0)
  have h1 : deriv (fun h => Qs p w (-h)) 0 = -deriv (fun h => Qs p w h) 0 := by
    simpa using deriv_comp_neg (fun h => Qs p w h) (0 : ℝ)
  rw [hev.deriv_eq] at h1
  have h2 : deriv (fun h => Qs p w h) 0 = 0 := by linarith
  exact hd.hasDerivAt.congr_deriv h2

lemma Qs_deriv' {p w : ℝ} (hw : 0 < w) : HasDerivAt (fun h => Qs p (w - h) h) (-(p * ((p - 1) * w ^ (p - 2)))) 0 := by
  have ha : AnalyticAt ℝ (fun v : ℝ × ℝ => Qs p v.1 v.2) (w, 0) :=
    Qs_analyticAt (P := fun _ => p) (W := fun v : ℝ × ℝ => v.1) (H := fun v : ℝ × ℝ => v.2) analyticAt_const analyticAt_fst analyticAt_snd rfl hw
  set A := fderiv ℝ (fun v : ℝ × ℝ => Qs p v.1 v.2) (w, 0) with hA
  have hF : HasFDerivAt (fun v : ℝ × ℝ => Qs p v.1 v.2) A (w, 0) := ha.differentiableAt.hasFDerivAt
  have h1 : HasDerivAt (fun h => Qs p (w - h) h) (A (-1, 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := fun v : ℝ × ℝ => Qs p v.1 v.2) (f := fun h : ℝ => (w - h, h)) 0
      (by simpa using hF) (((hasDerivAt_id' (0 : ℝ)).const_sub w).prodMk (hasDerivAt_id' (0 : ℝ)))
  have h2 : HasDerivAt (fun h => Qs p w h) (A (0, 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := fun v : ℝ × ℝ => Qs p v.1 v.2) (f := fun h : ℝ => (w, h)) 0
      hF ((hasDerivAt_const (0 : ℝ) w).prodMk (hasDerivAt_id' (0 : ℝ)))
  have h3 : HasDerivAt (fun w => Qs p w 0) (A (1, 0)) w :=
    HasFDerivAt.comp_hasDerivAt (l := fun v : ℝ × ℝ => Qs p v.1 v.2) (f := fun w : ℝ => (w, (0 : ℝ))) w
      hF ((hasDerivAt_id' w).prodMk (hasDerivAt_const w (0 : ℝ)))
  have h4 : HasDerivAt (fun w => Qs p w 0) (p * ((p - 1) * w ^ (p - 2))) w := by
    have : HasDerivAt (fun w : ℝ => w ^ (p - 1)) ((p - 1) * w ^ (p - 1 - 1)) w := Real.hasDerivAt_rpow_const (Or.inl hw.ne')
    refine ((this.const_mul p).congr_deriv (by ring_nf)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hw] with y hy
    exact Qs_zero hy
  have e : ((-1 : ℝ), (1 : ℝ)) = -((1 : ℝ), (0 : ℝ)) + (0, 1) := by simp
  rw [e, map_add, map_neg, h3.unique h4, h2.unique (Qs_deriv hw), add_zero] at h1
  exact h1

/-- `D_p(u, h)` -/
noncomputable def Dp (p u h : ℝ) : ℝ :=
  (u - h / 2) * (2 * (1 - u + h / 2) ^ p - (u + h / 2) * Qs p (1 - u) h) + 2 * (1 - 2 * u) * (u - h / 2) ^ p +
    2 * (u - h / 2) * (1 - u + h / 2) * Qs p (u - h) h

lemma Dp_mul {p u h : ℝ} (h0 : 0 ≤ h) (h1 : 3 * h / 2 < u) (h2 : h / 2 < 1 - u) :
    h * Dp p u h = Hp p (u + h / 2) h - Hp p (u - h / 2) h := by
  have q1 := Qs_mul (p := p) (w := 1 - u) (h := h) (by linarith) (by linarith)
  have q2 := Qs_mul (p := p) (w := u - h) (h := h) (by linarith) (by linarith)
  rw [show u - h + h / 2 = u - h / 2 by ring, show u - h - h / 2 = u - 3 * h / 2 by ring] at q2
  unfold Dp Hp
  rw [show u + h / 2 - h = u - h / 2 by ring, show u - h / 2 - h = u - 3 * h / 2 by ring,
    show 1 - (u + h / 2) = 1 - u - h / 2 by ring, show 1 - (u - h / 2) = 1 - u + h / 2 by ring]
  linear_combination (-(u - h / 2) * (u + h / 2)) * q1 + (2 * (u - h / 2) * (1 - u + h / 2)) * q2

lemma Dp_zero {p u : ℝ} (h0 : 0 < u) (h1 : u < 1) : Dp p u 0 = Fd p u := by
  have e : u ^ p = u ^ (p - 1) * u := by rw [← Real.rpow_add_one h0.ne']; ring_nf
  unfold Dp Fd
  simp only [zero_div, sub_zero, add_zero]
  rw [Qs_zero (by linarith), Qs_zero h0, e]
  ring

lemma Dp_analyticAt {p u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    AnalyticAt ℝ (fun v : (ℝ × ℝ) × ℝ => Dp v.1.1 v.2 v.1.2) ((p, 0), u) := by
  have hP : AnalyticAt ℝ (fun v : (ℝ × ℝ) × ℝ => v.1.1) ((p, 0), u) := AnalyticAt.comp (g := Prod.fst) analyticAt_fst analyticAt_fst
  have hH : AnalyticAt ℝ (fun v : (ℝ × ℝ) × ℝ => v.1.2) ((p, 0), u) := AnalyticAt.comp (g := Prod.snd) analyticAt_snd analyticAt_fst
  have hU : AnalyticAt ℝ (fun v : (ℝ × ℝ) × ℝ => v.2) ((p, 0), u) := analyticAt_snd
  have hH2 : AnalyticAt ℝ (fun v : (ℝ × ℝ) × ℝ => v.1.2 / 2) ((p, 0), u) := hH.div analyticAt_const (by norm_num)
  have hV : AnalyticAt ℝ (fun v : (ℝ × ℝ) × ℝ => 1 - v.2) ((p, 0), u) := analyticAt_const.sub hU
  have r1 := analyticAt_rpow' (hV.add hH2) hP (by simpa using h1)
  have r2 := analyticAt_rpow' (hU.sub hH2) hP (by simpa using h0)
  have q1 := Qs_analyticAt hP hV hH rfl (by simpa using h1)
  have q2 := Qs_analyticAt hP (hU.sub hH) hH rfl (by simpa using h0)
  unfold Dp
  exact (((hU.sub hH2).mul ((analyticAt_const.mul r1).sub ((hU.add hH2).mul q1))).add
    ((analyticAt_const.mul (analyticAt_const.sub (analyticAt_const.mul hU))).mul r2)).add
    (((analyticAt_const.mul (hU.sub hH2)).mul (hV.add hH2)).mul q2)

/-- `∂_u ∂_h H_p (u, 0)` -/
noncomputable def Huh (p u : ℝ) : ℝ :=
  -(1 - u) ^ p + p * u * (1 - u) ^ (p - 1) + 2 * p * (u * u ^ (p - 1)) - 2 * p ^ 2 * ((1 - u) * u ^ (p - 1))

lemma Dp_deriv {p u : ℝ} (h0 : 0 < u) (h1 : u < 1) : deriv (fun h => Dp p u h) 0 = Huh p u := by
  have hv : 0 < 1 - u := by linarith
  have hh : HasDerivAt (fun h : ℝ => h / 2) (1 / 2) 0 := (hasDerivAt_id' (0 : ℝ)).div_const 2
  have r1 : HasDerivAt (fun h : ℝ => (1 - u + h / 2) ^ p) (1 / 2 * p * (1 - u + 0 / 2) ^ (p - 1)) 0 :=
    (hh.const_add (1 - u)).rpow_const (Or.inl (by simpa using hv.ne'))
  have r2 : HasDerivAt (fun h : ℝ => (u - h / 2) ^ p) (-(1 / 2) * p * (u - 0 / 2) ^ (p - 1)) 0 :=
    (hh.const_sub u).rpow_const (Or.inl (by simpa using h0.ne'))
  have q1 := Qs_deriv (p := p) hv
  have q2 := Qs_deriv' (p := p) h0
  have d := (((hh.const_sub u).mul ((r1.const_mul 2).sub ((hh.const_add u).mul q1))).add
    (r2.const_mul (2 * (1 - 2 * u)))).add ((((hh.const_sub u).const_mul 2).mul (hh.const_add (1 - u))).mul q2)
  have e : u ^ (p - 1) = u ^ (p - 2) * u := by rw [← Real.rpow_add_one h0.ne']; ring_nf
  refine (HasDerivAt.congr_deriv (f := fun h => Dp p u h) d ?_).deriv
  simp only [zero_div, sub_zero, add_zero, Pi.sub_apply, Pi.mul_apply, Qs_zero hv, Qs_zero h0]
  unfold Huh
  rw [e]
  ring

lemma Hp_deriv {p u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    deriv (fun u => deriv (fun h => Hp p u h) 0) u = Huh p u := by
  have hv : 0 < 1 - u := by linarith
  have hin : ∀ u : ℝ, 0 < u → deriv (fun h => Hp p u h) 0 = -(u * (1 - u) ^ p) - 2 * p * (u * (1 - u) * u ^ (p - 1)) := by
    intro u h0
    have r : HasDerivAt (fun h : ℝ => (u - h) ^ p) (-1 * p * (u - 0) ^ (p - 1)) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_sub u).rpow_const (Or.inl (by simpa using h0.ne'))
    have d := ((((hasDerivAt_id' (0 : ℝ)).const_sub u).const_mul u).mul_const ((1 - u) ^ p)).add (r.const_mul (2 * u * (1 - u)))
    refine (HasDerivAt.congr_deriv (f := fun h => Hp p u h) d ?_).deriv
    rw [sub_zero]; ring
  have hev : (fun u => deriv (fun h => Hp p u h) 0) =ᶠ[𝓝 u] fun u => -(u * (1 - u) ^ p) - 2 * p * ((1 - u) * u ^ p) := by
    filter_upwards [lt_mem_nhds h0] with y hy
    have e : y ^ p = y ^ (p - 1) * y := by rw [← Real.rpow_add_one hy.ne']; ring_nf
    rw [hin y hy, e]; ring
  rw [hev.deriv_eq]
  have r1 : HasDerivAt (fun u : ℝ => (1 - u) ^ p) (-1 * p * (1 - u) ^ (p - 1)) u :=
    ((hasDerivAt_id' u).const_sub 1).rpow_const (Or.inl hv.ne')
  have r2 : HasDerivAt (fun u : ℝ => u ^ p) (p * u ^ (p - 1)) u := Real.hasDerivAt_rpow_const (Or.inl h0.ne')
  have d := (((hasDerivAt_id' u).mul r1).neg).sub ((((hasDerivAt_id' u).const_sub 1).mul r2).const_mul (2 * p))
  refine (HasDerivAt.congr_deriv (f := fun u => -(u * (1 - u) ^ p) - 2 * p * ((1 - u) * u ^ p)) d ?_).deriv
  have e : u ^ p = u ^ (p - 1) * u := by rw [← Real.rpow_add_one h0.ne']; ring_nf
  unfold Huh
  rw [e]
  ring

lemma Hp_zero (p : ℝ) : (fun u => Hp p u 0) = F fun t => t ^ p := by
  funext u
  simp only [Hp, F, sub_zero]
  ring

lemma Hp_deriv2 {p u : ℝ} (h0 : 0 < u) (h1 : u < 1) : deriv (deriv fun u => Hp p u 0) u = deriv (Fd p) u := by
  rw [Hp_zero]
  have : deriv (F fun t => t ^ p) =ᶠ[𝓝 u] Fd p := by
    filter_upwards [Ioo_mem_nhds h0 h1] with y hy
    exact (F_hasDerivAt hy.1 hy.2).deriv
  exact this.deriv_eq

end Three
