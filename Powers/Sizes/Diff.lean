import Powers.Sizes.Mono

/-!
# The divided difference `D_p(u, h)`

`h D_p(u, h) = H_p(u + h/2, h) - H_p(u - h/2, h)`, and `D_p(u, h)` is analytic in `(p, u, h)` also at `h = 0`.
As in `Three/Sizes/Diff.lean` (the first part is copied) we write it with the divided differences of `exp` and `log` instead of the
integral in the paper.
-/

namespace Powers.Sz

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

lemma Qs_deriv' {p w : ℝ} (hw : 0 < w) : HasDerivAt (fun h => Qs p (w - 2 * h) h) (-(2 * (p * ((p - 1) * w ^ (p - 2))))) 0 := by
  have ha : AnalyticAt ℝ (fun v : ℝ × ℝ => Qs p v.1 v.2) (w, 0) :=
    Qs_analyticAt (P := fun _ => p) (W := fun v : ℝ × ℝ => v.1) (H := fun v : ℝ × ℝ => v.2) analyticAt_const analyticAt_fst analyticAt_snd rfl hw
  set A := fderiv ℝ (fun v : ℝ × ℝ => Qs p v.1 v.2) (w, 0) with hA
  have hF : HasFDerivAt (fun v : ℝ × ℝ => Qs p v.1 v.2) A (w, 0) := ha.differentiableAt.hasFDerivAt
  have h1 : HasDerivAt (fun h => Qs p (w - 2 * h) h) (A (-2, 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := fun v : ℝ × ℝ => Qs p v.1 v.2) (f := fun h : ℝ => (w - 2 * h, h)) 0
      (by simpa using hF) ((by simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_sub w : HasDerivAt (fun h : ℝ => w - 2 * h) (-2) 0).prodMk
        (hasDerivAt_id' (0 : ℝ)))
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
  have e : ((-2 : ℝ), (1 : ℝ)) = (-2 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (0, 1) := by simp
  rw [e, map_add, map_smul, h3.unique h4, h2.unique (Qs_deriv hw), add_zero, smul_eq_mul] at h1
  exact h1.congr_deriv (by ring)

/-- One half of `H_p(u, h)`, `v = 1 - u`. -/
noncomputable def Hh (p u v h : ℝ) : ℝ := u * (u - h) * (u - 2 * h) * v ^ p + 3 * u * (u - h) * v * (u - 2 * h) ^ p

lemma Hp_eq (p u h : ℝ) : Hp p u h = Hh p u (1 - u) h + Hh p (1 - u) u h := by
  unfold Hp Hh
  ring

/-- `(Hh(u + h/2, v - h/2) - Hh(u - h/2, v + h/2)) / h` -/
noncomputable def Dh (p u v h : ℝ) : ℝ :=
  (u - h / 2) * (u - 3 * h / 2) * (3 * (v + h / 2) ^ p - (u + h / 2) * Qs p v h) +
    3 * (u - h / 2) * ((u + h / 2) * (v - h / 2) * Qs p (u - 2 * h) h + (2 * v - u + h / 2) * (u - 5 * h / 2) ^ p)

lemma Dh_mul {p u v h : ℝ} (h0 : 0 ≤ h) (h1 : 5 * h / 2 < u) (h2 : h / 2 < v) :
    h * Dh p u v h = Hh p (u + h / 2) (v - h / 2) h - Hh p (u - h / 2) (v + h / 2) h := by
  have q1 := Qs_mul (p := p) (w := v) (h := h) (by linarith) (by linarith)
  have q2 := Qs_mul (p := p) (w := u - 2 * h) (h := h) (by linarith) (by linarith)
  rw [show u - 2 * h + h / 2 = u - 3 * h / 2 by ring, show u - 2 * h - h / 2 = u - 5 * h / 2 by ring] at q2
  unfold Dh Hh
  rw [show u + h / 2 - 2 * h = u - 3 * h / 2 by ring, show u - h / 2 - 2 * h = u - 5 * h / 2 by ring]
  linear_combination (-(u - h / 2) * (u - 3 * h / 2) * (u + h / 2)) * q1 + (3 * (u - h / 2) * (u + h / 2) * (v - h / 2)) * q2

lemma Dh_neg {p u v h : ℝ} (h0 : 0 ≤ h) (h1 : 5 * h / 2 < u) (h2 : 5 * h / 2 < v) :
    h * (Dh p u v h - Dh p v u h) = Hh p (u + h / 2) (v - h / 2) h + Hh p (v - h / 2) (u + h / 2) h -
      (Hh p (u - h / 2) (v + h / 2) h + Hh p (v + h / 2) (u - h / 2) h) := by
  rw [mul_sub, Dh_mul h0 h1 (by linarith), Dh_mul h0 h2 (by linarith)]
  ring

/-- `D_p(u, h)` -/
noncomputable def Dp (p u h : ℝ) : ℝ := Dh p u (1 - u) h - Dh p (1 - u) u h

lemma Dp_mul {p u h : ℝ} (h0 : 0 ≤ h) (h1 : 5 * h / 2 < u) (h2 : 5 * h / 2 < 1 - u) :
    h * Dp p u h = Hp p (u + h / 2) h - Hp p (u - h / 2) h := by
  rw [Hp_eq, Hp_eq, Dp, Dh_neg h0 h1 h2, show 1 - (u + h / 2) = 1 - u - h / 2 by ring, show 1 - (u - h / 2) = 1 - u + h / 2 by ring]

lemma Dp_zero {p u : ℝ} (h0 : 0 < u) (h1 : u < 1) : Dp p u 0 = Fd p u := by
  unfold Dp Dh Fd
  simp only [zero_div, mul_zero, sub_zero, add_zero]
  rw [Qs_zero (by linarith), Qs_zero h0]
  ring

lemma Dh_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P U V H : E → ℝ} {x : E}
    (hP : AnalyticAt ℝ P x) (hU : AnalyticAt ℝ U x) (hV : AnalyticAt ℝ V x) (hH : AnalyticAt ℝ H x) (h0 : H x = 0)
    (hu : 0 < U x) (hv : 0 < V x) : AnalyticAt ℝ (fun y => Dh (P y) (U y) (V y) (H y)) x := by
  have hH2 : AnalyticAt ℝ (fun y => H y / 2) x := hH.div analyticAt_const (by norm_num)
  have hH3 : AnalyticAt ℝ (fun y => 3 * H y / 2) x := (analyticAt_const.mul hH).div analyticAt_const (by norm_num)
  have hH5 : AnalyticAt ℝ (fun y => 5 * H y / 2) x := (analyticAt_const.mul hH).div analyticAt_const (by norm_num)
  have r1 : AnalyticAt ℝ (fun y => (V y + H y / 2) ^ P y) x := analyticAt_rpow' (hV.add hH2) hP (by simpa [h0] using hv)
  have r2 : AnalyticAt ℝ (fun y => (U y - 5 * H y / 2) ^ P y) x := analyticAt_rpow' (hU.sub hH5) hP (by simpa [h0] using hu)
  have hU2 : AnalyticAt ℝ (fun y => U y - 2 * H y) x := hU.sub (analyticAt_const.mul hH)
  have q1 : AnalyticAt ℝ (fun y => Qs (P y) (V y) (H y)) x := Qs_analyticAt hP hV hH h0 hv
  have q2 : AnalyticAt ℝ (fun y => Qs (P y) (U y - 2 * H y) (H y)) x := Qs_analyticAt hP hU2 hH h0 (by simpa [h0] using hu)
  unfold Dh
  exact (((hU.sub hH2).mul (hU.sub hH3)).mul ((analyticAt_const.mul r1).sub ((hU.add hH2).mul q1))).add
    ((analyticAt_const.mul (hU.sub hH2)).mul ((((hU.add hH2).mul (hV.sub hH2)).mul q2).add
      ((((analyticAt_const.mul hV).sub hU).add hH2).mul r2)))

lemma Dp_analyticAt {p u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    AnalyticAt ℝ (fun v : (ℝ × ℝ) × ℝ => Dp v.1.1 v.2 v.1.2) ((p, 0), u) := by
  have hP : AnalyticAt ℝ (fun v : (ℝ × ℝ) × ℝ => v.1.1) ((p, 0), u) := AnalyticAt.comp (g := Prod.fst) analyticAt_fst analyticAt_fst
  have hH : AnalyticAt ℝ (fun v : (ℝ × ℝ) × ℝ => v.1.2) ((p, 0), u) := AnalyticAt.comp (g := Prod.snd) analyticAt_snd analyticAt_fst
  have hU : AnalyticAt ℝ (fun v : (ℝ × ℝ) × ℝ => v.2) ((p, 0), u) := analyticAt_snd
  have hV : AnalyticAt ℝ (fun v : (ℝ × ℝ) × ℝ => 1 - v.2) ((p, 0), u) := analyticAt_const.sub hU
  unfold Dp
  exact (Dh_analyticAt hP hU hV hH rfl h0 (by simpa using h1)).sub (Dh_analyticAt hP hV hU hH rfl (by simpa using h1) h0)

/-- `∂_h` of `Dh` at `h = 0`. -/
noncomputable def Dh' (p u v : ℝ) : ℝ :=
  -(2 * u) * (3 * (v * v ^ (p - 1)) - u * (p * v ^ (p - 1))) + u ^ 2 * (3 / 2 * (p * v ^ (p - 1)) - 1 / 2 * (p * v ^ (p - 1))) -
    3 / 2 * (u * v * (p * u ^ (p - 1)) + (2 * v - u) * (u * u ^ (p - 1))) +
    3 * u * ((v - u) / 2 * (p * u ^ (p - 1)) - 2 * v * (p * ((p - 1) * u ^ (p - 1))) + 1 / 2 * (u * u ^ (p - 1)) -
      5 / 2 * (2 * v - u) * (p * u ^ (p - 1)))

lemma Dh_deriv {p u v : ℝ} (hu : 0 < u) (hv : 0 < v) : HasDerivAt (fun h => Dh p u v h) (Dh' p u v) 0 := by
  have hid := hasDerivAt_id' (0 : ℝ)
  have hh : HasDerivAt (fun h : ℝ => h / 2) (1 / 2) 0 := hid.div_const 2
  have h3 : HasDerivAt (fun h : ℝ => 3 * h / 2) (3 / 2) 0 := by simpa using (hid.const_mul 3).div_const 2
  have h5 : HasDerivAt (fun h : ℝ => 5 * h / 2) (5 / 2) 0 := by simpa using (hid.const_mul 5).div_const 2
  have r1 : HasDerivAt (fun h : ℝ => (v + h / 2) ^ p) (1 / 2 * p * (v + 0 / 2) ^ (p - 1)) 0 :=
    (hh.const_add v).rpow_const (Or.inl (by simpa using hv.ne'))
  have r2 : HasDerivAt (fun h : ℝ => (u - 5 * h / 2) ^ p) (-(5 / 2) * p * (u - 5 * 0 / 2) ^ (p - 1)) 0 :=
    (h5.const_sub u).rpow_const (Or.inl (by simpa using hu.ne'))
  have q1 := Qs_deriv (p := p) hv
  have q2 := Qs_deriv' (p := p) hu
  have d := (((hh.const_sub u).mul (h3.const_sub u)).mul ((r1.const_mul 3).sub ((hh.const_add u).mul q1))).add
    (((hh.const_sub u).const_mul 3).mul ((((hh.const_add u).mul (hh.const_sub v)).mul q2).add ((hh.const_add (2 * v - u)).mul r2)))
  have e1 : u ^ (p - 1) = u ^ (p - 2) * u := by rw [← Real.rpow_add_one hu.ne']; ring_nf
  have e2 : u ^ p = u ^ (p - 1) * u := by rw [← Real.rpow_add_one hu.ne']; ring_nf
  have e3 : v ^ p = v ^ (p - 1) * v := by rw [← Real.rpow_add_one hv.ne']; ring_nf
  refine HasDerivAt.congr_deriv (f := fun h => Dh p u v h) d ?_
  simp only [zero_div, mul_zero, sub_zero, add_zero, Pi.sub_apply, Pi.mul_apply, Pi.add_apply, Qs_zero hv, Qs_zero hu]
  unfold Dh'
  rw [e2, e3, e1]
  ring

/-- `∂_u ∂_h H_p (u, 0)` -/
noncomputable def Huh (p u : ℝ) : ℝ := Dh' p u (1 - u) - Dh' p (1 - u) u

lemma Dp_deriv {p u : ℝ} (h0 : 0 < u) (h1 : u < 1) : deriv (fun h => Dp p u h) 0 = Huh p u :=
  ((Dh_deriv h0 (by linarith : 0 < 1 - u)).sub (Dh_deriv (by linarith : 0 < 1 - u) h0)).deriv

lemma Hh_deriv {p u v : ℝ} (hu : 0 < u) :
    HasDerivAt (fun h => Hh p u v h) (-(3 * u ^ 2) * v ^ p - 3 * (1 + 2 * p) * u * v * u ^ p) 0 := by
  have hid := hasDerivAt_id' (0 : ℝ)
  have h2 : HasDerivAt (fun h : ℝ => u - 2 * h) (-2) 0 := by simpa using (hid.const_mul 2).const_sub u
  have r : HasDerivAt (fun h : ℝ => (u - 2 * h) ^ p) (-2 * p * (u - 2 * 0) ^ (p - 1)) 0 := h2.rpow_const (Or.inl (by simpa using hu.ne'))
  have d := ((((hid.const_sub u).const_mul u).mul h2).mul_const (v ^ p)).add ((((hid.const_sub u).const_mul (3 * u)).mul_const v).mul r)
  have e : u ^ p = u ^ (p - 1) * u := by rw [← Real.rpow_add_one hu.ne']; ring_nf
  refine HasDerivAt.congr_deriv (f := fun h => Hh p u v h) d ?_
  simp only [mul_zero, sub_zero]
  rw [e]
  ring

lemma Hp_deriv {p u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    deriv (fun u => deriv (fun h => Hp p u h) 0) u = Huh p u := by
  have hv : 0 < 1 - u := by linarith
  have hev : (fun u => deriv (fun h => Hp p u h) 0) =ᶠ[𝓝 u] fun u =>
      (-(3 * u ^ 2) * (1 - u) ^ p - 3 * (1 + 2 * p) * u * (1 - u) * u ^ p) +
        (-(3 * (1 - u) ^ 2) * u ^ p - 3 * (1 + 2 * p) * (1 - u) * u * (1 - u) ^ p) := by
    filter_upwards [Ioo_mem_nhds h0 h1] with y hy
    have h := (Hh_deriv (p := p) (v := 1 - y) hy.1).add (Hh_deriv (p := p) (v := y) (by linarith [hy.2] : 0 < 1 - y))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).deriv
    exact Hp_eq p y t
  rw [hev.deriv_eq]
  have hid := hasDerivAt_id' u
  have hv1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) u := by simpa using hid.const_sub 1
  have r1 : HasDerivAt (fun u : ℝ => (1 - u) ^ p) (-1 * p * (1 - u) ^ (p - 1)) u := hv1.rpow_const (Or.inl hv.ne')
  have r2 : HasDerivAt (fun u : ℝ => u ^ p) (p * u ^ (p - 1)) u := Real.hasDerivAt_rpow_const (Or.inl h0.ne')
  have a2 : HasDerivAt (fun a : ℝ => a ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
  have v2 : HasDerivAt (fun a : ℝ => (1 - a) ^ 2) (2 * (1 - u) * (-1)) u := by simpa using hv1.fun_pow 2
  have d := (((a2.const_mul 3).neg.mul r1).sub (((hid.const_mul (3 * (1 + 2 * p))).mul hv1).mul r2)).add
    (((v2.const_mul 3).neg.mul r2).sub (((hv1.const_mul (3 * (1 + 2 * p))).mul hid).mul r1))
  have e2 : u ^ p = u ^ (p - 1) * u := by rw [← Real.rpow_add_one h0.ne']; ring_nf
  have e3 : (1 - u) ^ p = (1 - u) ^ (p - 1) * (1 - u) := by rw [← Real.rpow_add_one hv.ne']; ring_nf
  refine (HasDerivAt.congr_deriv d ?_).deriv
  simp only [Pi.mul_apply, Pi.neg_apply]
  unfold Huh Dh'
  rw [e2, e3]
  ring

lemma Hp_zero (p : ℝ) : (fun u => Hp p u 0) = G p := by
  funext u
  simp only [Hp, G, sub_zero, mul_zero]
  ring

lemma Hp_deriv2 {p u : ℝ} (h0 : 0 < u) (h1 : u < 1) : deriv (deriv fun u => Hp p u 0) u = deriv (Fd p) u := by
  rw [Hp_zero]
  have : deriv (G p) =ᶠ[𝓝 u] Fd p := by
    filter_upwards [Ioo_mem_nhds h0 h1] with y hy
    exact (G_hasDerivAt hy.1 hy.2).deriv
  exact this.deriv_eq

end Powers.Sz
