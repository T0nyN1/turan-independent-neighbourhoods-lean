import PowersFive.Sizes.Second
import Powers.Sizes.Diff

/-!
# The divided difference `D_p(u, h)`

`h D_p(u, h) = H_p(u + h/2, h) - H_p(u - h/2, h)`, and `D_p(u, h)` is analytic in `(p, u, h)` also at `h = 0`. As for 4-graphs it is written
with the divided difference `Qs` of the power function (`Powers/Sizes/Diff.lean`) instead of the integral in the paper.
-/

namespace PowersFive.Sz

open Set Filter Topology
open Powers.Sz (analyticAt_rpow' Qs Qs_mul Qs_zero Qs_analyticAt)

/-- `D_p(u, h)` with `v = 1 - u` -/
noncomputable def Dh (p u v h : ℝ) : ℝ :=
  (u - h / 2) * (u - 3 * h / 2) * (u - 5 * h / 2) * (4 * (v + h / 2) ^ p - (u + h / 2) * Qs p v h) +
    4 * ((u - h / 2) * (u - 3 * h / 2)) * ((u + h / 2) * (v - h / 2) * Qs p (u - 3 * h) h + (3 * v - u + h) * (u - 7 * h / 2) ^ p) +
    6 * ((u - h / 2) * (v - h / 2)) * ((2 * v - 2 * u) * (v - 3 * h / 2) ^ p - (u + h / 2) * (v - 3 * h / 2) * Qs p (v - 2 * h) h) +
    4 * ((v - h / 2) * (v - 3 * h / 2)) * ((u + h / 2) * (v - 5 * h / 2) * Qs p (u - h) h + (v - 3 * u - h) * (u - 3 * h / 2) ^ p)

/-- `D_p(u, h)` -/
noncomputable def Dp (p u h : ℝ) : ℝ := Dh p u (1 - u) h

lemma Dp_mul {p u h : ℝ} (h1 : 7 * |h| / 2 < u) (h2 : 7 * |h| / 2 < 1 - u) :
    h * Dp p u h = Hp p (u + h / 2) h - Hp p (u - h / 2) h := by
  have a1 := le_abs_self h
  have a2 := neg_abs_le h
  have a3 := abs_nonneg h
  have q1 := Qs_mul (p := p) (w := 1 - u) (h := h) (by linarith) (by linarith)
  have q2 := Qs_mul (p := p) (w := u - 3 * h) (h := h) (by linarith) (by linarith)
  have q3 := Qs_mul (p := p) (w := 1 - u - 2 * h) (h := h) (by linarith) (by linarith)
  have q4 := Qs_mul (p := p) (w := u - h) (h := h) (by linarith) (by linarith)
  rw [show u - 3 * h + h / 2 = u - 5 * h / 2 by ring, show u - 3 * h - h / 2 = u - 7 * h / 2 by ring] at q2
  rw [show 1 - u - 2 * h + h / 2 = 1 - u - 3 * h / 2 by ring, show 1 - u - 2 * h - h / 2 = 1 - u - 5 * h / 2 by ring] at q3
  rw [show u - h + h / 2 = u - h / 2 by ring, show u - h - h / 2 = u - 3 * h / 2 by ring] at q4
  unfold Dp Dh Hp
  rw [show 1 - (u + h / 2) = 1 - u - h / 2 by ring, show 1 - (u - h / 2) = 1 - u + h / 2 by ring,
    show u + h / 2 - 3 * h = u - 5 * h / 2 by ring, show u - h / 2 - 3 * h = u - 7 * h / 2 by ring,
    show 1 - u - h / 2 - 2 * h = 1 - u - 5 * h / 2 by ring, show 1 - u + h / 2 - 2 * h = 1 - u - 3 * h / 2 by ring,
    show u + h / 2 - h = u - h / 2 by ring, show u - h / 2 - h = u - 3 * h / 2 by ring]
  linear_combination (-(u - h / 2) * (u - 3 * h / 2) * (u - 5 * h / 2) * (u + h / 2)) * q1 +
    (4 * (u - h / 2) * (u - 3 * h / 2) * (u + h / 2) * (1 - u - h / 2)) * q2 -
    (6 * (u - h / 2) * (1 - u - h / 2) * (u + h / 2) * (1 - u - 3 * h / 2)) * q3 +
    (4 * (1 - u - h / 2) * (1 - u - 3 * h / 2) * (u + h / 2) * (1 - u - 5 * h / 2)) * q4

lemma Dp_zero {p u : ℝ} (h0 : 0 < u) (h1 : u < 1) : Dp p u 0 = Fd p u := by
  unfold Dp Dh Fd
  simp only [zero_div, mul_zero, sub_zero, add_zero]
  rw [Qs_zero (by linarith), Qs_zero h0]
  ring

section analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P U H : E → ℝ} {x : E}

lemma Dp_analyticAt' (hP : AnalyticAt ℝ P x) (hU : AnalyticAt ℝ U x) (hH : AnalyticAt ℝ H x) (h0 : H x = 0)
    (hu : 0 < U x) (hu1 : U x < 1) : AnalyticAt ℝ (fun y => Dp (P y) (U y) (H y)) x := by
  have hV : AnalyticAt ℝ (fun y => 1 - U y) x := analyticAt_const.sub hU
  have hv : 0 < 1 - U x := by linarith
  have hc : ∀ c : ℝ, AnalyticAt ℝ (fun y => c * H y) x := fun c => analyticAt_const.mul hH
  have hc2 : ∀ c : ℝ, AnalyticAt ℝ (fun y => c * H y / 2) x := fun c => (hc c).div analyticAt_const (by norm_num)
  have hH2 : AnalyticAt ℝ (fun y => H y / 2) x := hH.div analyticAt_const (by norm_num)
  have r1 : AnalyticAt ℝ (fun y => (1 - U y + H y / 2) ^ P y) x := analyticAt_rpow' (hV.add hH2) hP (by simpa [h0] using hu1)
  have r2 : AnalyticAt ℝ (fun y => (U y - 7 * H y / 2) ^ P y) x := analyticAt_rpow' (hU.sub (hc2 7)) hP (by simpa [h0] using hu)
  have r3 : AnalyticAt ℝ (fun y => (1 - U y - 3 * H y / 2) ^ P y) x := analyticAt_rpow' (hV.sub (hc2 3)) hP (by simpa [h0] using hu1)
  have r4 : AnalyticAt ℝ (fun y => (U y - 3 * H y / 2) ^ P y) x := analyticAt_rpow' (hU.sub (hc2 3)) hP (by simpa [h0] using hu)
  have q1 : AnalyticAt ℝ (fun y => Qs (P y) (1 - U y) (H y)) x := Qs_analyticAt hP hV hH h0 hv
  have q2 : AnalyticAt ℝ (fun y => Qs (P y) (U y - 3 * H y) (H y)) x := Qs_analyticAt hP (hU.sub (hc 3)) hH h0 (by simpa [h0] using hu)
  have q3 : AnalyticAt ℝ (fun y => Qs (P y) (1 - U y - 2 * H y) (H y)) x := Qs_analyticAt hP (hV.sub (hc 2)) hH h0 (by simpa [h0] using hu1)
  have q4 : AnalyticAt ℝ (fun y => Qs (P y) (U y - H y) (H y)) x := Qs_analyticAt hP (hU.sub hH) hH h0 (by simpa [h0] using hu)
  have u1 := hU.sub hH2
  have u3 := hU.sub (hc2 3)
  have u5 := hU.sub (hc2 5)
  have up := hU.add hH2
  have v1 := hV.sub hH2
  have v3 := hV.sub (hc2 3)
  have v5 := hV.sub (hc2 5)
  have l1 : AnalyticAt ℝ (fun y => 3 * (1 - U y) - U y + H y) x := ((analyticAt_const.mul hV).sub hU).add hH
  have l2 : AnalyticAt ℝ (fun y => 2 * (1 - U y) - 2 * U y) x := (analyticAt_const.mul hV).sub (analyticAt_const.mul hU)
  have l3 : AnalyticAt ℝ (fun y => 1 - U y - 3 * U y - H y) x := (hV.sub (analyticAt_const.mul hU)).sub hH
  unfold Dp Dh
  exact ((((u1.mul u3).mul u5).mul ((analyticAt_const.mul r1).sub (up.mul q1))).add
    ((analyticAt_const.mul (u1.mul u3)).mul (((up.mul v1).mul q2).add (l1.mul r2)))).add
    ((analyticAt_const.mul (u1.mul v1)).mul ((l2.mul r3).sub ((up.mul v3).mul q3))) |>.add
    ((analyticAt_const.mul (v1.mul v3)).mul (((up.mul v5).mul q4).add (l3.mul r4)))

/-- `H_p(u, h)` is analytic near `h = 0`. -/
lemma Hp_analyticAt (hP : AnalyticAt ℝ P x) (hU : AnalyticAt ℝ U x) (hH : AnalyticAt ℝ H x) (h0 : H x = 0)
    (hu : 0 < U x) (hu1 : U x < 1) : AnalyticAt ℝ (fun y => Hp (P y) (U y) (H y)) x := by
  have hV : AnalyticAt ℝ (fun y => 1 - U y) x := analyticAt_const.sub hU
  have hc : ∀ c : ℝ, AnalyticAt ℝ (fun y => c * H y) x := fun c => analyticAt_const.mul hH
  have r1 : AnalyticAt ℝ (fun y => (1 - U y) ^ P y) x := analyticAt_rpow' hV hP (by linarith)
  have r2 : AnalyticAt ℝ (fun y => (U y - 3 * H y) ^ P y) x := analyticAt_rpow' (hU.sub (hc 3)) hP (by simpa [h0] using hu)
  have r3 : AnalyticAt ℝ (fun y => (1 - U y - 2 * H y) ^ P y) x := analyticAt_rpow' (hV.sub (hc 2)) hP (by simpa [h0] using hu1)
  have r4 : AnalyticAt ℝ (fun y => (U y - H y) ^ P y) x := analyticAt_rpow' (hU.sub hH) hP (by simpa [h0] using hu)
  have u1 := hU.sub hH
  have u2 := hU.sub (hc 2)
  have u3 := hU.sub (hc 3)
  have v1 := hV.sub hH
  have v2 := hV.sub (hc 2)
  unfold Hp
  exact ((((((hU.mul u1).mul u2).mul u3).mul r1).add
    (((analyticAt_const.mul ((hU.mul u1).mul u2)).mul hV).mul r2)).add
    (((analyticAt_const.mul (hU.mul u1)).mul (hV.mul v1)).mul r3)).add
    (((analyticAt_const.mul hU).mul ((hV.mul v1).mul v2)).mul r4)

end analytic

lemma Dp_analyticAt {p u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    AnalyticAt ℝ (fun v : (ℝ × ℝ) × ℝ => Dp v.1.1 v.2 v.1.2) ((p, 0), u) :=
  Dp_analyticAt' (AnalyticAt.comp (g := Prod.fst) analyticAt_fst analyticAt_fst) analyticAt_snd
    (AnalyticAt.comp (g := Prod.snd) analyticAt_snd analyticAt_fst) rfl h0 h1

lemma Hp_analyticAt_pair {p u : ℝ} (h0 : 0 < u) (h1 : u < 1) : AnalyticAt ℝ (fun v : ℝ × ℝ => Hp p v.1 v.2) (u, 0) :=
  Hp_analyticAt analyticAt_const analyticAt_fst analyticAt_snd rfl h0 h1

/-- `∂_h D_p = ∂_u ∂_h H_p` at `h = 0`: compare the second derivatives of both sides of `Dp_mul`. -/
lemma Dp_deriv {p u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    deriv (fun h => Dp p u h) 0 = deriv (fun u => deriv (fun h => Hp p u h) 0) u := by
  have hD : AnalyticAt ℝ (fun h => Dp p u h) 0 := Dp_analyticAt' analyticAt_const analyticAt_const analyticAt_id rfl h0 h1
  have hf := Hp_analyticAt_pair (p := p) h0 h1
  obtain ⟨-, s1⟩ := second hf (1 / 2)
  obtain ⟨-, s2⟩ := second hf (-(1 / 2))
  have hφ : ∀ z : ℝ, AnalyticAt ℝ (fun t : ℝ => Hp p (u + z * t) t) 0 := fun z =>
    Hp_analyticAt analyticAt_const (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) analyticAt_id rfl (by simpa using h0) (by simpa using h1)
  have hev : (fun h => h * Dp p u h) =ᶠ[𝓝 0] fun h => Hp p (u + 1 / 2 * h) h - Hp p (u + -(1 / 2) * h) h := by
    have hc : Tendsto (fun h : ℝ => 7 * |h| / 2) (𝓝 0) (𝓝 0) := (by fun_prop : Continuous fun h : ℝ => 7 * |h| / 2).tendsto' _ _ (by simp)
    filter_upwards [hc.eventually (gt_mem_nhds h0), hc.eventually (gt_mem_nhds (by linarith : 0 < 1 - u))] with h a b
    rw [Dp_mul a b]
    congr 2 <;> ring
  have e1 : deriv (deriv fun h => h * Dp p u h) 0 = 2 * deriv (fun h => Dp p u h) 0 := by
    have : deriv (fun h => h * Dp p u h) =ᶠ[𝓝 0] fun h => Dp p u h + h * deriv (fun h => Dp p u h) h := by
      filter_upwards [hD.eventually_analyticAt] with h hh
      have := ((hasDerivAt_id' h).fun_mul hh.differentiableAt.hasDerivAt).deriv
      rwa [one_mul] at this
    rw [this.deriv_eq]
    have h3 := hD.differentiableAt.hasDerivAt.fun_add ((hasDerivAt_id' (0 : ℝ)).fun_mul hD.deriv.differentiableAt.hasDerivAt)
    refine (h3.congr_deriv ?_).deriv
    ring
  have e2 : deriv (deriv fun h => h * Dp p u h) 0 =
      deriv (deriv fun t => Hp p (u + 1 / 2 * t) t) 0 - deriv (deriv fun t => Hp p (u + -(1 / 2) * t) t) 0 := by
    rw [hev.deriv.deriv_eq]
    have : deriv (fun h => Hp p (u + 1 / 2 * h) h - Hp p (u + -(1 / 2) * h) h) =ᶠ[𝓝 0]
        fun h => deriv (fun t => Hp p (u + 1 / 2 * t) t) h - deriv (fun t => Hp p (u + -(1 / 2) * t) t) h := by
      filter_upwards [(hφ (1 / 2)).eventually_analyticAt, (hφ (-(1 / 2))).eventually_analyticAt] with h a b
      exact deriv_fun_sub a.differentiableAt b.differentiableAt
    rw [this.deriv_eq]
    exact deriv_fun_sub (hφ (1 / 2)).deriv.differentiableAt (hφ (-(1 / 2))).deriv.differentiableAt
  simp only at s1 s2
  rw [e1, s1, s2] at e2
  linarith

lemma Hp_zero (p : ℝ) : (fun u => Hp p u 0) = G p := by
  funext u
  simp only [Hp, G, sub_zero, mul_zero]
  ring

lemma Hp_deriv1 {p u : ℝ} (h0 : 0 < u) (h1 : u < 1) : deriv (fun u => Hp p u 0) u = Fd p u := by
  rw [Hp_zero]
  exact (G_hasDerivAt h0 h1).deriv

lemma Hp_deriv2 {p u : ℝ} (h0 : 0 < u) (h1 : u < 1) : deriv (deriv fun u => Hp p u 0) u = deriv (Fd p) u := by
  have : deriv (fun u => Hp p u 0) =ᶠ[𝓝 u] Fd p := by
    filter_upwards [Ioo_mem_nhds h0 h1] with y hy
    exact Hp_deriv1 hy.1 hy.2
  exact this.deriv_eq

end PowersFive.Sz
