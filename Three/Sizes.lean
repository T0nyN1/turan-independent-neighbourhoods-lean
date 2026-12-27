import Three.Sizes.Ties
import Three.Sizes.Hat

/-!
# Section 5: the sizes of the parts

`ties : Ties` is in `Three/Sizes/Ties.lean`, `splitUnique : SplitUnique` in `Three/Sizes/Split.lean` and
`splitMonotone : SplitMonotone` in `Three/Sizes/Mono.lean`. This file contains `sizes : Sizes` (Theorem 5.3).
-/

namespace Three

open Set Filter Topology

lemma Hp_continuousAt {X : Type*} [TopologicalSpace X] {A U H : X → ℝ} {x : X} (hA : ContinuousAt A x) (hU : ContinuousAt U x)
    (hH : ContinuousAt H x) (h : 0 < A x) : ContinuousAt (fun y => Hp (A y) (U y) (H y)) x := by
  have r1 : ContinuousAt (fun y => (1 - U y) ^ A y) x := (continuousAt_const.sub hU).rpow hA (Or.inr h)
  have r2 : ContinuousAt (fun y => (U y - H y) ^ A y) x := (hU.sub hH).rpow hA (Or.inr h)
  unfold Hp
  exact ((hU.mul (hU.sub hH)).mul r1).add (((continuousAt_const.mul hU).mul (continuousAt_const.sub hU)).mul r2)

/-- A size that is at least as good as one close to `α_p n` is itself close to `α_p n`, uniformly in `p`. -/
lemma concentration {α : ℝ → ℝ} (hα : IsSplit α) {P₀ P r : ℝ} (h1 : 1 < P₀) (hr : 0 < r) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ x ∈ Icc P₀ P ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), |x.2.2 - α x.1| ≤ |h| →
      Hp x.1 x.2.2 h ≤ Hp x.1 x.2.1 h → |x.2.1 - α x.1| < r := by
  refine unif (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    (P := fun (x : ℝ × ℝ × ℝ) h => |x.2.2 - α x.1| ≤ |h| → Hp x.1 x.2.2 h ≤ Hp x.1 x.2.1 h → |x.2.1 - α x.1| < r) ?_
  rintro ⟨p, u, u'⟩ ⟨hp, hu, hu'⟩
  simp only at hp hu hu'
  have hp1 : 1 < p := h1.trans_le hp.1
  obtain ⟨a1, a2, a3, a4, a5⟩ := hα.spec hp1
  have cp : ContinuousAt (fun z : (ℝ × ℝ × ℝ) × ℝ => z.1.1) ((p, u, u'), 0) := by fun_prop
  have cu : ContinuousAt (fun z : (ℝ × ℝ × ℝ) × ℝ => z.1.2.1) ((p, u, u'), 0) := by fun_prop
  have cu' : ContinuousAt (fun z : (ℝ × ℝ × ℝ) × ℝ => z.1.2.2) ((p, u, u'), 0) := by fun_prop
  have ch : ContinuousAt (fun z : (ℝ × ℝ × ℝ) × ℝ => z.2) ((p, u, u'), 0) := by fun_prop
  have cα : ContinuousAt (fun z : (ℝ × ℝ × ℝ) × ℝ => α z.1.1) ((p, u, u'), 0) :=
    ContinuousAt.comp (g := α) (f := fun z : (ℝ × ℝ × ℝ) × ℝ => z.1.1) ((splitMonotone α hα).1 p hp1).continuousAt cp
  by_cases hc : |u - α p| < r
  · filter_upwards [(cu.sub cα).abs.eventually (gt_mem_nhds hc)] with z hz _ _
    exact hz
  by_cases hc' : u' = α p
  · have hu0 : u ≠ α p := fun h => hc (by rw [h, sub_self, abs_zero]; exact hr)
    have hlt : Hp p u 0 < Hp p u' 0 := by
      have e : ∀ x, Hp p x 0 = F (fun t => t ^ p) x := fun x => congrFun (Hp_zero p) x
      rw [e, e, hc']
      exact F_lt_of_zero hp1 a1 a2 a4 a5 hu hu0
    have hp0 : 0 < p := by linarith
    have c1 := Hp_continuousAt cp cu ch hp0
    have c2 := Hp_continuousAt cp cu' ch hp0
    filter_upwards [c1.eventually_lt c2 hlt] with z hz _ h2
    exact absurd h2 (not_le.2 hz)
  · have hlt : |(0 : ℝ)| < |u' - α p| := by rw [abs_zero]; exact abs_pos.2 (sub_ne_zero.2 hc')
    filter_upwards [ch.abs.eventually_lt (cu'.sub cα).abs hlt] with z hz h1 _
    exact absurd h1 (not_le.2 hz)

/-- The coefficient `β_p`. -/
lemma hat_deriv {α : ℝ → ℝ} (hα : IsSplit α) {αh : ℝ × ℝ → ℝ} {p : ℝ} (hp : 1 < p) (ha : AnalyticAt ℝ αh (p, 0))
    (h0 : αh (p, 0) = α p) (hz : ∀ᶠ v : ℝ × ℝ in 𝓝 (p, 0), Dp v.1 (αh v) v.2 = 0) :
    fderiv ℝ αh (p, 0) (0, 1) =
      -(deriv (fun u => deriv (fun h => Hp p u h) 0) (α p) / deriv (deriv fun u => Hp p u 0) (α p)) := by
  obtain ⟨a1, a2, a3, -, -⟩ := hα.spec hp
  have a0 : 0 < α p := by linarith
  rw [Hp_deriv a0 a2, Hp_deriv2 a0 a2]
  have hneg := Fd_deriv_neg hp a1.le a2 a3
  have hψ : HasDerivAt (fun h => αh (p, h)) (fderiv ℝ αh (p, 0) (0, 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := αh) (f := fun h : ℝ => (p, h)) 0 ha.differentiableAt.hasFDerivAt
      ((hasDerivAt_const (0 : ℝ) p).prodMk (hasDerivAt_id' (0 : ℝ)))
  have hD : DifferentiableAt ℝ (fun v : ℝ × ℝ => Dp p v.2 v.1) (0, αh (p, 0)) := by
    rw [h0]
    have h1 := (Dp_analyticAt (p := p) a0 a2).differentiableAt
    exact DifferentiableAt.comp (g := fun v : (ℝ × ℝ) × ℝ => Dp v.1.1 v.2 v.1.2) (f := fun v : ℝ × ℝ => ((p, v.1), v.2)) (0, α p) h1
      (by fun_prop)
  have hz' : ∀ᶠ h in 𝓝 (0 : ℝ), Dp p (αh (p, h)) h = 0 :=
    ((by fun_prop : Continuous fun h : ℝ => (p, h)).tendsto 0).eventually hz
  have h := implicit_deriv (f := fun v : ℝ × ℝ => Dp p v.2 v.1) (ψ := fun h => αh (p, h)) hD hψ.differentiableAt hz'
  simp only [h0, hψ.deriv, Dp_deriv a0 a2] at h
  have hev : (fun u => Dp p u 0) =ᶠ[𝓝 (α p)] Fd p := by
    filter_upwards [Ioo_mem_nhds a0 a2] with y hy
    exact Dp_zero hy.1 hy.2
  rw [hev.deriv_eq] at h
  rw [← neg_div, eq_div_iff hneg.ne]
  linarith

/-- Theorem 5.3. -/
theorem sizes : Sizes := by
  intro α hα P₀ P h1 hP
  obtain ⟨r, αh, hr, hwin, hanti, hloc⟩ := exists_hat hα (P := P) h1
  have hgt : ∀ p ∈ Icc P₀ P, 1 < p := fun p hp => h1.trans_le hp.1
  have h0 : ∀ p ∈ Icc P₀ P, αh (p, 0) = α p := fun p hp => (hloc p hp).2.self_of_nhds.2.2
  have hKc : IsCompact (Icc P₀ P) := isCompact_Icc
  have hβ : ∀ p ∈ Icc P₀ P, fderiv ℝ αh (p, 0) (0, 1) =
      -(deriv (fun u => deriv (fun h => Hp p u h) 0) (α p) / deriv (deriv fun u => Hp p u 0) (α p)) := fun p hp =>
    hat_deriv hα (hgt p hp) (hloc p hp).1 (h0 p hp) ((hloc p hp).2.mono fun v hv => hv.2.1)
  set β : ℝ → ℝ := fun p => fderiv ℝ αh (p, 0) (0, 1) with hβdef
  -- uniform statements for small `h`
  have e1 : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ p ∈ Icc P₀ P, |αh (p, h) - α p| < r ∧ Dp p (αh (p, h)) h = 0 :=
    unif hKc (P := fun p h => |αh (p, h) - α p| < r ∧ Dp p (αh (p, h)) h = 0) fun p hp =>
      (hloc p hp).2.mono fun v hv => ⟨hv.1, hv.2.1⟩
  have e2 := concentration hα (P := P) h1 (half_pos hr)
  obtain ⟨C₁, hC₁, e3⟩ := taylor_unif hKc fun p hp => (hloc p hp).1
  have e4 : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ p ∈ Icc P₀ P, AnalyticAt ℝ αh (p, h) ∧ 0 < fderiv ℝ αh (p, h) (1, 0) := by
    refine unif hKc (P := fun p h => AnalyticAt ℝ αh (p, h) ∧ 0 < fderiv ℝ αh (p, h) (1, 0)) fun p hp => ?_
    have ha := (hloc p hp).1
    have hd : HasDerivAt (fun q => αh (q, 0)) (fderiv ℝ αh (p, 0) (1, 0)) p :=
      HasFDerivAt.comp_hasDerivAt (l := αh) (f := fun q : ℝ => (q, (0 : ℝ))) p ha.differentiableAt.hasFDerivAt
        ((hasDerivAt_id' p).prodMk (hasDerivAt_const p (0 : ℝ)))
    have hev : (fun q => αh (q, 0)) =ᶠ[𝓝 p] α := by
      have := ((by fun_prop : Continuous fun q : ℝ => (q, (0 : ℝ))).tendsto p).eventually (hloc p hp).2
      exact this.mono fun q hq => hq.2.2
    have hpos : 0 < fderiv ℝ αh (p, 0) (1, 0) := by
      rw [← hd.deriv, hev.deriv_eq]
      exact (splitMonotone α hα).2 p (hgt p hp)
    have hc : ContinuousAt (fun v => fderiv ℝ αh v (1, 0)) (p, 0) := ha.fderiv.continuousAt.clm_apply continuousAt_const
    exact ha.eventually_analyticAt.and (hc.eventually (lt_mem_nhds hpos))
  have e5 : ∀ᶠ h in 𝓝 (0 : ℝ), |h| < r / 2 := by
    have : ContinuousAt (fun h : ℝ => |h|) 0 := continuous_abs.continuousAt
    exact this.eventually (gt_mem_nhds (by simpa using hr))
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (e1.and (e2.and (e3.and (e4.and e5)))))
  -- the rule
  have rule : ∀ n ≥ max N 4, ∀ p ∈ Icc P₀ P, ∀ m : ℕ, BestSize (fun t => t ^ p) n m ↔ Nearest m (n * αh (p, 1 / n)) := by
    intro n hn p hp
    obtain ⟨f1, f2, f3, f4, f5⟩ := hN n (le_trans (le_max_left _ _) hn)
    have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
    have hn0 : (0 : ℝ) < n := by positivity
    have hh0 : (0 : ℝ) < 1 / n := by positivity
    rw [abs_of_pos hh0] at f5
    refine nearest_rule hn4 f5 (hwin p hp) (hanti p hp _ (by rw [abs_of_pos hh0]; linarith)) (f1 p hp).1 (f1 p hp).2 fun m hm => ?_
    obtain ⟨a1, a2, -, -, -⟩ := hα.spec (hgt p hp)
    set k := ⌈α p * n⌉₊ with hk
    have k1 : α p * n ≤ k := Nat.le_ceil _
    have k2 : (k : ℝ) < α p * n + 1 := Nat.ceil_lt_add_one (by nlinarith)
    have k3 : k ≤ n := Nat.ceil_le.2 (by nlinarith)
    have k4 : 1 ≤ k := Nat.ceil_pos.2 (by nlinarith)
    have hdiv : ∀ j : ℕ, j ≤ n → (j : ℝ) / n ∈ Icc (0 : ℝ) 1 := fun j hj =>
      ⟨by positivity, by rw [div_le_one hn0]; exact_mod_cast hj⟩
    refine f2 (p, (m : ℝ) / n, (k : ℝ) / n) ⟨hp, hdiv m hm.2.1, hdiv k k3⟩ ?_ ?_
    · simp only
      rw [abs_of_pos hh0, abs_le]
      have e : (k : ℝ) / n - α p = (k - α p * n) / n := by field_simp
      rw [e]
      constructor
      · have : 0 ≤ ((k : ℝ) - α p * n) / n := div_nonneg (by linarith) hn0.le
        linarith
      · gcongr; linarith
    · exact (f_le_iff p (by omega) k m).1 (hm.2.2 k k4 k3)
  have expand : ∀ n ≥ max N 4, ∀ p ∈ Icc P₀ P, |n * αh (p, 1 / n) - (α p * n + β p)| ≤ C₁ / n := by
    intro n hn p hp
    obtain ⟨f1, f2, f3, f4, f5⟩ := hN n (le_trans (le_max_left _ _) hn)
    have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
    have hn0 : (0 : ℝ) < n := by positivity
    have h2 := f3 p hp
    rw [h0 p hp] at h2
    have e : (n : ℝ) * αh (p, 1 / n) - (α p * n + β p) = n * (αh (p, 1 / n) - α p - 1 / n * β p) := by field_simp; ring
    rw [e, abs_mul, abs_of_pos hn0]
    calc (n : ℝ) * |αh (p, 1 / n) - α p - 1 / n * β p| ≤ n * (C₁ * (1 / n) ^ 2) := by gcongr
      _ = C₁ / n := by field_simp
  have hL : P₀ ∈ Icc P₀ P := left_mem_Icc.2 hP.le
  have hR : P ∈ Icc P₀ P := right_mem_Icc.2 hP.le
  set C : ℝ := 1 + 2 * C₁ + |β P₀| + |β P| with hC
  have hCC : C₁ ≤ C := by rw [hC]; linarith [abs_nonneg (β P₀), abs_nonneg (β P)]
  refine ⟨max N 4, C, αh, ?_, h0, rule, ?_, ?_⟩
  · rintro ⟨p, h⟩ ⟨hp, hh⟩
    simp only [mem_singleton_iff] at hh
    subst hh
    exact (hloc p hp).1
  · intro n hn p hp
    rw [← hβ p hp]
    refine (expand n hn p hp).trans ?_
    gcongr
  · intro n hn
    obtain ⟨f1, f2, f3, f4, f5⟩ := hN n (le_trans (le_max_left _ _) hn)
    have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
    have hn4' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    have hn0 : (0 : ℝ) < n := by positivity
    have hh0 : (0 : ℝ) < 1 / n := by positivity
    set g : ℝ → ℝ := fun p => n * αh (p, 1 / n) with hg
    have hgpos : ∀ p ∈ Icc P₀ P, 1 / 2 ≤ g p := by
      intro p hp
      have h2 := (hwin p hp _ (f1 p hp).1).1
      show 1 / 2 ≤ (n : ℝ) * αh (p, 1 / n)
      nlinarith
    have hder : ∀ p ∈ Icc P₀ P, HasDerivAt g (n * fderiv ℝ αh (p, 1 / n) (1, 0)) p := fun p hp =>
      (HasFDerivAt.comp_hasDerivAt (l := αh) (f := fun q : ℝ => (q, 1 / (n : ℝ))) p (f4 p hp).1.differentiableAt.hasFDerivAt
        ((hasDerivAt_id' p).prodMk (hasDerivAt_const p (1 / (n : ℝ))))).const_mul (n : ℝ)
    have hcont : ContinuousOn g (Icc P₀ P) := fun p hp => (hder p hp).continuousAt.continuousWithinAt
    have hmono : StrictMonoOn g (Icc P₀ P) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun p hp => ?_
      have hp' := interior_subset hp
      rw [(hder p hp').deriv]
      exact mul_pos hn0 (f4 p hp').2
    have hset : {p ∈ Icc P₀ P | ∃ m₁ m₂, m₁ ≠ m₂ ∧ BestSize (fun t => t ^ p) n m₁ ∧ BestSize (fun t => t ^ p) n m₂} =
        {p ∈ Icc P₀ P | ∃ k : ℕ, g p = k + 1 / 2} := by
      ext p
      refine and_congr_right fun hp => ?_
      rw [← two_nearest_iff (g p) (by linarith [hgpos p hp])]
      simp only [rule n hn p hp, hg]
    rw [hset]
    obtain ⟨c1, c2⟩ := count_half hP hmono hcont (hgpos P₀ hL)
    refine ⟨c1, ?_⟩
    have x1 := expand n hn P₀ hL
    have x2 := expand n hn P hR
    have x3 : C₁ / n ≤ C₁ := div_le_self hC₁ (by linarith)
    have y1 := abs_le.1 (x1.trans x3)
    have y2 := abs_le.1 (x2.trans x3)
    have y3 := abs_le.1 c2
    simp only [hg] at y3
    have z1 := abs_le.1 (le_refl |β P₀|)
    have z2 := abs_le.1 (le_refl |β P|)
    rw [abs_le, hC]
    constructor
    · linarith [y1.1, y1.2, y2.1, y2.2, y3.1, y3.2, z1.1, z1.2, z2.1, z2.2]
    · linarith [y1.1, y1.2, y2.1, y2.2, y3.1, y3.2, z1.1, z1.2, z2.1, z2.2]

end Three
