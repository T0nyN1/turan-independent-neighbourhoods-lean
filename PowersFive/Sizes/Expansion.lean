import PowersFive.Sizes.Rate

/-!
# The expansion of the maximum in Lemma 2.4

`H_p(m/n, 1/n)` is expanded along the line `h ↦ (α_p + z h, h)`, `z = m - n α_p`, uniformly for bounded `z`.
-/

namespace PowersFive.Sz

open Set Filter Topology Powers
open Powers.Sz (unif taylor_unif)

/-- If `m` is an integer nearest to `x` and `|x - c| ≤ δ`, then `(m - c)²` is close to the square of the distance of `c` to the integers. -/
lemma toInt_close {m : ℕ} {x c δ : ℝ} (hm : |(m : ℝ) - x| ≤ 1 / 2) (hc : |x - c| ≤ δ) : |(m - c) ^ 2 - toInt c ^ 2| ≤ 2 * δ * (1 + 2 * δ) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hc
  unfold toInt
  set k := round c with hk
  have h1 : |c - k| ≤ |c - m| := by exact_mod_cast round_le c (m : ℤ)
  have h2 : |c - k| ≤ 1 / 2 := abs_sub_round c
  have h3 : |(m : ℝ) - x| ≤ |(k : ℝ) - x| := by
    by_cases h : (m : ℤ) = k
    · have : (k : ℝ) = m := by rw [← h]; simp
      rw [this]
    · have h4 : (1 : ℝ) ≤ |((m : ℤ) : ℝ) - k| := by
        have : 1 ≤ |(m : ℤ) - k| := Int.one_le_abs (sub_ne_zero.2 h)
        exact_mod_cast this
      have h5 : |((m : ℤ) : ℝ) - k| ≤ |(m : ℝ) - x| + |(k : ℝ) - x| := by
        rw [abs_sub_comm (k : ℝ) x]
        simpa using abs_sub_le (m : ℝ) x k
      linarith
  have h4 : |c - m| ≤ |c - k| + 2 * δ := by
    have a1 : |c - m| ≤ |x - c| + |(m : ℝ) - x| := by
      rw [abs_sub_comm c m, add_comm]; exact abs_sub_le _ _ _
    have a2 : |(k : ℝ) - x| ≤ |c - k| + |x - c| := by
      rw [abs_sub_comm c k, abs_sub_comm x c]; exact abs_sub_le _ _ _
    linarith
  have e : (m - c) ^ 2 - |c - k| ^ 2 = (|c - m| - |c - k|) * (|c - m| + |c - k|) := by
    have : (m - c) ^ 2 = |c - m| ^ 2 := by rw [sq_abs]; ring
    rw [this]; ring
  have h5 := abs_nonneg (c - k)
  rw [e, abs_of_nonneg (mul_nonneg (by linarith) (by linarith [abs_nonneg (c - m)]))]
  exact mul_le_mul (by linarith) (by linarith) (by linarith [abs_nonneg (c - m)]) (by linarith)

/-- `L(p) = 24 λ_{5,p}` is the value of `H_p` at `(α_p, 0)`. -/
lemma Hp_alpha {α : ℝ → ℝ} (hα : IsSplit α) {p : ℝ} (hp : 1 ≤ p) : Hp p (α p) 0 = 24 * lam 5 p := by
  obtain ⟨h1, h2⟩ := hα p hp
  have h3 : F 5 p (α p) = lam 5 p := le_antisymm (F_le_lam (by linarith) h1) (lam_le_of h2)
  have h4 : Hp p (α p) 0 = G p (α p) := congrFun (Hp_zero p) (α p)
  rw [h4, ← h3, F_eq_G hp]
  ring

/-- `H_uu` is bounded on `[1, P]`. -/
lemma exists_Huu_bound {α β : ℝ → ℝ} (hα : IsSplit α) (hβ : Ext α β) (P : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ Icc 1 P, |deriv (Fd p) (β p)| ≤ B := by
  have hc : ContinuousOn (fun p => fderiv ℝ (fun v : ℝ × ℝ => Fd v.1 v.2) (p, β p) (0, 1)) (Icc 1 P) := by
    intro p hp
    obtain ⟨a1, a2, -⟩ := spec hα hp.1
    rw [← hβ.1 p hp.1] at a1 a2
    have h1 := (Fd_analyticAt (p := p) (by linarith : 0 < β p) a2).fderiv.continuousAt
    have h2 : ContinuousAt (fun p => (p, β p)) p := continuousAt_id.prodMk (hβ.2 p hp.1).1.continuousAt
    exact ((ContinuousAt.comp (f := fun p => (p, β p)) h1 h2).clm_apply continuousAt_const).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨|B|, abs_nonneg _, fun p hp => ?_⟩
  obtain ⟨a1, a2, -⟩ := spec hα hp.1
  rw [← hβ.1 p hp.1] at a1 a2
  have h1 : HasDerivAt (fun u => Fd p u) (fderiv ℝ (fun v : ℝ × ℝ => Fd v.1 v.2) (p, β p) (0, 1)) (β p) :=
    HasFDerivAt.comp_hasDerivAt (l := fun v : ℝ × ℝ => Fd v.1 v.2) (f := fun u : ℝ => (p, u)) (β p)
      (Fd_analyticAt (by linarith) a2).differentiableAt.hasFDerivAt ((hasDerivAt_const (β p) p).prodMk (hasDerivAt_id' (β p)))
  have h2 : deriv (Fd p) (β p) = _ := h1.deriv
  rw [h2]
  exact (hB p hp).trans (le_abs_self B)

/-- The best sizes differ from `n α_p` by a bounded number. -/
lemma exists_shift_bound {β : ℝ → ℝ} {P : ℝ} {η : ℝ × ℝ → ℝ} (hη : ∀ p ∈ Icc 1 P, AnalyticAt ℝ η (p, 0)) (h0 : ∀ p ∈ Icc 1 P, η (p, 0) = β p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h in 𝓝 (0 : ℝ), ∀ p ∈ Icc 1 P, |η (p, h) - β p| ≤ M * |h| := by
  have hc : ContinuousOn (fun p => fderiv ℝ η (p, 0) (0, 1)) (Icc 1 P) := fun p hp => by
    have h2 : ContinuousAt (fun p : ℝ => (p, (0 : ℝ))) p := by fun_prop
    exact ((ContinuousAt.comp (f := fun p : ℝ => (p, (0 : ℝ))) (hη p hp).fderiv.continuousAt h2).clm_apply continuousAt_const).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨C, hC, h⟩ := taylor_unif isCompact_Icc hη
  refine ⟨|B| + C, by positivity, ?_⟩
  have h1 : ∀ᶠ h in 𝓝 (0 : ℝ), |h| < 1 := continuous_abs.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [h, h1] with t ht ht1 p hp
  have a1 := ht p hp
  rw [h0 p hp] at a1
  have a2 : |fderiv ℝ η (p, 0) (0, 1)| ≤ |B| := (hB p hp).trans (le_abs_self B)
  have a3 : |η (p, t) - β p| ≤ |η (p, t) - β p - t * fderiv ℝ η (p, 0) (0, 1)| + |t * fderiv ℝ η (p, 0) (0, 1)| := by
    simpa using abs_add_le (η (p, t) - β p - t * fderiv ℝ η (p, 0) (0, 1)) (t * fderiv ℝ η (p, 0) (0, 1))
  rw [abs_mul] at a3
  have a4 : |t| * |fderiv ℝ η (p, 0) (0, 1)| ≤ |t| * |B| := by gcongr
  have a5 : C * t ^ 2 ≤ C * |t| := by
    rw [← sq_abs]
    gcongr
    nlinarith [abs_nonneg t]
  linarith

theorem sizesExpansion_aux : SizesExpansion := by
  intro α hα P hP
  obtain ⟨β, hβ⟩ := exists_ext hα
  obtain ⟨n₀, C₁, η, hana, h0, hrule, hexp, -⟩ := sizes α hα P hP
  have h0' : ∀ p ∈ Icc 1 P, η (p, 0) = β p := fun p hp => (h0 p hp).trans (hβ.1 p hp.1).symm
  obtain ⟨M, hM, hshift⟩ := exists_shift_bound (fun p hp => hana (p, 0) ⟨hp, rfl⟩) h0'
  obtain ⟨B, hB, hHuu⟩ := exists_Huu_bound hα hβ P
  -- the expansion along lines
  set g : (ℝ × ℝ) × ℝ → ℝ := fun v => Hp v.1.1 (β v.1.1 + v.1.2 * v.2) v.2 with hg
  have hgana : ∀ y ∈ Icc 1 P ×ˢ Icc (-(M + 1 / 2)) (M + 1 / 2), AnalyticAt ℝ g (y, 0) := by
    rintro ⟨p, z⟩ ⟨hp, -⟩
    simp only at hp
    obtain ⟨a1, a2, -⟩ := spec hα hp.1
    rw [← hβ.1 p hp.1] at a1 a2
    have c1 : AnalyticAt ℝ (fun v : (ℝ × ℝ) × ℝ => v.1.1) ((p, z), 0) := AnalyticAt.comp (g := Prod.fst) analyticAt_fst analyticAt_fst
    have c2 : AnalyticAt ℝ (fun v : (ℝ × ℝ) × ℝ => v.1.2) ((p, z), 0) := AnalyticAt.comp (g := Prod.snd) analyticAt_snd analyticAt_fst
    have c3 : AnalyticAt ℝ (fun v : (ℝ × ℝ) × ℝ => v.2) ((p, z), 0) := analyticAt_snd
    have c4 : AnalyticAt ℝ (fun v : (ℝ × ℝ) × ℝ => β v.1.1) ((p, z), 0) := AnalyticAt.comp (g := β) (hβ.2 p hp.1).1 c1
    exact Hp_analyticAt c1 (c4.add (c2.mul c3)) c3 rfl (by simp only [mul_zero, add_zero]; linarith) (by simp only [mul_zero, add_zero]; exact a2)
  obtain ⟨C₂, hC₂, htaylor⟩ := taylor_two_unif (isCompact_Icc.prod isCompact_Icc) hgana
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (hshift.and htaylor))
  refine ⟨max n₀ (max N 1), C₂ + B * (|C₁| * (1 + 2 * |C₁|)), ?_⟩
  intro n hn p hp A hA Hh Hhh Huh Huu eh ehh euh euu
  have hn1 : n ≥ n₀ := le_trans (le_max_left _ _) hn
  have hn2 : n ≥ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : 0 < n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn3
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn3
  obtain ⟨f1, f2⟩ := hN n hn2
  obtain ⟨a1, a2, a3, a4, -, -⟩ := spec hα hp.1
  have ha0 : 0 < α p := by linarith
  have hh0 : (0 : ℝ) < 1 / n := by positivity
  set m := A.card with hm
  have hbest := (hrule n hn1 p hp m).1 ⟨A, rfl, hA⟩
  have hcen := hexp n hn1 p hp
  rw [← euh, ← euu] at hcen
  set γ : ℝ := -(Huh / Huu) with hγ
  have hcen' : |n * η (p, 1 / n) - (α p * n + γ)| ≤ |C₁| / n := hcen.trans (by gcongr; exact le_abs_self _)
  have hHuu0 : Huu < 0 := by rw [euu, Hp_deriv2 ha0 a2]; exact a4
  have hHuuB : |Huu| ≤ B := by rw [euu, Hp_deriv2 ha0 a2, ← hβ.1 p hp.1]; exact hHuu p hp
  -- the shift
  set z : ℝ := m - n * α p with hz
  have hzM : z ∈ Icc (-(M + 1 / 2)) (M + 1 / 2) := by
    rw [mem_Icc, ← abs_le]
    have b1 := f1 p hp
    rw [abs_of_pos hh0, hβ.1 p hp.1] at b1
    have b2 : |n * η (p, 1 / n) - n * α p| ≤ M := by
      rw [← mul_sub, abs_mul, abs_of_pos hn0]
      calc (n : ℝ) * |η (p, 1 / n) - α p| ≤ n * (M * (1 / n)) := by gcongr
        _ = M := by field_simp
    calc |z| ≤ |(m : ℝ) - n * η (p, 1 / n)| + |n * η (p, 1 / n) - n * α p| := abs_sub_le _ _ _
      _ ≤ M + 1 / 2 := by linarith
  have ht := f2 (p, z) ⟨hp, hzM⟩
  obtain ⟨s1, s2⟩ := second (Hp_analyticAt_pair (p := p) ha0 a2) z
  simp only at s1 s2
  have eg : (fun t => g ((p, z), t)) = fun t => Hp p (α p + z * t) t := by
    funext t; simp only [hg]; rw [hβ.1 p hp.1]
  have eg0 : g ((p, z), 0) = 24 * lam 5 p := by
    rw [show g ((p, z), 0) = Hp p (α p + z * 0) 0 from congrFun eg 0, mul_zero, add_zero, Hp_alpha hα hp.1]
  have eg1 : g ((p, z), 1 / n) = 24 * (odd 5 A).S p / (n : ℝ) ^ (4 + p) := by
    rw [show g ((p, z), 1 / n) = Hp p (α p + z * (1 / n)) (1 / n) from congrFun eg (1 / n), S_eq_val hn3 A hp.1]
    have : α p + z * (1 / n) = (m : ℝ) / n := by rw [hz]; field_simp; ring
    have hpw : (0 : ℝ) < (n : ℝ) ^ (4 + p) := Real.rpow_pos_of_pos hn0 _
    have key : ∀ w v : ℝ, 0 < w → v = 24 * (w / 24 * v) / w := fun w v hw => by field_simp
    rw [this]
    exact key _ _ hpw
  rw [eg, eg0, eg1, s1, s2, Hp_deriv1 ha0 a2, a3, ← eh, ← ehh, ← euh, ← euu, mul_zero, zero_add, abs_of_pos hh0] at ht
  -- the square of the distance
  have hd := toInt_close hbest (c := n * α p + γ) (δ := |C₁| / n) (by rw [mul_comm (n : ℝ) (α p)]; exact hcen')
  have hsq : z ^ 2 * Huu + 2 * z * Huh + Hhh = Hhh - Huh ^ 2 / Huu + Huu * ((m : ℝ) - (n * α p + γ)) ^ 2 := by
    have h1 : (m : ℝ) - (n * α p + γ) = z + Huh / Huu := by rw [hz, hγ]; ring
    rw [h1]
    have := hHuu0.ne
    field_simp
    ring
  rw [hsq] at ht
  set X := 24 * (odd 5 A).S p / (n : ℝ) ^ (4 + p) with hX
  set D := ((m : ℝ) - (n * α p + γ)) ^ 2 with hD
  set T := toInt (n * α p + γ) ^ 2 with hT
  have e : X - (24 * lam 5 p + Hh / n + (Hhh - Huh ^ 2 / Huu + Huu * T) / (2 * (n : ℝ) ^ 2)) =
      (X - 24 * lam 5 p - 1 / n * Hh - (1 / (n : ℝ)) ^ 2 / 2 * (Hhh - Huh ^ 2 / Huu + Huu * D)) + Huu * (D - T) / (2 * (n : ℝ) ^ 2) := by
    field_simp
    ring
  rw [e]
  have h2 : |Huu * (D - T) / (2 * (n : ℝ) ^ 2)| ≤ B * (|C₁| * (1 + 2 * |C₁|)) / (n : ℝ) ^ 3 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) ^ 2)]
    have h3 : |D - T| ≤ 2 * (|C₁| / n) * (1 + 2 * |C₁|) := by
      refine hd.trans ?_
      have : |C₁| / n ≤ |C₁| := div_le_self (abs_nonneg _) hn1'
      gcongr
    calc |Huu| * |D - T| / (2 * (n : ℝ) ^ 2) ≤ B * (2 * (|C₁| / n) * (1 + 2 * |C₁|)) / (2 * (n : ℝ) ^ 2) := by gcongr
      _ = _ := by field_simp
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ C₂ * (1 / n) ^ 3 + B * (|C₁| * (1 + 2 * |C₁|)) / (n : ℝ) ^ 3 := add_le_add ht h2
    _ = _ := by field_simp

end PowersFive.Sz

namespace PowersFive

/-- The expansion of the maximum in Lemma 2.4. -/
theorem sizesExpansion : SizesExpansion := Sz.sizesExpansion_aux

end PowersFive
