import PowersFive.Glue.Linear
import PowersFive.Sizes.Mono

/-!
# Stability: `a` is close to the maximiser of `F_{5,p}`, uniformly in `p`
-/

namespace PowersFive

open Finset Powers

theorem F_joint (P : ℝ) : ContinuousOn (fun x : ℝ × ℝ => F 5 x.1 x.2) (Set.Icc 1 P ×ˢ Set.Icc 0 1) := by
  have h1 : ContinuousOn (fun x : ℝ × ℝ => x.2 ^ x.1) (Set.Icc 1 P ×ˢ Set.Icc 0 1) :=
    ContinuousOn.rpow continuousOn_snd continuousOn_fst fun x hx => Or.inr (by linarith [hx.1.1])
  have h2 : ContinuousOn (fun x : ℝ × ℝ => (1 - x.2) ^ x.1) (Set.Icc 1 P ×ˢ Set.Icc 0 1) :=
    ContinuousOn.rpow (continuousOn_const.sub continuousOn_snd) continuousOn_fst fun x hx => Or.inr (by linarith [hx.1.1])
  have h3 : Continuous fun x : ℝ × ℝ => 4 * x.2 ^ 3 * (1 - x.2) + 4 * x.2 * (1 - x.2) ^ 3 := by fun_prop
  have h4 : Continuous fun x : ℝ × ℝ => x.2 ^ 4 + 6 * x.2 ^ 2 * (1 - x.2) ^ 2 := by fun_prop
  have h := ((h3.continuousOn.mul h1).add (h4.continuousOn.mul h2)).div_const (24 : ℝ)
  refine h.congr fun x hx => ?_
  have := F_five hx.1.1 x.2
  simp only [Pi.add_apply, Pi.mul_apply]
  linarith

theorem split_eq_lam {α : ℝ → ℝ} (hα : IsSplit α) {p : ℝ} (hp : 1 ≤ p) : F 5 p (α p) = lam 5 p :=
  le_antisymm (F_le_lam (by linarith) (hα p hp).1) (lam_le_of (hα p hp).2)

theorem exists_isSplit (hS : SplitFive) : ∃ α : ℝ → ℝ, IsSplit α := by
  choose f hf using fun (p : ℝ) (hp : 1 ≤ p) => (hS.1 p hp).exists
  refine ⟨fun p => if h : 1 ≤ p then f p h else 0, fun p hp => ?_⟩
  simp only [hp, dite_true]
  exact hf p hp

theorem split_unique (hS : SplitFive) {α : ℝ → ℝ} (hα : IsSplit α) {p : ℝ} (hp : 1 ≤ p) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (h : F 5 p a = lam 5 p) :
    a = α p := by
  refine (hS.1 p hp).unique ⟨ha, fun a' ha' => ?_⟩ (hα p hp)
  rw [h]
  exact F_le_lam (by linarith) ha'

/-- Points where `F_{5,p}` is close to its maximum are close to the maximiser. -/
theorem near_max (hS : SplitFive) {α : ℝ → ℝ} (hα : IsSplit α) (P : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : ℝ, 1 ≤ p → p ≤ P → ∀ a ∈ Set.Icc (0 : ℝ) 1, 24 * lam 5 p - 24 * F 5 p a ≤ η → |a - α p| ≤ ζ := by
  have hαc : ContinuousOn α (Set.Icc 1 P) := (hS.2 α hα).2.1.mono fun x hx => hx.1
  have hR : IsCompact (Set.Icc (1 : ℝ) P ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hα2 : ContinuousOn (fun x : ℝ × ℝ => α x.1) (Set.Icc 1 P ×ˢ Set.Icc 0 1) := hαc.comp continuousOn_fst fun x hx => hx.1
  have hdc : ContinuousOn (fun x : ℝ × ℝ => |x.2 - α x.1|) (Set.Icc 1 P ×ˢ Set.Icc 0 1) := (continuousOn_snd.sub hα2).abs
  have hKc : IsCompact ((Set.Icc (1 : ℝ) P ×ˢ Set.Icc (0 : ℝ) 1) ∩ (fun x : ℝ × ℝ => |x.2 - α x.1|) ⁻¹' Set.Ici ζ) :=
    hR.of_isClosed_subset (hdc.preimage_isClosed_of_isClosed hR.isClosed isClosed_Ici) Set.inter_subset_left
  have hg : ContinuousOn (fun x : ℝ × ℝ => F 5 x.1 (α x.1) - F 5 x.1 x.2) (Set.Icc 1 P ×ˢ Set.Icc 0 1) :=
    ((F_joint P).comp (continuousOn_fst.prodMk hα2) fun x hx => ⟨hx.1, (hα x.1 hx.1.1).1⟩).sub (F_joint P)
  rcases Set.eq_empty_or_nonempty ((Set.Icc (1 : ℝ) P ×ˢ Set.Icc (0 : ℝ) 1) ∩ (fun x : ℝ × ℝ => |x.2 - α x.1|) ⁻¹' Set.Ici ζ) with h0 | hne
  · refine ⟨1, one_pos, fun p hp hpP a ha _ => ?_⟩
    by_contra hc
    push Not at hc
    exact Set.notMem_empty (p, a) (h0 ▸ ⟨⟨⟨hp, hpP⟩, ha⟩, hc.le⟩)
  · obtain ⟨x, hx, hmin⟩ := hKc.exists_isMinOn hne (hg.mono Set.inter_subset_left)
    obtain ⟨⟨hx1, hx2⟩, hx3⟩ := hx
    have hpos : 0 < F 5 x.1 (α x.1) - F 5 x.1 x.2 := by
      rw [sub_pos, split_eq_lam hα hx1.1]
      refine lt_of_le_of_ne (F_le_lam (by linarith [hx1.1]) hx2) fun he => ?_
      have h1 := split_unique hS hα hx1.1 hx2 he
      have h2 : ζ ≤ |x.2 - α x.1| := hx3
      rw [h1, sub_self, abs_zero] at h2
      linarith
    refine ⟨F 5 x.1 (α x.1) - F 5 x.1 x.2, hpos, fun p hp hpP a ha h => ?_⟩
    by_contra hc
    push Not at hc
    have h1 := hmin (show (p, a) ∈ _ from ⟨⟨⟨hp, hpP⟩, ha⟩, hc.le⟩)
    simp only at h1
    have h2 : F 5 x.1 (α x.1) - F 5 x.1 x.2 ≤ F 5 p (α p) - F 5 p a := h1
    rw [split_eq_lam hα hp] at h2
    linarith

theorem stableOf_of (hS : SplitFive) : StableOf := by
  intro P₀ P Q hP₀ hR hQ ε hε
  rcases le_or_gt P₀ P with hP | hP
  swap
  · exact ⟨1, 0, one_pos, fun p hp => absurd (hp.1.trans hp.2) (not_le.2 hP)⟩
  obtain ⟨α, hα⟩ := exists_isSplit hS
  obtain ⟨η₀, C, hη₀, hC, hcore⟩ := stab_core hP₀ hP hR hQ
  obtain ⟨η₁, hη₁, hnear⟩ := near_max hS hα P hε
  have hl := ell_pos P
  obtain ⟨η, hη⟩ : ∃ η, η = min η₀ (min η₁ ε / C) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / η)
  refine ⟨min ((η / 2) ^ 2) (ell P / 2), m, by positivity, fun p hpI n hn G hG hS6 => ?_⟩
  have hp : 1 ≤ p := hP₀.trans hpI.1
  have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hnm : (m : ℝ) ≤ n := by exact_mod_cast hn
  have hnR : (0 : ℝ) < n := hm0.trans_le hnm
  have hn1 : 1 ≤ n := by exact_mod_cast hnR
  have hP0 : (0 : ℝ) < (n : ℝ) ^ (4 + p) := by positivity
  have hne : G.edges.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h0
    rw [S_empty h0 hp, mul_zero] at hS6
    have h1 := half_le_lam hp
    have h3 : ell P ≤ (1 / 2 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hpI.2
    have h2 : 0 < 24 * lam 5 p - min ((η / 2) ^ 2) (ell P / 2) := by linarith [min_le_right ((η / 2) ^ 2) (ell P / 2)]
    exact absurd hS6 (not_le.2 (mul_pos h2 hP0))
  obtain ⟨A, hA⟩ := exists_setup_four (by norm_num) G hG hne
  have heps : epsn G p ≤ η := by
    have h1 : 24 * lam 5 p - 24 * G.S p / (n : ℝ) ^ (4 + p) ≤ (η / 2) ^ 2 := by
      have h2 : 24 * lam 5 p - min ((η / 2) ^ 2) (ell P / 2) ≤ 24 * G.S p / (n : ℝ) ^ (4 + p) := by rwa [le_div_iff₀ hP0]
      linarith [min_le_left ((η / 2) ^ 2) (ell P / 2)]
    have h3 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by positivity)] at h3
    have h4 : 1 / (n : ℝ) ≤ η / 2 := by
      rw [div_lt_iff₀ hη0] at hm
      rw [div_le_iff₀ hnR]
      nlinarith
    unfold epsn
    linarith
  have h3 : C * epsn G p ≤ min η₁ ε := by
    have : epsn G p ≤ min η₁ ε / C := heps.trans (by rw [hη]; exact min_le_right _ _)
    rw [le_div_iff₀ hC] at this
    linarith
  obtain ⟨h1, h2⟩ := hcore n G A hA p hpI (heps.trans (by rw [hη]; exact min_le_left _ _))
  refine ⟨A, h1.trans (mul_le_mul_of_nonneg_right (h3.trans (min_le_right _ _)) (by positivity)), fun α' hα' he => ?_⟩
  rw [split_unique hS hα hp hα' he]
  exact hnear p hp hpI.2 _ (ratio_mem_unit hn1 A) (h2.trans (h3.trans (min_le_left _ _)))

theorem stableOf : StableOf := stableOf_of splitFive

end PowersFive
