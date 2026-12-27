import Powers.Stable.Core

/-!
# Points where `F_p` is close to its maximum are close to the maximiser, uniformly in `p`
-/

namespace Powers

open Finset

theorem F_joint (P : ℝ) : ContinuousOn (fun x : ℝ × ℝ => F 4 x.1 x.2) (Set.Icc 1 P ×ˢ Set.Icc (1 / 2) 1) := by
  have h1 : ContinuousOn (fun x : ℝ × ℝ => x.2 ^ x.1) (Set.Icc 1 P ×ˢ Set.Icc (1 / 2) 1) :=
    ContinuousOn.rpow continuousOn_snd continuousOn_fst fun x hx => Or.inr (by linarith [hx.1.1])
  have h2 : ContinuousOn (fun x : ℝ × ℝ => (1 - x.2) ^ x.1) (Set.Icc 1 P ×ˢ Set.Icc (1 / 2) 1) :=
    ContinuousOn.rpow (continuousOn_const.sub continuousOn_snd) continuousOn_fst fun x hx => Or.inr (by linarith [hx.1.1])
  have h3 : Continuous fun x : ℝ × ℝ => 3 * x.2 ^ 2 * (1 - x.2) + (1 - x.2) ^ 3 := by fun_prop
  have h4 : Continuous fun x : ℝ × ℝ => 1 - (3 * x.2 ^ 2 * (1 - x.2) + (1 - x.2) ^ 3) := continuous_const.sub h3
  have h := ((h3.continuousOn.mul h1).add (h4.continuousOn.mul h2)).div_const (6 : ℝ)
  refine h.congr fun x hx => ?_
  have := six_F hx.1.1 x.2
  simp only [Pi.add_apply, Pi.mul_apply]
  linarith

/-- The maximum of `F_p` on `[0, 1]` is attained in `[1/2, 1]`. -/
theorem split_eq_lam {α : ℝ → ℝ} (hα : IsSplit α) {p : ℝ} (hp : 1 ≤ p) : F 4 p (α p) = lam 4 p := by
  obtain ⟨h1, h2⟩ := hα p hp
  have hp0 : 0 < p := by linarith
  refine le_antisymm (F_le_lam hp0 ⟨by linarith [h1.1], h1.2⟩) ?_
  obtain ⟨a, ha, hae⟩ := exists_F_eq_lam (k := 4) hp0
  rw [← hae]
  rcases le_total (1 / 2) a with h | h
  · exact h2 a ⟨h, ha.2⟩
  · rw [← F_symm (k := 4) (by decide) (by norm_num) hp0 a]
    exact h2 _ ⟨by linarith, by linarith [ha.1]⟩

theorem exists_isSplit (hS : SplitFour) : ∃ α : ℝ → ℝ, IsSplit α := by
  choose f hf using fun (p : ℝ) (hp : 1 ≤ p) => (hS.1 p hp).exists
  refine ⟨fun p => if h : 1 ≤ p then f p h else 0, fun p hp => ?_⟩
  simp only [hp, dite_true]
  exact hf p hp

theorem split_unique (hS : SplitFour) {α : ℝ → ℝ} (hα : IsSplit α) {p : ℝ} (hp : 1 ≤ p) {a : ℝ} (ha : a ∈ Set.Icc (1 / 2 : ℝ) 1) (h : F 4 p a = lam 4 p) :
    a = α p := by
  refine (hS.1 p hp).unique ⟨ha, fun a' ha' => ?_⟩ (hα p hp)
  rw [h]
  exact F_le_lam (by linarith) ⟨by linarith [ha'.1], ha'.2⟩

theorem near_max (hS : SplitFour) {α : ℝ → ℝ} (hα : IsSplit α) (P : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : ℝ, 1 ≤ p → p ≤ P → ∀ a ∈ Set.Icc (1 / 2 : ℝ) 1, 6 * lam 4 p - 6 * F 4 p a ≤ η → |a - α p| ≤ ζ := by
  have hαc : ContinuousOn α (Set.Icc 1 P) := (hS.2 α hα).2.1.mono fun x hx => hx.1
  have hR : IsCompact (Set.Icc (1 : ℝ) P ×ˢ Set.Icc (1 / 2 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hα2 : ContinuousOn (fun x : ℝ × ℝ => α x.1) (Set.Icc 1 P ×ˢ Set.Icc (1 / 2) 1) := hαc.comp continuousOn_fst fun x hx => hx.1
  have hdc : ContinuousOn (fun x : ℝ × ℝ => |x.2 - α x.1|) (Set.Icc 1 P ×ˢ Set.Icc (1 / 2) 1) := (continuousOn_snd.sub hα2).abs
  have hKc : IsCompact ((Set.Icc (1 : ℝ) P ×ˢ Set.Icc (1 / 2 : ℝ) 1) ∩ (fun x : ℝ × ℝ => |x.2 - α x.1|) ⁻¹' Set.Ici ζ) :=
    hR.of_isClosed_subset (hdc.preimage_isClosed_of_isClosed hR.isClosed isClosed_Ici) Set.inter_subset_left
  have hg : ContinuousOn (fun x : ℝ × ℝ => F 4 x.1 (α x.1) - F 4 x.1 x.2) (Set.Icc 1 P ×ˢ Set.Icc (1 / 2) 1) :=
    ((F_joint P).comp (continuousOn_fst.prodMk hα2) fun x hx => ⟨hx.1, (hα x.1 hx.1.1).1⟩).sub (F_joint P)
  rcases Set.eq_empty_or_nonempty ((Set.Icc (1 : ℝ) P ×ˢ Set.Icc (1 / 2 : ℝ) 1) ∩ (fun x : ℝ × ℝ => |x.2 - α x.1|) ⁻¹' Set.Ici ζ) with h0 | hne
  · refine ⟨1, one_pos, fun p hp hpP a ha _ => ?_⟩
    by_contra hc
    push Not at hc
    exact Set.notMem_empty (p, a) (h0 ▸ ⟨⟨⟨hp, hpP⟩, ha⟩, hc.le⟩)
  · obtain ⟨x, hx, hmin⟩ := hKc.exists_isMinOn hne (hg.mono Set.inter_subset_left)
    obtain ⟨⟨hx1, hx2⟩, hx3⟩ := hx
    have hpos : 0 < F 4 x.1 (α x.1) - F 4 x.1 x.2 := by
      rw [sub_pos, split_eq_lam hα hx1.1]
      refine lt_of_le_of_ne (F_le_lam (by linarith [hx1.1]) ⟨by linarith [hx2.1], hx2.2⟩) fun he => ?_
      have h1 := split_unique hS hα hx1.1 hx2 he
      have h2 : ζ ≤ |x.2 - α x.1| := hx3
      rw [h1, sub_self, abs_zero] at h2
      linarith
    refine ⟨F 4 x.1 (α x.1) - F 4 x.1 x.2, hpos, fun p hp hpP a ha h => ?_⟩
    by_contra hc
    push Not at hc
    have h1 := hmin (show (p, a) ∈ _ from ⟨⟨⟨hp, hpP⟩, ha⟩, hc.le⟩)
    simp only at h1
    have h2 : F 4 x.1 (α x.1) - F 4 x.1 x.2 ≤ F 4 p (α p) - F 4 p a := h1
    rw [split_eq_lam hα hp] at h2
    linarith

/-- The last statement of Theorem thm:stable4. -/
theorem near_ratio (hS : SplitFour) {α : ℝ → ℝ} (hα : IsSplit α) {P : ℝ} (hP : 1 ≤ P) (hR : RangeBound (Set.Icc 1 P) Set.univ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (n : ℕ) (G : KGraph 4 (Fin n)) (p : ℝ) (A : Finset (Fin n)), 1 ≤ p → p ≤ P → Setup G A → epsn G p ≤ η → |ratio A - α p| ≤ ζ := by
  obtain ⟨η₀, C, hη₀, hC, hcore⟩ := stab_core hP hR
  obtain ⟨η₁, hη₁, hnear⟩ := near_max hS hα P (half_pos hζ)
  have hl := ell_pos P
  refine ⟨min (min η₀ (η₁ / C)) (min (min η₁ 1) (ell P * ζ / 2)), by positivity, fun n G p A hp hpP h hε => ?_⟩
  have h1 := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 := hε.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have h4 := hε.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have h5 := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hn := h.one_le
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  have ha := ratio_mem_unit hn A
  rcases le_or_gt (1 / 2) (ratio A) with ha2 | ha2
  · have h6 := (hcore n G p A hp hpP h h1).2
    rw [le_div_iff₀ hC] at h2
    exact (hnear p hp hpP _ ⟨ha2, ha.2⟩ (h6.trans (by linarith))).trans (by linarith)
  · -- `a < 1/2`: then `a` is close to `1/2`, and `1/2` is nearly optimal
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = 6 * lam 4 p - 6 * Sn G p / (n : ℝ) ^ 3 := ⟨_, rfl⟩
    have hδε : δ ≤ epsn G p := by
      rw [epsn_eq hn, ← hδ]
      rw [epsn_eq hn, ← hδ] at h4
      have h7 : 0 < 1 / (n : ℝ) := by positivity
      have h8 := Real.sqrt_nonneg δ
      rcases le_or_gt δ 0 with h9 | h9
      · linarith
      · have := Real.mul_self_sqrt h9.le
        nlinarith
    have hsum : 6 * Sn G p ≤ ratio A ^ p * (n : ℝ) ^ 3 := by
      have : Sn G p ≤ (((univ : Finset (Fin n)).powersetCard 3).card : ℝ) * ratio A ^ p := by
        rw [← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun T hT =>
          Real.rpow_le_rpow (codeg_div_mem hn _).1 (codeg_le_a h (mem_powersetCard.1 hT).2) (by linarith)
      have h7 := mul_le_mul_of_nonneg_right (card_triples n) (show 0 ≤ ratio A ^ p from Real.rpow_nonneg ha.1 _)
      linarith
    have hsum' : 6 * Sn G p / (n : ℝ) ^ 3 ≤ ratio A ^ p := by rwa [div_le_iff₀ hn3]
    have hhalf := half_le_lam hp
    have hmono := rpow_sub_ge ha.1 ha2.le hp
    have hpow : ell P ≤ (1 / 2 : ℝ) ^ (p - 1) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have h8 : ell P * (1 / 2 - ratio A) ≤ ell P * (ζ / 2) := by
      have := mul_le_mul_of_nonneg_right hpow (show 0 ≤ 1 / 2 - ratio A by linarith)
      linarith
    have h9 := le_of_mul_le_mul_left h8 hl
    have h10 : ratio A ^ p ≤ (1 / 2 : ℝ) ^ p := Real.rpow_le_rpow ha.1 ha2.le (by linarith)
    have h11 := hnear p hp hpP (1 / 2) ⟨le_rfl, by norm_num⟩ (by rw [six_F_half hp]; linarith)
    rw [abs_le] at h11 ⊢
    constructor <;> linarith [h11.1, h11.2]

/-! ## The stability theorems -/

theorem setup_of_triple {n : ℕ} {G : KGraph 4 (Fin n)} (hG : G.IndepNbhds) {T : Finset (Fin n)} (hT : T.card = 3) (h0 : 0 < (G.nbhd T).card)
    (hmax : ∀ T' : Finset (Fin n), T'.card = 3 → (G.nbhd T').card ≤ (G.nbhd T).card) : Setup G (G.nbhd T) :=
  ⟨hG, ⟨T, by rw [hT], rfl⟩, fun T' hT' => hmax T' (by omega), card_pos.1 h0⟩

theorem stableLinear_of_range (hS : SplitFour) (hR : ∀ P : ℝ, RangeBound (Set.Icc 1 P) Set.univ) : StableLinear := by
  intro P hP
  constructor
  · obtain ⟨η₀, C, hη₀, -, h⟩ := stab_core hP (hR P)
    refine ⟨η₀, C, hη₀, fun n G p T hp hpP hG hT h0 hmax hε => ?_⟩
    have := h n G p _ hp hpP (setup_of_triple hG hT h0 hmax) hε
    rwa [ratio_eq] at this
  · intro α hα ζ hζ
    obtain ⟨η, hη, h⟩ := near_ratio hS hα hP (hR P) hζ
    refine ⟨η, hη, fun n G p T hp hpP hG hT h0 hmax hε => ?_⟩
    have := h n G p _ hp hpP (setup_of_triple hG hT h0 hmax) hε
    rwa [ratio_eq] at this

theorem stableFour_of_range (hS : SplitFour) (hR : ∀ P : ℝ, RangeBound (Set.Icc 1 P) Set.univ) : StableFour := by
  intro P hP ε hε
  obtain ⟨α, hα⟩ := exists_isSplit hS
  obtain ⟨η₀, C, hη₀, hC, hcore⟩ := stab_core hP (hR P)
  obtain ⟨η₁, hη₁, hrat⟩ := near_ratio hS hα hP (hR P) hε
  have hl := ell_pos P
  obtain ⟨η, hη⟩ : ∃ η, η = min (min η₀ η₁) (ε / C) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / η)
  refine ⟨min ((η / 2) ^ 2) (ell P / 2), m, by positivity, fun p hp hpP n hn G hG hS6 => ?_⟩
  have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hnm : (m : ℝ) ≤ n := by exact_mod_cast hn
  have hnR : (0 : ℝ) < n := hm0.trans_le hnm
  have hn1 : 1 ≤ n := by exact_mod_cast hnR
  have hP0 : (0 : ℝ) < (n : ℝ) ^ (3 + p) := by positivity
  have hne : G.edges.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h0
    have hS0 : G.S p = 0 := by
      refine sum_eq_zero fun T _ => ?_
      have : G.nbhd T = ∅ := by simp [KGraph.nbhd, h0]
      rw [this]; simp [Real.zero_rpow (show p ≠ 0 by linarith)]
    rw [hS0, mul_zero] at hS6
    have h1 := ell_le hp hpP
    have h2 : 0 < 6 * lam 4 p - min ((η / 2) ^ 2) (ell P / 2) := by linarith [min_le_right ((η / 2) ^ 2) (ell P / 2)]
    exact absurd hS6 (not_le.2 (mul_pos h2 hP0))
  obtain ⟨A, hA⟩ := exists_setup_four (by norm_num) G hG hne
  have heps : epsn G p ≤ η := by
    have h1 : 6 * lam 4 p - 6 * G.S p / (n : ℝ) ^ (3 + p) ≤ (η / 2) ^ 2 := by
      have h2 : 6 * lam 4 p - min ((η / 2) ^ 2) (ell P / 2) ≤ 6 * G.S p / (n : ℝ) ^ (3 + p) := by rwa [le_div_iff₀ hP0]
      linarith [min_le_left ((η / 2) ^ 2) (ell P / 2)]
    have h3 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by positivity)] at h3
    have h4 : 1 / (n : ℝ) ≤ η / 2 := by
      rw [div_lt_iff₀ hη0] at hm
      rw [div_le_iff₀ hnR]
      nlinarith
    unfold epsn
    linarith
  have h1 : epsn G p ≤ η₀ := heps.trans (by rw [hη]; exact (min_le_left _ _).trans (min_le_left _ _))
  have h2 : epsn G p ≤ η₁ := heps.trans (by rw [hη]; exact (min_le_left _ _).trans (min_le_right _ _))
  have h3 : C * epsn G p ≤ ε := by
    have : epsn G p ≤ ε / C := heps.trans (by rw [hη]; exact min_le_right _ _)
    rw [le_div_iff₀ hC] at this
    linarith
  refine ⟨A, hA, (hcore n G p A hp hpP hA h1).1.trans (mul_le_mul_of_nonneg_right h3 (by positivity)), fun α' hα' he => ?_⟩
  rw [split_unique hS hα hp hα' he]
  exact hrat n G p A hp hpP hA h2

end Powers
