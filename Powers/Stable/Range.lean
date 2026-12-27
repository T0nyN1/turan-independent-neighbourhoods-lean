import Powers.Stable.Edge
import Powers.Stable.Glue

/-!
# The bound with a gain for all positions of `a`

`RangeFour` is extended from `1/2 ≤ a ≤ 0.722`, `p ≤ 3.89` to all `a` and all `p` in `[1, P]`.
-/

namespace Powers

open Finset

/-! ## Normalised quantities -/

/-- `∑ (b - s(T))` over the triples in `A`; this is `missing / n`. -/
noncomputable def gap {n : ℕ} (G : KGraph 4 (Fin n)) (A : Finset (Fin n)) : ℝ :=
  ∑ T ∈ A.powersetCard 3, (((univ \ A).card : ℝ) / n - ((G.nbhd T).card : ℝ) / n)

theorem missing_div {n : ℕ} (hn : 1 ≤ n) (G : KGraph 4 (Fin n)) (A : Finset (Fin n)) : missing G A / (n : ℝ) ^ 4 = gap G A / (n : ℝ) ^ 3 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have : missing G A = gap G A * n := by
    unfold missing gap
    rw [sum_mul]
    refine sum_congr rfl fun T _ => ?_
    field_simp
  rw [this]
  field_simp

theorem Setup.one_le {k n : ℕ} {G : KGraph k (Fin n)} {A : Finset (Fin n)} (h : Setup G A) : 1 ≤ n := by
  obtain ⟨v, -⟩ := h.pos
  exact Nat.succ_le_of_lt v.pos

theorem ratio_eq {n : ℕ} (A : Finset (Fin n)) : ratio A = (A.card : ℝ) / n := by rw [ratio, Fintype.card_fin]

theorem ratio_mem_unit {n : ℕ} (hn : 1 ≤ n) (A : Finset (Fin n)) : ratio A ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ratio_eq]; exact codeg_div_mem hn A

theorem compl_div {n : ℕ} (hn : 1 ≤ n) (A : Finset (Fin n)) : ((univ \ A).card : ℝ) / n = 1 - ratio A := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, Nat.cast_sub ((card_le_univ A).trans (Fintype.card_fin n).le), ratio_eq]
  field_simp

theorem ratio_pos {k n : ℕ} {G : KGraph k (Fin n)} {A : Finset (Fin n)} (h : Setup G A) : 0 < ratio A := by
  have h1 : (0 : ℝ) < n := by exact_mod_cast h.one_le
  have h2 : (0 : ℝ) < A.card := by exact_mod_cast card_pos.2 h.pos
  rw [ratio_eq]; positivity

theorem nbhd_subset_compl {n : ℕ} {G : KGraph 4 (Fin n)} {A : Finset (Fin n)} (h : Setup G A) {T : Finset (Fin n)} (hT : T ⊆ A) (hc : T.card = 3) :
    G.nbhd T ⊆ univ \ A := by
  obtain ⟨T₀, hT₀, rfl⟩ := h.nbhd
  have := nbhd_disjoint h.indep hT₀ (by rw [hc]) hT
  intro v hv
  exact mem_sdiff.2 ⟨mem_univ _, disjoint_left.1 this hv⟩

/-- `s(T) ≤ b` for triples in `A`. -/
theorem codeg_le_b {n : ℕ} {G : KGraph 4 (Fin n)} {A : Finset (Fin n)} (h : Setup G A) {T : Finset (Fin n)} (hT : T ∈ A.powersetCard 3) :
    ((G.nbhd T).card : ℝ) / n ≤ ((univ \ A).card : ℝ) / n := by
  obtain ⟨h1, h2⟩ := mem_powersetCard.1 hT
  gcongr
  exact nbhd_subset_compl h h1 h2

/-- `s(T) ≤ a` for all triples. -/
theorem codeg_le_a {n : ℕ} {G : KGraph 4 (Fin n)} {A : Finset (Fin n)} (h : Setup G A) {T : Finset (Fin n)} (hT : T.card = 3) :
    ((G.nbhd T).card : ℝ) / n ≤ ratio A := by
  rw [ratio_eq]
  have := h.max T (by rw [hT])
  gcongr

theorem gap_nonneg {n : ℕ} {G : KGraph 4 (Fin n)} {A : Finset (Fin n)} (h : Setup G A) : 0 ≤ gap G A :=
  sum_nonneg fun _ hT => sub_nonneg.2 (codeg_le_b h hT)

theorem gap_le {n : ℕ} (hn : 1 ≤ n) (G : KGraph 4 (Fin n)) (A : Finset (Fin n)) : gap G A ≤ (n : ℝ) ^ 3 / 6 := by
  have h1 : gap G A ≤ (A.powersetCard 3).card := by
    refine (sum_le_card_nsmul _ _ 1 fun T _ => ?_).trans (by simp)
    have := (codeg_div_mem hn (univ \ A)).2
    have := (codeg_div_mem hn (G.nbhd T)).1
    linarith
  refine h1.trans (le_trans ?_ (card_triples n))
  exact_mod_cast card_le_card (powersetCard_mono (subset_univ _))

theorem subset_triples {n : ℕ} (A : Finset (Fin n)) : A.powersetCard 3 ⊆ (univ : Finset (Fin n)).powersetCard 3 := powersetCard_mono (subset_univ _)

/-! ## The function `F` for `k = 4` -/

theorem six_F {p : ℝ} (hp : 1 ≤ p) (a : ℝ) :
    6 * F 4 p a = (3 * a ^ 2 * (1 - a) + (1 - a) ^ 3) * a ^ p + (1 - (3 * a ^ 2 * (1 - a) + (1 - a) ^ 3)) * (1 - a) ^ p := by
  have h := F_eq (k := 4) (by norm_num) (show 0 < p by linarith) a
  have h4 : ¬ Odd 4 := by decide
  simp only [Po, Pe, h4, ite_false] at h
  norm_num [Nat.factorial] at h
  rw [h]
  ring

theorem six_F_half {p : ℝ} (hp : 1 ≤ p) : 6 * F 4 p (1 / 2) = (1 / 2 : ℝ) ^ p := by
  rw [six_F hp]
  norm_num
  ring

theorem half_le_lam {p : ℝ} (hp : 1 ≤ p) : (1 / 2 : ℝ) ^ p ≤ 6 * lam 4 p := by
  rw [← six_F_half hp]
  have := F_le_lam (k := 4) (show 0 < p by linarith) (show (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num)
  linarith

/-- The lower bound for `6 λ` on `[1, P]`. -/
noncomputable def ell (P : ℝ) : ℝ := (1 / 2 : ℝ) ^ P

theorem ell_pos (P : ℝ) : 0 < ell P := by unfold ell; positivity

theorem ell_le {p P : ℝ} (hp : 1 ≤ p) (hpP : p ≤ P) : ell P ≤ 6 * lam 4 p :=
  (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hpP).trans (half_le_lam hp)

/-- `b` is bounded below if `F_p(a)` is at least half of the maximum. -/
theorem b_ge_ell {p P a : ℝ} (hp : 1 ≤ p) (hpP : p ≤ P) (ha : a ∈ Set.Icc (0 : ℝ) 1) (h : lam 4 p / 2 ≤ F 4 p a) : ell P / 8 ≤ 1 - a := by
  have h1 := b_ge (k := 4) (by norm_num) hp ha h
  norm_num [Nat.factorial] at h1
  have := ell_le hp hpP
  linarith

theorem rpow_b_ge {p P a : ℝ} (hp : 1 ≤ p) (hpP : p ≤ P) (ha : a ∈ Set.Icc (0 : ℝ) 1) (h : lam 4 p / 2 ≤ F 4 p a) :
    (ell P / 8) ^ (P - 1) ≤ (1 - a) ^ (p - 1) := by
  have h1 := b_ge_ell hp hpP ha h
  have h0 := ell_pos P
  exact (Real.rpow_le_rpow (by positivity) h1 (by linarith)).trans
    (Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith [ha.1]) (by linarith))

/-! ## The case `a < 1/2` -/

theorem case_small {n : ℕ} {G : KGraph 4 (Fin n)} {A : Finset (Fin n)} (h : Setup G A) {p : ℝ} (hp : 1 ≤ p) (ha : ratio A ≤ 1 / 2) :
    6 * Sn G p + 6 * (1 / 2 : ℝ) ^ p * gap G A ≤ (1 / 2 : ℝ) ^ p * (n : ℝ) ^ 3 := by
  have hn := h.one_le
  have hb := compl_div hn A
  have h1 : (1 / 2 : ℝ) ^ p * gap G A ≤ ∑ T ∈ (univ : Finset (Fin n)).powersetCard 3, ((1 / 2 : ℝ) ^ p - (((G.nbhd T).card : ℝ) / n) ^ p) := by
    unfold gap
    rw [mul_sum]
    refine (sum_le_sum fun T hT => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_triples A) fun T hT _ => ?_)
    · have h0 := (codeg_div_mem hn (G.nbhd T)).1
      have hs := codeg_le_a h (mem_powersetCard.1 hT).2
      refine le_trans ?_ (rpow_sub_ge h0 (hs.trans ha) hp)
      have e : (1 / 2 : ℝ) ^ p = (1 / 2 : ℝ) ^ (p - 1) * (1 / 2) := by
        rw [← Real.rpow_add_one (by norm_num)]; congr 1; ring
      rw [e, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [hb]; linarith
    · have h0 := (codeg_div_mem hn (G.nbhd T)).1
      have hs := codeg_le_a h (mem_powersetCard.1 hT).2
      exact sub_nonneg.2 (Real.rpow_le_rpow h0 (hs.trans ha) (by linarith))
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h1
  change _ ≤ _ - Sn G p at h1
  have h2 := mul_le_mul_of_nonneg_right (card_triples n) (show 0 ≤ (1 / 2 : ℝ) ^ p by positivity)
  linarith

/-! ## The case `a ≥ 0.722` -/

theorem chord {p a b s : ℝ} (hp : 1 ≤ p) (hb : 0 ≤ b) (hbs : b ≤ s) (hsa : s ≤ a) (hab : b < a) :
    s ^ p ≤ b ^ p + (a ^ p - b ^ p) / (a - b) * (s - b) := by
  have hd : 0 < a - b := sub_pos.2 hab
  have h := (convexOn_rpow hp).2 (show b ∈ Set.Ici (0 : ℝ) from hb) (show a ∈ Set.Ici (0 : ℝ) from hb.trans hab.le)
    (div_nonneg (sub_nonneg.2 hsa) hd.le) (div_nonneg (sub_nonneg.2 hbs) hd.le) (by field_simp; ring)
  simp only [smul_eq_mul] at h
  have e : (a - s) / (a - b) * b + (s - b) / (a - b) * a = s := by field_simp; ring
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  field_simp
  ring

theorem case_large (hH : Hinge) {n : ℕ} {G : KGraph 4 (Fin n)} {A : Finset (Fin n)} (h : Setup G A) {p : ℝ} (hp : 1 ≤ p) (ha : 722 / 1000 ≤ ratio A) :
    6 * Sn G p + 6 * (1 - ratio A) ^ (p - 1) * gap G A ≤ (6 * F 4 p (ratio A) + 6 * p / n) * (n : ℝ) ^ 3 := by
  have hn := h.one_le
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hbe := compl_div hn A
  obtain ⟨ha0, ha1⟩ := ratio_mem_unit hn A
  have hhin := hH n G A h (by rw [ratio_eq, le_div_iff₀ hnR] at ha; exact ha)
  obtain ⟨a, hae⟩ : ∃ a, a = ratio A := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 1 - a := ⟨_, rfl⟩
  rw [← hae] at ha ha0 ha1 hbe ⊢
  rw [← hb] at hbe ⊢
  have hb0 : 0 ≤ b := by linarith
  have hab : b < a := by linarith
  have hAc : (A.card : ℝ) = a * n := by rw [hae, ratio_eq]; field_simp
  have hBc : ((univ \ A).card : ℝ) = b * n := by rw [← hbe]; field_simp
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (a ^ p - b ^ p) / (a - b) := ⟨_, rfl⟩
  have hd : 0 < a - b := sub_pos.2 hab
  have hμ0 : 0 ≤ μ := by
    rw [hμ]; exact div_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hb0 hab.le (by linarith))) hd.le
  have hμp : μ ≤ p := by
    rw [hμ, div_le_iff₀ hd]
    refine (rpow_sub_le hb0 hab.le hp).trans (mul_le_mul_of_nonneg_right ?_ hd.le)
    have : a ^ (p - 1) ≤ 1 := Real.rpow_le_one ha0 ha1 (by linarith)
    nlinarith
  have hμe : μ * (a - b) = a ^ p - b ^ p := by rw [hμ]; field_simp
  -- one triple
  have hterm : ∀ T ∈ (univ : Finset (Fin n)).powersetCard 3, (((G.nbhd T).card : ℝ) / n) ^ p +
      (if T ∈ A.powersetCard 3 then b ^ (p - 1) * (b - ((G.nbhd T).card : ℝ) / n) else 0) ≤
        b ^ p + μ * (max 0 (((G.nbhd T).card : ℝ) - (univ \ A).card) / n) := by
    intro T hT
    have h0 := (codeg_div_mem hn (G.nbhd T)).1
    have hs := codeg_le_a h (mem_powersetCard.1 hT).2
    rw [← hae] at hs
    have hm0 : 0 ≤ μ * (max 0 (((G.nbhd T).card : ℝ) - (univ \ A).card) / n) := mul_nonneg hμ0 (div_nonneg (le_max_left _ _) hnR.le)
    split_ifs with hTA
    · have hsb := codeg_le_b h hTA
      rw [hbe] at hsb
      have := rpow_sub_ge h0 hsb hp
      linarith
    · rw [add_zero]
      rcases le_or_gt (((G.nbhd T).card : ℝ) / n) b with h1 | h1
      · have := Real.rpow_le_rpow h0 h1 (show 0 ≤ p by linarith)
        linarith
      · refine (chord hp hb0 h1.le hs hab).trans ?_
        rw [← hμ]
        have e : ((G.nbhd T).card : ℝ) / n - b ≤ max 0 (((G.nbhd T).card : ℝ) - (univ \ A).card) / n := by
          rw [← hbe, ← sub_div]
          exact div_le_div_of_nonneg_right (le_max_right _ _) hnR.le
        have := mul_le_mul_of_nonneg_left e hμ0
        linarith
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, ← sum_filter, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum, ← sum_div] at hsum
  have hfil : ((univ : Finset (Fin n)).powersetCard 3).filter (fun T => T ∈ A.powersetCard 3) = A.powersetCard 3 := by
    rw [filter_mem_eq_inter, inter_eq_right]; exact subset_triples A
  rw [hfil] at hsum
  have hgap : ∑ T ∈ A.powersetCard 3, (b - ((G.nbhd T).card : ℝ) / n) = gap G A := by unfold gap; rw [hbe]
  rw [hgap] at hsum
  change Sn G p + _ ≤ _ at hsum
  -- the hinge sum
  have h2 := choose_le A.card 2
  have h3 := choose_le (univ \ A).card 3
  norm_num [Nat.factorial] at h2 h3
  rw [hAc] at h2 hhin
  rw [hBc] at h3 hhin
  obtain ⟨H, hHe⟩ : ∃ H, H = ∑ T ∈ (univ : Finset (Fin n)).powersetCard 3, max 0 (((G.nbhd T).card : ℝ) - b * n) := ⟨_, rfl⟩
  rw [← hHe] at hhin
  rw [hBc, ← hHe] at hsum
  have h4 : H / n ≤ (3 * a ^ 2 * b + b ^ 3) / 6 * (n : ℝ) ^ 3 * (a - b) + (n : ℝ) ^ 2 := by
    rw [div_le_iff₀ hnR]
    refine hhin.trans ?_
    have e1 : (A.card.choose 2 : ℝ) * (b * n) + ((univ \ A).card.choose 3 : ℝ) ≤ (3 * a ^ 2 * b + b ^ 3) / 6 * (n : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_right h2 (show 0 ≤ b * n by positivity)
      nlinarith
    have e2 : 0 ≤ a * n - b * n := by nlinarith
    have := mul_le_mul_of_nonneg_right e1 e2
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hμ0
  have h6 := mul_le_mul_of_nonneg_right (card_triples n) (show 0 ≤ b ^ p by positivity)
  have h7 : μ * (n : ℝ) ^ 2 ≤ p * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hμp (by positivity)
  have hF := six_F hp a
  rw [← hb] at hF
  have h8 : (6 * F 4 p a + 6 * p / n) * (n : ℝ) ^ 3 = 6 * F 4 p a * (n : ℝ) ^ 3 + 6 * p * (n : ℝ) ^ 2 := by field_simp
  rw [h8, hF]
  have h9 : μ * ((3 * a ^ 2 * b + b ^ 3) / 6 * (n : ℝ) ^ 3 * (a - b) + (n : ℝ) ^ 2) =
      (3 * a ^ 2 * b + b ^ 3) / 6 * (n : ℝ) ^ 3 * (a ^ p - b ^ p) + μ * (n : ℝ) ^ 2 := by rw [← hμe]; ring
  rw [h9] at h5
  linarith

/-! ## The case `p ≥ 3.89` -/

theorem pow_forms {n : ℕ} (hn : 1 ≤ n) (p : ℝ) : (n : ℝ) ^ (((4 : ℕ) : ℝ) - 1 + p) = (n : ℝ) ^ 3 * (n : ℝ) ^ p ∧
    (n : ℝ) ^ (((4 : ℕ) : ℝ) - 2 + p) = (n : ℝ) ^ 2 * (n : ℝ) ^ p := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · rw [show ((4 : ℕ) : ℝ) - 1 + p = 3 + p by norm_num, rpow_three_add hn]
  · rw [show ((4 : ℕ) : ℝ) - 2 + p = 2 + p by norm_num, Real.rpow_add hnR]
    norm_cast

theorem loss_ge {n : ℕ} {G : KGraph 4 (Fin n)} {A : Finset (Fin n)} (h : Setup G A) {p : ℝ} (hp : 1 ≤ p) :
    (1 - ratio A) ^ (p - 1) * gap G A * (n : ℝ) ^ p ≤ loss G A p := by
  have hn := h.one_le
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hbe := compl_div hn A
  unfold loss gap
  rw [mul_sum, sum_mul]
  have hsub : A.powersetCard 3 ⊆ ((univ : Finset (Fin n)).powersetCard (4 - 1)).filter (fun T => typ A T = 0 ∨ Odd (typ A T)) := by
    intro T hT
    refine mem_filter.2 ⟨subset_triples A hT, Or.inl ?_⟩
    rw [typ, card_eq_zero, sdiff_eq_empty_iff_subset]
    exact (mem_powersetCard.1 hT).1
  have htyp : ∀ T ∈ A.powersetCard 3, target 4 A T = (univ \ A).card := by
    intro T hT
    have : typ A T = 0 := by
      rw [typ, card_eq_zero, sdiff_eq_empty_iff_subset]
      exact (mem_powersetCard.1 hT).1
    simp [target, this]
  refine (sum_le_sum fun T hT => ?_).trans (sum_le_sum_of_subset_of_nonneg hsub fun T hT hTA => ?_)
  · rw [htyp T hT]
    have h0 := (codeg_div_mem hn (G.nbhd T)).1
    have hsb := codeg_le_b h hT
    have h1 := mul_le_mul_of_nonneg_right (rpow_sub_ge h0 hsb hp) (show 0 ≤ (n : ℝ) ^ p by positivity)
    rw [hbe] at h1 ⊢
    refine h1.trans (le_of_eq ?_)
    rw [sub_mul, ← hbe, ← Real.mul_rpow (by positivity) hnR.le, ← Real.mul_rpow (by positivity) hnR.le, div_mul_cancel₀ _ hnR.ne', div_mul_cancel₀ _ hnR.ne']
  · obtain ⟨h1, h2⟩ := mem_filter.1 hT
    have hc := (mem_powersetCard.1 h1).2
    have hodd : Odd (typ A T) := by
      rcases h2 with h2 | h2
      · refine absurd (mem_powersetCard.2 ⟨?_, hc⟩) hTA
        rwa [typ, card_eq_zero, sdiff_eq_empty_iff_subset] at h2
      · exact h2
    simp only [target, hodd, ite_true]
    have := h.max T (by rw [hc])
    exact sub_nonneg.2 (Real.rpow_le_rpow (by positivity) (by exact_mod_cast this) (by linarith))

theorem deficit_nonneg_four {n : ℕ} (G : KGraph 4 (Fin n)) (A : Finset (Fin n)) (p : ℝ) : 0 ≤ deficit G A p :=
  sum_nonneg fun _ _ => le_max_left _ _

theorem case_adm (hC : Crude) (hM : MainIneq) {p η : ℝ} (hp : 1 ≤ p) (hη : 0 ≤ η) (hA : Adm 4 p η) {n : ℕ} {G : KGraph 4 (Fin n)} {A : Finset (Fin n)} (h : Setup G A)
    (ha1 : ratio A < 1) :
    6 * Sn G p ≤ (6 * ((1 - η) * lam 4 p) + 192 / n) * (n : ℝ) ^ 3 ∨
    6 * Sn G p + 6 * η * (1 - ratio A) ^ (p - 1) * gap G A ≤ (6 * F 4 p (ratio A) + 192 / n) * (n : ℝ) ^ 3 := by
  have hn := h.one_le
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hP : (0 : ℝ) < (n : ℝ) ^ p := by positivity
  have hnn : ∀ x : ℝ, (x + 192 / n) * (n : ℝ) ^ 3 = x * (n : ℝ) ^ 3 + 192 * (n : ℝ) ^ 2 := by intro x; field_simp
  rw [hnn, hnn]
  obtain ⟨e1, e2⟩ := pow_forms hn p
  rcases hA (ratio A) (ratio_pos h) ha1 with h1 | ⟨h1, ξ, hξ1, hξ2, -, -, hθ⟩ | ⟨h1, ξ, hξ1, hξ2, hθ⟩
  · left
    have hc := hC 4 n p (by norm_num) hp G A h
    rw [e1, e2, ← Sn_mul hn] at hc
    push_cast at hc
    have hc' : Sn G p ≤ U 4 p (ratio A) * (n : ℝ) ^ 3 + 16 * (n : ℝ) ^ 2 := le_of_mul_le_mul_right (by linarith) hP
    unfold CondA at h1
    have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (n : ℝ) ^ 3 by positivity)
    have : 0 ≤ (n : ℝ) ^ 2 := by positivity
    linarith
  · right
    have hc := (hM 4 n p ξ (by norm_num) hp G A h h1 hξ1 hξ2).2 (hθ.trans (by linarith))
    rw [e1, e2, ← Sn_mul hn] at hc
    push_cast at hc
    have hl := loss_ge h hp
    have hd := deficit_nonneg_four G A p
    have hl0 : 0 ≤ (1 - ratio A) ^ (p - 1) * gap G A * (n : ℝ) ^ p :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (gap_nonneg h)) hP.le
    have h3 : η * ((1 - ratio A) ^ (p - 1) * gap G A * (n : ℝ) ^ p) ≤ (1 - θ 4 p (ratio A) ξ) * loss G A p :=
      mul_le_mul (by linarith) hl hl0 (by linarith)
    have hc' : Sn G p + η * ((1 - ratio A) ^ (p - 1) * gap G A) ≤ F 4 p (ratio A) * (n : ℝ) ^ 3 + 32 * (n : ℝ) ^ 2 :=
      le_of_mul_le_mul_right (by linarith) hP
    linarith
  · left
    have hc := (hM 4 n p ξ (by norm_num) hp G A h h1 hξ1 hξ2).1
    rw [e1, e2, ← Sn_mul hn] at hc
    push_cast at hc
    have hc' : Sn G p ≤ ((1 - κ 4 p (ratio A) ξ) * F 4 p (ratio A) + κ 4 p (ratio A) ξ * U 4 p (ratio A)) * (n : ℝ) ^ 3 + 32 * (n : ℝ) ^ 2 :=
      le_of_mul_le_mul_right (by linarith) hP
    have := mul_le_mul_of_nonneg_right hθ (show 0 ≤ (n : ℝ) ^ 3 by positivity)
    linarith

/-! ## All positions -/

/-- The gain in terms of `b ^ (p - 1)` is replaced by a constant gain. -/
theorem gain_const {n : ℕ} {G : KGraph 4 (Fin n)} {A : Finset (Fin n)} (h : Setup G A) {p P c₁ C : ℝ} (hp : 1 ≤ p) (hpP : p ≤ P) (hc₁ : 0 ≤ c₁)
    (hyp : 6 * Sn G p + c₁ * (1 - ratio A) ^ (p - 1) * gap G A ≤ (6 * F 4 p (ratio A) + C) * (n : ℝ) ^ 3) :
    6 * Sn G p + min (c₁ * (ell P / 8) ^ (P - 1)) (ell P) * gap G A ≤ (6 * lam 4 p + C) * (n : ℝ) ^ 3 := by
  have hn := h.one_le
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  have hg := gap_nonneg h
  have ha := ratio_mem_unit hn A
  rcases le_or_gt (lam 4 p / 2) (F 4 p (ratio A)) with h1 | h1
  · have h2 := rpow_b_ge hp hpP ha h1
    have h3 : min (c₁ * (ell P / 8) ^ (P - 1)) (ell P) * gap G A ≤ c₁ * (1 - ratio A) ^ (p - 1) * gap G A :=
      mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left h2 hc₁)) hg
    have h4 := mul_le_mul_of_nonneg_right (F_le_lam (k := 4) (show 0 < p by linarith) ha) hn3.le
    linarith
  · have h2 : 0 ≤ c₁ * (1 - ratio A) ^ (p - 1) * gap G A := mul_nonneg (mul_nonneg hc₁ (Real.rpow_nonneg (by linarith [ha.2]) _)) hg
    have h3 : min (c₁ * (ell P / 8) ^ (P - 1)) (ell P) * gap G A ≤ ell P * ((n : ℝ) ^ 3 / 6) :=
      mul_le_mul (min_le_right _ _) (gap_le hn G A) hg (ell_pos P).le
    have h4 := mul_le_mul_of_nonneg_right h1.le hn3.le
    have h5 := mul_le_mul_of_nonneg_right (ell_le hp hpP) hn3.le
    have h6 : 0 ≤ ell P * (n : ℝ) ^ 3 := mul_nonneg (ell_pos P).le hn3.le
    linarith

/-- The assumptions on the other parts for exponents above `3.89`. -/
structure LargeP : Prop where
  crude : Crude
  main : MainIneq
  adm : AdmSmall

/-- If the bound with a gain holds for `1/2 ≤ a ≤ 0.722`, it holds for all `a`. -/
theorem range_univ {I : Set ℝ} {P : ℝ} (hI : I ⊆ Set.Icc 1 P) (hR : RangeBound I (Set.Icc (1 / 2) (722 / 1000))) (hH : Hinge) :
    RangeBound I Set.univ := by
  obtain ⟨c, C, hc, hC, n₀, hR⟩ := hR
  have hl := ell_pos P
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = min (6 * (ell P / 8) ^ (P - 1)) (ell P) := ⟨_, rfl⟩
  have hc₂0 : 0 < c₂ := by rw [hc₂]; exact lt_min (by positivity) hl
  refine ⟨min c c₂, max C (6 * max P 1), lt_min hc hc₂0, lt_max_of_lt_left hC, n₀, fun p hpI n hn₀ G A h _ e he hX => ?_⟩
  have hn := h.one_le
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  obtain ⟨hp, hpP⟩ := hI hpI
  have hg := gap_nonneg h
  have he1 : 0 ≤ e + 1 / (n : ℝ) := by positivity
  rcases le_or_gt (ratio A) (722 / 1000) with h2 | h2
  · rcases le_or_gt (1 / 2) (ratio A) with h1 | h1
    · refine le_trans ?_ ((hR p hpI n hn₀ G A h ⟨h1, h2⟩ e he hX).trans ?_)
      · have : 0 ≤ missing G A / (n : ℝ) ^ 4 := by rw [missing_div hn]; positivity
        have := mul_le_mul_of_nonneg_right (min_le_left c c₂) this
        linarith
      · have := mul_le_mul_of_nonneg_right (le_max_left C (6 * max P 1)) he1
        linarith
    · rw [six_S_div hn, missing_div hn, ← mul_div_assoc, ← add_div, div_le_iff₀ hn3]
      have h3 := case_small h hp h1.le
      have h4 : min c c₂ * gap G A ≤ 6 * (1 / 2 : ℝ) ^ p * gap G A := by
        refine mul_le_mul_of_nonneg_right ((min_le_right _ _).trans ?_) hg
        rw [hc₂]
        refine (min_le_right _ _).trans ?_
        have : ell P ≤ (1 / 2 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hpP
        linarith
      have h5 := mul_le_mul_of_nonneg_right (half_le_lam hp) hn3.le
      have h6 : 0 ≤ max C (6 * max P 1) * (e + 1 / (n : ℝ)) * (n : ℝ) ^ 3 := by positivity
      linarith
  · rw [six_S_div hn, missing_div hn, ← mul_div_assoc, ← add_div, div_le_iff₀ hn3]
    have h3 := gain_const h hp hpP (by norm_num) (case_large hH h hp h2.le)
    rw [← hc₂] at h3
    have h4 := mul_le_mul_of_nonneg_right (min_le_right c c₂) hg
    have h5 : 6 * p / n ≤ max C (6 * max P 1) * (e + 1 / (n : ℝ)) := by
      have h6 : 6 * p / n = 6 * p * (1 / n) := by ring
      rw [h6]
      refine mul_le_mul ?_ (by linarith) (by positivity) (by positivity)
      exact le_trans (by linarith [le_max_left P 1]) (le_max_right _ _)
    have h7 := mul_le_mul_of_nonneg_right h5 hn3.le
    linarith

/-- The bound with a gain for all exponents from `3.89` to `P`. -/
theorem range_large (hL : LargeP) (P : ℝ) : RangeBound (Set.Icc (389 / 100) P) Set.univ := by
  have hl := ell_pos P
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = min (6 * (1 / 1000) * (ell P / 8) ^ (P - 1)) (ell P) := ⟨_, rfl⟩
  have hc₂0 : 0 < c₂ := by rw [hc₂]; exact lt_min (by positivity) hl
  refine ⟨min c₂ (ell P / 1000), 192, lt_min hc₂0 (by positivity), by norm_num, 1, fun p hpI n hn₀ G A h _ e he hX => ?_⟩
  have hn := h.one_le
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  obtain ⟨hp', hpP⟩ := hpI
  have hp : 1 ≤ p := by linarith
  have hg := gap_nonneg h
  have he2 : (6 * lam 4 p + 192 / n) * (n : ℝ) ^ 3 ≤ (6 * lam 4 p + 192 * (e + 1 / n)) * (n : ℝ) ^ 3 := by
    refine mul_le_mul_of_nonneg_right ?_ hn3.le
    have : (192 : ℝ) / n = 192 * (1 / n) := by ring
    linarith
  rw [six_S_div hn, missing_div hn, ← mul_div_assoc, ← add_div, div_le_iff₀ hn3]
  refine le_trans ?_ he2
  have hcase : 6 * Sn G p ≤ (6 * ((1 - 1 / 1000) * lam 4 p) + 192 / n) * (n : ℝ) ^ 3 ∨
      6 * Sn G p + 6 * (1 / 1000) * (1 - ratio A) ^ (p - 1) * gap G A ≤ (6 * F 4 p (ratio A) + 192 / n) * (n : ℝ) ^ 3 := by
    rcases (ratio_mem_unit hn A).2.eq_or_lt with ha1 | ha1
    · -- `a = 1`: all triples are in `A` and have codegree `0`
      left
      have hS : Sn G p = 0 := by
        refine sum_eq_zero fun T hT => ?_
        have hA : A = univ := by
          rw [ratio_eq, div_eq_one_iff_eq hnR.ne'] at ha1
          exact (card_eq_iff_eq_univ A).1 (by rw [Fintype.card_fin]; exact_mod_cast ha1)
        have hTA : T ∈ A.powersetCard 3 := by rw [hA]; exact hT
        have h1 := codeg_le_b h hTA
        rw [compl_div hn, ha1, sub_self] at h1
        rw [le_antisymm h1 (codeg_div_mem hn (G.nbhd T)).1, Real.zero_rpow (by linarith)]
      rw [hS, mul_zero]
      have := (ell_pos P).le.trans (ell_le hp hpP)
      have h192 : (0 : ℝ) ≤ 192 / n := by positivity
      exact mul_nonneg (by linarith) hn3.le
    · exact case_adm hL.crude hL.main hp (by norm_num) (hL.adm 4 p (Or.inl ⟨rfl, hp'⟩)) h ha1
  rcases hcase with h1 | h1
  · have h3 : min c₂ (ell P / 1000) * gap G A ≤ ell P / 1000 * ((n : ℝ) ^ 3 / 6) :=
      mul_le_mul (min_le_right _ _) (gap_le hn G A) hg (by positivity)
    have h5 := mul_le_mul_of_nonneg_right (ell_le hp hpP) hn3.le
    have h6 : 0 ≤ ell P * (n : ℝ) ^ 3 := by positivity
    linarith
  · have h3 := gain_const h hp hpP (by norm_num) h1
    rw [← hc₂] at h3
    have h4 := mul_le_mul_of_nonneg_right (min_le_left c₂ (ell P / 1000)) hg
    linarith

theorem RangeBound.union {I I' J : Set ℝ} (h : RangeBound I J) (h' : RangeBound I' J) : RangeBound (I ∪ I') J := by
  rw [rangeBound_iff] at h h' ⊢
  rw [Set.union_prod]
  exact h.union h'

theorem RangeBound.mono {I I' J J' : Set ℝ} (h : RangeBound I J) (hI : I' ⊆ I) (hJ : J' ⊆ J) : RangeBound I' J' := by
  rw [rangeBound_iff] at h ⊢
  exact h.mono (Set.prod_mono hI hJ)

/-- The bound with a gain for all `p` in `[1, P]` and all `a`. -/
theorem range_all (hR : RangeFour) (hH : Hinge) (hL : LargeP) (P : ℝ) : RangeBound (Set.Icc 1 P) Set.univ :=
  ((range_univ (Set.Subset.refl _) hR hH).union (range_large hL P)).mono
    (fun p hp => by
      rcases le_total p (389 / 100) with h | h
      · exact Or.inl ⟨hp.1, h⟩
      · exact Or.inr ⟨h, hp.2⟩) (Set.Subset.refl _)

end Powers
