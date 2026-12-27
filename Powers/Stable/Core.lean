import Powers.Stable.Bound
import Powers.Stable.Count
import Powers.More

/-!
# Linear stability for 4-graphs, without the statement on the position of `a`
-/

namespace Powers

open Finset

variable {n : ℕ} {G : KGraph 4 (Fin n)} {A : Finset (Fin n)}

/-- `∑ (b ^ p - y ^ p)` over the triples with two vertices outside `A`; `y = d_B / n`. -/
noncomputable def lossTwo (G : KGraph 4 (Fin n)) (A : Finset (Fin n)) (p : ℝ) : ℝ :=
  ∑ T ∈ trip A 2, ((1 - ratio A) ^ p - (((G.nbhd T \ A).card : ℝ) / n) ^ p)

theorem lossTwo_term (hn : 1 ≤ n) (T : Finset (Fin n)) : ((G.nbhd T \ A).card : ℝ) / n ≤ 1 - ratio A := by
  rw [← compl_div hn A]
  gcongr
  exact subset_univ _

/-- The upper bound in the proof of Lemma lem:prop4. -/
theorem prop4 (h : Setup G A) {p : ℝ} (hp : 1 ≤ p) :
    6 * Sn G p + 6 * lossTwo G A p ≤ 6 * F 4 p (ratio A) * (n : ℝ) ^ 3 + 6 * p * (n : ℝ) ^ 2 + 18 * p * gap G A := by
  have hn := h.one_le
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hbe := compl_div hn A
  obtain ⟨ha0, ha1⟩ := ratio_mem_unit hn A
  have hAc : (A.card : ℝ) = ratio A * n := by rw [ratio_eq]; field_simp
  have hBc : ((univ \ A).card : ℝ) = (1 - ratio A) * n := by rw [← hbe]; field_simp
  have hsplit : Sn G p = ∑ j ∈ range 4, ∑ T ∈ trip A j, (((G.nbhd T).card : ℝ) / n) ^ p := by
    unfold Sn trip
    refine (sum_fiberwise_of_maps_to (fun T hT => ?_) _).symm
    have := (card_le_card (sdiff_subset (s := T) (t := A))).trans (mem_powersetCard.1 hT).2.le
    exact mem_range.2 (by unfold typ; omega)
  have hc : ∀ j ≤ 3, (trip A j).card = (univ \ A).card.choose j * A.card.choose (3 - j) := fun j hj => card_typ A 3 j hj
  have hb0 : 0 ≤ 1 - ratio A := by linarith
  -- the four families
  have h0 : ∑ T ∈ trip A 0, (((G.nbhd T).card : ℝ) / n) ^ p ≤ (trip A 0).card * (1 - ratio A) ^ p := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun T hT => ?_
    rw [trip_zero] at hT
    have := codeg_le_b h hT
    rw [hbe] at this
    exact Real.rpow_le_rpow (codeg_div_mem hn _).1 this (by linarith)
  have hodd : ∀ j, ∑ T ∈ trip A j, (((G.nbhd T).card : ℝ) / n) ^ p ≤ (trip A j).card * (ratio A) ^ p := by
    intro j
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun T hT =>
      Real.rpow_le_rpow (codeg_div_mem hn _).1 (codeg_le_a h (trip_card hT)) (by linarith)
  have h2 : ∑ T ∈ trip A 2, (((G.nbhd T).card : ℝ) / n) ^ p + lossTwo G A p ≤
      (trip A 2).card * (1 - ratio A) ^ p + p * ((2 * G.ne A 2 : ℝ) / n) := by
    have hA : ∑ T ∈ trip A 2, (G.nbhd T ∩ A).card = (4 - 2) * G.ne A 2 := sum_codeg_A G (by norm_num) A 2
    have hA' : ∑ T ∈ trip A 2, ((G.nbhd T ∩ A).card : ℝ) = 2 * G.ne A 2 := by exact_mod_cast hA
    rw [lossTwo, ← sum_add_distrib, ← hA', ← nsmul_eq_mul, ← sum_const, sum_div, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun T _ => ?_
    obtain ⟨hs0, hs1⟩ := codeg_div_mem hn (G.nbhd T)
    have e : ((G.nbhd T).card : ℝ) / n = ((G.nbhd T ∩ A).card : ℝ) / n + ((G.nbhd T \ A).card : ℝ) / n := by
      rw [codeg_split (A := A) T]; push_cast; ring
    have hx0 : 0 ≤ ((G.nbhd T ∩ A).card : ℝ) / n := by positivity
    have h1 := rpow_sub_le (u := ((G.nbhd T).card : ℝ) / n) (v := ((G.nbhd T \ A).card : ℝ) / n) (by positivity) (by linarith) hp
    have h3 : (((G.nbhd T).card : ℝ) / n) ^ (p - 1) ≤ 1 := Real.rpow_le_one hs0 hs1 (by linarith)
    have h4 : p * (((G.nbhd T).card : ℝ) / n) ^ (p - 1) * (((G.nbhd T).card : ℝ) / n - ((G.nbhd T \ A).card : ℝ) / n) ≤
        p * (((G.nbhd T ∩ A).card : ℝ) / n) := by
      rw [e, add_sub_cancel_right, ← e, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      nlinarith
    linarith
  -- the numbers of triples
  have q2 := choose_le A.card 2
  have q3 := choose_le A.card 3
  have r2 := choose_le (univ \ A).card 2
  have r3 := choose_le (univ \ A).card 3
  norm_num [Nat.factorial] at q2 q3 r2 r3
  rw [hAc] at q2 q3
  rw [hBc] at r2 r3
  obtain ⟨a, hae⟩ : ∃ a, a = ratio A := ⟨_, rfl⟩
  rw [← hae] at ha0 ha1 hb0 hAc hBc q2 q3 r2 r3 h0 h2 hodd ⊢
  have hb0' : 0 ≤ (1 - a) * (n : ℝ) := by positivity
  have ha0' : 0 ≤ a * (n : ℝ) := by positivity
  have c0 : ((trip A 0).card : ℝ) ≤ a ^ 3 / 6 * (n : ℝ) ^ 3 := by
    rw [hc 0 (by norm_num)]; norm_num; linarith
  have c1 : ((trip A 1).card : ℝ) ≤ 3 * a ^ 2 * (1 - a) / 6 * (n : ℝ) ^ 3 := by
    rw [hc 1 (by norm_num)]; norm_num; rw [hBc]
    have := mul_le_mul_of_nonneg_left q2 hb0'
    linarith
  have c2 : ((trip A 2).card : ℝ) ≤ 3 * a * (1 - a) ^ 2 / 6 * (n : ℝ) ^ 3 := by
    rw [hc 2 (by norm_num)]; norm_num; rw [hAc]
    have := mul_le_mul_of_nonneg_right r2 ha0'
    linarith
  have c3 : ((trip A 3).card : ℝ) ≤ (1 - a) ^ 3 / 6 * (n : ℝ) ^ 3 := by
    rw [hc 3 (by norm_num)]; norm_num; linarith
  have hbp : 0 ≤ (1 - a) ^ p := by positivity
  have hap : 0 ≤ a ^ p := by positivity
  have d0 := mul_le_mul_of_nonneg_right c0 hbp
  have d1 := mul_le_mul_of_nonneg_right c1 hap
  have d2 := mul_le_mul_of_nonneg_right c2 hbp
  have d3 := mul_le_mul_of_nonneg_right c3 hap
  have hW : p * ((2 * G.ne A 2 : ℝ) / n) ≤ p * ((n : ℝ) ^ 2 + 3 * gap G A) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [div_le_iff₀ hnR]
    refine (two_ne_two h).trans (le_of_eq ?_)
    have : missing G A = gap G A * n := by
      have := missing_div hn G A
      field_simp at this
      linarith
    rw [this]; ring
  have o1 := hodd 1
  have o3 := hodd 3
  rw [hsplit, six_F hp]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add]
  nlinarith

/-- `epsn` in normalised form. -/
theorem epsn_eq (hn : 1 ≤ n) (G : KGraph 4 (Fin n)) (p : ℝ) : epsn G p = √(6 * lam 4 p - 6 * Sn G p / (n : ℝ) ^ 3) + 1 / n := by
  rw [epsn, six_S_div hn]

/-- Theorem thm:stable4, the two inequalities. -/
theorem stab_core {P : ℝ} (hP : 1 ≤ P) (hR : RangeBound (Set.Icc 1 P) Set.univ) :
    ∃ η₀ C : ℝ, 0 < η₀ ∧ 0 < C ∧ ∀ (n : ℕ) (G : KGraph 4 (Fin n)) (p : ℝ) (A : Finset (Fin n)), 1 ≤ p → p ≤ P → Setup G A → epsn G p ≤ η₀ →
      (dist G (odd 4 A) : ℝ) ≤ C * epsn G p * (n : ℝ) ^ 4 ∧ 6 * lam 4 p - 6 * F 4 p (ratio A) ≤ C * epsn G p := by
  have hF : ∀ p : ℝ, 1 ≤ p → p ≤ P → FourBoundAt p := fun p h1 h2 => fourBoundAt_of hR ⟨h1, h2⟩ h1
  obtain ⟨c, C₁, hc, hC₁, n₀, hR⟩ := hR
  obtain ⟨C₂, hC₂, hE⟩ := equalNear P hP
  have hl := ell_pos P
  obtain ⟨C₃, hC₃⟩ : ∃ C₃, C₃ = (1 + C₁ * C₂ + C₁) / c := ⟨_, rfl⟩
  have hC₃0 : 0 < C₃ := by rw [hC₃]; positivity
  obtain ⟨C₄, hC₄⟩ : ∃ C₄, C₄ = 1 + 6 * P + 18 * P * C₃ := ⟨_, rfl⟩
  have hC₄0 : 0 < C₄ := by rw [hC₄]; positivity
  obtain ⟨β, hβ⟩ : ∃ β, β = (ell P / 8) ^ (P - 1) := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; positivity
  obtain ⟨η₀, hη₀⟩ : ∃ η₀, η₀ = min (1 / 2) (min (1 / ((n₀ : ℝ) + 1)) (ell P / (2 * C₄))) := ⟨_, rfl⟩
  refine ⟨η₀, C₄ + (5 / 2 * C₃ + 1 / 2 + C₄ / β), by rw [hη₀]; exact lt_min (by norm_num) (lt_min (by positivity) (by positivity)), by positivity, ?_⟩
  intro n G p A hp hpP h hε
  have hn := h.one_le
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 6 * lam 4 p - 6 * G.S p / (n : ℝ) ^ (3 + p) := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by
    rw [hδ, sub_nonneg, div_le_iff₀ (by positivity)]
    have := hF p hp hpP n G h.indep
    linarith
  have hδn : 6 * Sn G p = (6 * lam 4 p - δ) * (n : ℝ) ^ 3 := by
    rw [hδ, six_S_div hn]; field_simp; ring
  obtain ⟨ε, hεd⟩ : ∃ ε, ε = epsn G p := ⟨_, rfl⟩
  have hεe : ε = √δ + 1 / n := by rw [hεd, epsn, ← hδ]
  rw [← hεd] at hε ⊢
  have hs0 := Real.sqrt_nonneg δ
  have hi0 : 0 < 1 / (n : ℝ) := by positivity
  have hε0 : 0 < ε := by rw [hεe]; positivity
  have hε1 : ε ≤ 1 / 2 := hε.trans (by rw [hη₀]; exact min_le_left _ _)
  have hε2 : ε ≤ 1 / ((n₀ : ℝ) + 1) := hε.trans (by rw [hη₀]; exact (min_le_right _ _).trans (min_le_left _ _))
  have hε3 : ε ≤ ell P / (2 * C₄) := hε.trans (by rw [hη₀]; exact (min_le_right _ _).trans (min_le_right _ _))
  have hsq : √δ * √δ = δ := Real.mul_self_sqrt hδ0
  have hδs : δ ≤ √δ := by nlinarith
  have hδ4 : δ ≤ 1 / 4 := by nlinarith
  have hn₀ : n ≥ n₀ := by
    have h1 : 1 / (n : ℝ) ≤ 1 / ((n₀ : ℝ) + 1) := by linarith
    rw [one_div_le_one_div hnR (by positivity)] at h1
    have : (n₀ : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hr := hR p ⟨hp, hpP⟩ n hn₀ G A h (Set.mem_univ _) (C₂ * √δ) (by positivity) (hE p hp hpP (hF p hp hpP) n hn G h.indep δ hδ.symm hδ4)
  obtain ⟨g, hg⟩ : ∃ g, g = gap G A / (n : ℝ) ^ 3 := ⟨_, rfl⟩
  have hgn : gap G A = g * (n : ℝ) ^ 3 := by rw [hg]; field_simp
  rw [missing_div hn, ← hg] at hr
  have hg3 : g ≤ C₃ * ε := by
    rw [hC₃, div_mul_eq_mul_div, le_div_iff₀ hc]
    have h1 : C₁ * (C₂ * √δ + 1 / n) ≤ (C₁ * C₂ + C₁) * ε := by
      rw [hεe]
      have : 0 ≤ C₁ * √δ + C₁ * C₂ * (1 / n) := by positivity
      nlinarith
    have h2 : c * g ≤ δ + C₁ * (C₂ * √δ + 1 / n) := by linarith
    have h3 : δ ≤ ε := by rw [hεe]; linarith
    linarith
  have hg0 : 0 ≤ g := by rw [hg]; exact div_nonneg (gap_nonneg h) hn3.le
  have h4 := prop4 h hp
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = lossTwo G A p := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by
    rw [hΛ]
    exact sum_nonneg fun T _ => sub_nonneg.2 (Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hnR.le) (lossTwo_term hn T) (by linarith))
  rw [hδn, hgn, ← hΛ] at h4
  have h5 : (6 * lam 4 p - 6 * F 4 p (ratio A)) * (n : ℝ) ^ 3 + 6 * Λ ≤ C₄ * ε * (n : ℝ) ^ 3 := by
    have e1 : δ + 6 * p * (1 / n) + 18 * p * g ≤ C₄ * ε := by
      have a1 : δ ≤ ε := by rw [hεe]; linarith
      have a2 : p * (1 / (n : ℝ)) ≤ P * ε := mul_le_mul hpP (by rw [hεe]; linarith) hi0.le (by linarith)
      have a3 : p * g ≤ P * (C₃ * ε) := mul_le_mul hpP hg3 hg0 (by linarith)
      rw [hC₄]
      linarith
    have e2 := mul_le_mul_of_nonneg_right e1 hn3.le
    have e3 : 6 * p * (1 / (n : ℝ)) * (n : ℝ) ^ 3 = 6 * p * (n : ℝ) ^ 2 := by field_simp
    linarith
  have hFle := F_le_lam (k := 4) (show 0 < p by linarith) (ratio_mem_unit hn A)
  have h6 : 6 * lam 4 p - 6 * F 4 p (ratio A) ≤ C₄ * ε := le_of_mul_le_mul_right (by linarith) hn3
  have h7 : 6 * Λ ≤ C₄ * ε * (n : ℝ) ^ 3 := by
    have := mul_nonneg (show 0 ≤ 6 * lam 4 p - 6 * F 4 p (ratio A) by linarith) hn3.le
    linarith
  have hhalf : lam 4 p / 2 ≤ F 4 p (ratio A) := by
    have h8 : C₄ * ε ≤ ell P / 2 := by
      rw [le_div_iff₀ (by positivity)] at hε3
      linarith
    have := ell_le hp hpP
    linarith
  have hb := rpow_b_ge hp hpP (ratio_mem_unit hn A) hhalf
  rw [← hβ] at hb
  -- `M₃`
  have h9 : β * (3 * Mthree G A) ≤ n * Λ := by
    refine (mul_le_mul_of_nonneg_left (three_Mthree G A) hβ0.le).trans ?_
    rw [hΛ, lossTwo, mul_sum, mul_sum]
    refine sum_le_sum fun T _ => ?_
    have hy := lossTwo_term (G := G) (A := A) hn T
    have h10 := rpow_sub_ge (show 0 ≤ ((G.nbhd T \ A).card : ℝ) / n from div_nonneg (Nat.cast_nonneg _) hnR.le) hy hp
    have h11 : β * (1 - ratio A - ((G.nbhd T \ A).card : ℝ) / n) ≤ (1 - ratio A) ^ p - (((G.nbhd T \ A).card : ℝ) / n) ^ p :=
      (mul_le_mul_of_nonneg_right hb (by linarith)).trans h10
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h11 hnR.le)
    rw [← compl_div hn A]
    field_simp
  have hεC : 0 ≤ C₄ * ε := by positivity
  refine ⟨?_, h6.trans ?_⟩
  · have d1 := dist_le_missing h
    have d2 := two_ne_two h
    have d3 := four_ne_four h
    have hm : missing G A = g * (n : ℝ) ^ 4 := by
      have := missing_div hn G A
      rw [← hg, div_eq_iff (by positivity)] at this
      exact this
    have hn4 : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
    have d4 := mul_le_mul_of_nonneg_right hg3 hn4.le
    have d5 : (n : ℝ) ^ 3 ≤ ε * (n : ℝ) ^ 4 := by
      have : 1 / (n : ℝ) ≤ ε := by rw [hεe]; linarith
      have := mul_le_mul_of_nonneg_right this hn4.le
      refine le_trans (le_of_eq ?_) this
      field_simp
    have d6 : 18 * Mthree G A ≤ C₄ / β * ε * (n : ℝ) ^ 4 := by
      have e1 : β * (18 * Mthree G A) ≤ β * (C₄ / β * ε * (n : ℝ) ^ 4) := by
        have e2 : β * (C₄ / β * ε * (n : ℝ) ^ 4) = n * (C₄ * ε * (n : ℝ) ^ 3) := by field_simp
        rw [e2]
        have := mul_le_mul_of_nonneg_left h7 hnR.le
        linarith
      exact le_of_mul_le_mul_left e1 hβ0
    rw [hm] at d1 d2
    have d7 : 0 ≤ C₄ / β * ε * (n : ℝ) ^ 4 := by positivity
    have d8 : 0 ≤ C₄ * ε * (n : ℝ) ^ 4 := by positivity
    have : (C₄ + (5 / 2 * C₃ + 1 / 2 + C₄ / β)) * ε * (n : ℝ) ^ 4 =
        C₄ * ε * (n : ℝ) ^ 4 + 5 / 2 * (C₃ * ε * (n : ℝ) ^ 4) + 1 / 2 * (ε * (n : ℝ) ^ 4) + C₄ / β * ε * (n : ℝ) ^ 4 := by ring
    rw [this]
    linarith
  · have : 0 ≤ (5 / 2 * C₃ + 1 / 2 + C₄ / β) * ε := by positivity
    linarith

end Powers
