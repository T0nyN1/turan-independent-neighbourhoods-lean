import Turan5.Large.Facts

/-!
# Section 3.12: better linear bounds for independent sets, Steps 1-5
-/

set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

namespace Turan5.Large

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : FiveGraph V} {A : Finset V} {α β : V → ℝ} {s j h : ℝ}

/-- (3.40)-(3.42) and (3.44): inequalities for the vertices of `A`. -/
theorem vert_A (c : Ctx G A α β s j h) {ε η : ℝ} (hη : ∀ I, G.Indep I → S α I + 3 / 2 * s * S β I ≤ 1 + η)
    (hε : ∀ I, G.Indep I → S α I + 1 * S β I ≤ 1 + ε) (hε0 : 0 ≤ ε) {v : V} (hv : v ∈ A) :
    213 / 1000 * (1 - L G α β β β v) ≤ η + 42 / 10000 + 37 / 1000 * ε ∧
    449 / 1000 * L G α α β β v ≤ 42 / 10000 + 1278 / 1000 * ε ∧
    1 - L G α α α β v ≤ 3 / 2 * s * L G α α β β v + 37 / 1000 * ε + 42 / 10000 ∧
    (1 - L G α α α β v) + (s ^ 2 - s ^ 3 / 4) * (1 - L G α β β β v) ≤
      3 / 2 * s * L G α α β β v + s ^ 3 / 4 * ε + 42 / 10000 := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := w_bounds (s_ge c) c.s_le
  obtain ⟨-, a2, a3, a4⟩ := adj' c hε v
  obtain ⟨-, b2, -, -⟩ := adj' c hη v
  have h := link_A c hv
  have l2 := L_nonneg (G := G) c.hα c.hα c.hβ c.hβ v
  have l3 := L_le_one (G := G) c.hα c.hβ c.hβ c.hβ v
  have h1 : s ^ 3 / 4 * L G β β β β v ≤ s ^ 3 / 4 * ((1 - L G α β β β v) + ε) :=
    mul_le_mul_of_nonneg_left (by linarith) w3
  have h2 : s ^ 3 / 4 * ε ≤ 37 / 1000 * ε := mul_le_mul_of_nonneg_right w4 hε0
  have h3 : 213 / 1000 * (1 - L G α β β β v) ≤ (s ^ 2 - s ^ 3 / 4) * (1 - L G α β β β v) :=
    mul_le_mul_of_nonneg_right w5 (by linarith)
  have h4 : (1 - L G α α α β v) + (s ^ 2 - s ^ 3 / 4) * (1 - L G α β β β v) ≤
      3 / 2 * s * L G α α β β v + s ^ 3 / 4 * ε + 42 / 10000 := by linarith
  refine ⟨by linarith, ?_, ?_, h4⟩
  · have h5 : (s ^ 2 - s ^ 3 / 4) * (L G α α β β v - ε) ≤ (s ^ 2 - s ^ 3 / 4) * (1 - L G α β β β v) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h6 : 449 / 1000 * L G α α β β v ≤ (1 + s ^ 2 - 3 / 2 * s - s ^ 3 / 4) * L G α α β β v :=
      mul_le_mul_of_nonneg_right w7 l2
    have h7 : s ^ 2 * ε ≤ 278 / 1000 * ε := mul_le_mul_of_nonneg_right w2 hε0
    linarith
  · have : 0 ≤ (s ^ 2 - s ^ 3 / 4) * (1 - L G α β β β v) := mul_nonneg (by linarith) (by linarith)
    linarith

/-- (3.43) with slightly weaker constants, because of the error `h`: an inequality for the vertices of `B`. -/
theorem vert_B (c : Ctx G A α β s j h) {ε : ℝ} (hε : ∀ I, G.Indep I → S α I + 1 * S β I ≤ 1 + ε)
    (hε0 : 0 ≤ ε) (z : V) :
    1 - L G α α α α z ≤ 2108 / 1000 *
      (5001 / 10000 * L G α α α β z + 791 / 1000 * ε + 37 / 1000 * L G β β β β z) + 1 / 5000 := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := w_bounds (s_ge c) c.s_le
  have hs := s_ge c
  have hs' := c.s_le
  obtain ⟨-, a2, a3, -⟩ := adj' c hε z
  have h := link_B c z
  have l1 := L_nonneg (G := G) c.hα c.hα c.hα c.hβ z
  have l4 := L_nonneg (G := G) c.hβ c.hβ c.hβ c.hβ z
  have h1 : s ^ 2 * L G α β β β z ≤ s ^ 2 * ((1 - L G α α β β z) + ε) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : (3 / 2 * s - s ^ 2) * (L G α α α β z - ε) ≤ (3 / 2 * s - s ^ 2) * (1 - L G α α β β z) :=
    mul_le_mul_of_nonneg_left (by linarith) (by nlinarith)
  have h3 : (1 + s ^ 2 - 3 / 2 * s) * L G α α α β z ≤ 5001 / 10000 * L G α α α β z :=
    mul_le_mul_of_nonneg_right w6 l1
  have h4 : s ^ 3 / 4 * L G β β β β z ≤ 37 / 1000 * L G β β β β z := mul_le_mul_of_nonneg_right w4 l4
  have h5 : 3 / 2 * s * ε ≤ 791 / 1000 * ε := mul_le_mul_of_nonneg_right (by linarith) hε0
  have h6 : L G α α α β z + s ^ 2 * L G α β β β z + s ^ 3 / 4 * L G β β β β z
      - 3 / 2 * s * (1 - L G α α β β z) ≤
      5001 / 10000 * L G α α α β z + 791 / 1000 * ε + 37 / 1000 * L G β β β β z := by linarith
  have h7 : 1 - L G α α α α z ≤ 4 * s * (L G α α α β z + s ^ 2 * L G α β β β z + s ^ 3 / 4 * L G β β β β z
      - 3 / 2 * s * (1 - L G α α β β z)) + 1 / 5000 := by linear_combination h
  refine h7.trans (add_le_add_left ((mul_le_mul_of_nonneg_left h6 (by linarith)).trans ?_) _)
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The maximum of `X + q Y - 1` over all independent sets exists and is nonnegative. -/
theorem exists_max (c : Ctx G A α β s j h) (q : ℝ) :
    ∃ ε, 0 ≤ ε ∧ (∀ I, G.Indep I → S α I + q * S β I ≤ 1 + ε) ∧
      ∃ I, G.Indep I ∧ S α I + q * S β I = 1 + ε := by
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image
    ((univ : Finset (Finset V)).filter fun I => G.Indep I) (fun I => S α I + q * S β I)
    ⟨A, by simpa using c.indepA⟩
  simp only [mem_filter, mem_univ, true_and] at hI hmax
  refine ⟨S α I + q * S β I - 1, ?_, fun K hK => ?_, I, hI, by ring⟩
  · have := hmax A c.indepA
    rw [S_A c, S_B c] at this
    linarith
  · linarith [hmax K hK]

/-- An independent set with `X > 0` contains a vertex of `A`. -/
theorem exists_A (c : Ctx G A α β s j h) {I : Finset V} (h : 0 < S α I) : ∃ v ∈ I, v ∈ A := by
  obtain ⟨v, hv, hp⟩ := exists_of_S_pos c.hα h
  exact ⟨v, hv, (c.suppα v).1 hp⟩

theorem exists_B (c : Ctx G A α β s j h) {I : Finset V} (h : 0 < S β I) : ∃ v ∈ I, v ∉ A := by
  obtain ⟨v, hv, hp⟩ := exists_of_S_pos c.hβ h
  exact ⟨v, hv, (c.suppβ v).1 hp⟩

/-- (3.38): `ℓ̄₃(v) ≥ X Y³` -/
theorem bar3_ge (c : Ctx G A α β s j h) {I : Finset V} (hI : G.Indep I) {v : V} (hv : v ∈ I) :
    S α I * S β I ^ 3 ≤ 1 - L G α β β β v := by
  have := one_sub_L_ge c.hα c.hβ c.hβ c.hβ hI hv
  linarith
theorem bar4_ge (c : Ctx G A α β s j h) {I : Finset V} (hI : G.Indep I) {v : V} (hv : v ∈ I) :
    S β I ^ 4 ≤ 1 - L G β β β β v := by
  have := one_sub_L_ge c.hβ c.hβ c.hβ c.hβ hI hv
  linarith
theorem bar0_ge (c : Ctx G A α β s j h) {I : Finset V} (hI : G.Indep I) {v : V} (hv : v ∈ I) :
    S α I ^ 4 ≤ 1 - L G α α α α v := by
  have := one_sub_L_ge c.hα c.hα c.hα c.hα hI hv
  linarith

/-! ### Step 1 -/

/-- The end of Step 1: `X` cannot be so large if `Y ≥ 0.8`. -/
theorem step1_num {X Y : ℝ} (hY : 8 / 10 ≤ Y) (hY1 : Y ≤ 1) (hX : 0 ≤ X)
    (h : 847 / 1000 - 643 / 1000 * Y ≤ X * (1 - 2499 / 10000 * Y ^ 3)) (h2 : X ^ 2 * Y ^ 3 ≤ 571 / 10000) : False := by
  have hY0 : 0 < Y := by linarith
  have hR : 0 < 847 / 1000 - 643 / 1000 * Y := by linarith
  have key : ∀ p q k m : ℝ, p < q → 0 < p → q ≤ 1 → p ≤ Y → Y ≤ q → 0 < k → 1 - 2499 / 10000 * p ^ 3 ≤ m →
      k ≤ p ^ 3 * (847 / 1000 - 643 / 1000 * p) ^ 2 → k ≤ q ^ 3 * (847 / 1000 - 643 / 1000 * q) ^ 2 →
      m ^ 2 * (571 / 10000) < k → False := by
    intro p q k m hpq hp hq h1 h3 hk hm h4 h5 h6
    have h7 := affine_ge (n := 5) ![0, 0, 0, 847 / 1000, 847 / 1000] ![1, 1, 1, -643 / 1000, -643 / 1000]
      (k := k) hpq h1 h3
      (by intro i; fin_cases i <;> simp <;> linarith)
      (by intro i; fin_cases i <;> simp <;> linarith) hk
      (by refine h4.trans_eq ?_; simp [Fin.prod_univ_succ]; ring)
      (by refine h5.trans_eq ?_; simp [Fin.prod_univ_succ]; ring)
    have h8 : k ≤ Y ^ 3 * (847 / 1000 - 643 / 1000 * Y) ^ 2 := by
      refine h7.trans_eq ?_; simp [Fin.prod_univ_succ]; ring
    have h9 : p ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ hp.le h1 3
    have h10 : 847 / 1000 - 643 / 1000 * Y ≤ X * m := h.trans (mul_le_mul_of_nonneg_left (by linarith) hX)
    have h11 : (847 / 1000 - 643 / 1000 * Y) ^ 2 ≤ (X * m) ^ 2 := pow_le_pow_left₀ hR.le h10 2
    have h12 : Y ^ 3 * (847 / 1000 - 643 / 1000 * Y) ^ 2 ≤ Y ^ 3 * (X * m) ^ 2 :=
      mul_le_mul_of_nonneg_left h11 (by positivity)
    have h13 : m ^ 2 * (X ^ 2 * Y ^ 3) ≤ m ^ 2 * (571 / 10000) := mul_le_mul_of_nonneg_left h2 (sq_nonneg m)
    have h14 : Y ^ 3 * (X * m) ^ 2 = m ^ 2 * (X ^ 2 * Y ^ 3) := by ring
    linarith
  rcases le_total Y (9 / 10) with h' | h'
  · exact key (8 / 10) (9 / 10) (524 / 10000) (8721 / 10000) (by norm_num) (by norm_num) (by norm_num) hY h' (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key (9 / 10) 1 (416 / 10000) (8179 / 10000) (by norm_num) (by norm_num) le_rfl h' hY1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Step 1**: `η ≤ 0.006`. -/
theorem step1 (c : Ctx G A α β s j h) : ∀ I, G.Indep I → S α I + 3 / 2 * s * S β I ≤ 1 + 6 / 1000 := by
  obtain ⟨η, hη0, hη, I, hI, hIη⟩ := exists_max c (3 / 2 * s)
  suffices h : η ≤ 6 / 1000 from fun K hK => (hη K hK).trans (by linarith)
  by_contra hlt
  push Not at hlt
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := w_bounds (s_ge c) c.s_le
  have hs := s_ge c
  have hs' := c.s_le
  have hmax := c.max I hI
  have hX := S_nonneg c.hα I
  have hY := S_nonneg c.hβ I
  have hY1 := S_le_one c.hβ I
  have hq := quint c hI
  have h1 : 22 / 1000 ≤ S β I := by nlinarith
  have h2 : 3 / 2 * s * S β I ≤ 791 / 1000 * S β I := mul_le_mul_of_nonneg_right (by linarith) hY
  rcases le_total (S β I) (8 / 10) with h3 | h3
  · exact exclude (1006 / 1000) (791 / 1000) (22 / 1000) (8 / 10) hs' (cubic c hI) (by linarith) h1 h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · have hX0 : 0 < S α I := by linarith
    obtain ⟨v, hvI, hvA⟩ := exists_A c hX0
    have h4 := link_A c hvA
    obtain ⟨-, h5, -, -⟩ := adj' c hη v
    have h6 := bar3_ge c hI hvI
    have h7 := bar4_ge c hI hvI
    have h8 : s ^ 2 * (S α I * S β I ^ 3) ≤ s ^ 2 * (1 - L G α β β β v) :=
      mul_le_mul_of_nonneg_left h6 (sq_nonneg s)
    have h9 : 1 - S β I ^ 4 ≤ 4 * (1 - S β I) := by nlinarith [sq_nonneg (S β I - 1), sq_nonneg (S β I ^ 2 - 1)]
    have h10 : s ^ 3 / 4 * L G β β β β v ≤ 37 / 1000 * (4 * (1 - S β I)) :=
      mul_le_mul w4 (by linarith) (L_nonneg c.hβ c.hβ c.hβ c.hβ v) (by norm_num)
    have h11 : 2499 / 10000 * (S α I * S β I ^ 3) ≤ s ^ 2 * (S α I * S β I ^ 3) :=
      mul_le_mul_of_nonneg_right w1 (by positivity)
    exact step1_num h3 hY1 hX (by linarith) hq

/-! ### Step 2 -/

theorem step2_num {Y ε : ℝ} (hY : 6 / 10 ≤ Y) (hY1 : Y ≤ 1) (hε : 0 < ε) :
    min (216 / 1000 * (4 / 10 + ε)) ε ≤ (1 + ε - Y) * Y ^ 3 := by
  have h := affine_ge (n := 4) ![1 + ε, 0, 0, 0] ![-1, 1, 1, 1] (p := 6 / 10) (q := 1) (y := Y)
    (k := min (216 / 1000 * (4 / 10 + ε)) ε) (by norm_num) hY hY1
    (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> simp <;> linarith) (lt_min (by linarith) hε)
    (by refine (min_le_left _ _).trans_eq ?_; simp [Fin.prod_univ_succ]; ring)
    (by refine (min_le_right _ _).trans_eq ?_; simp [Fin.prod_univ_succ])
  refine h.trans_eq ?_; simp [Fin.prod_univ_succ]; ring

/-- **Step 2**: `ε ≤ 0.063`. -/
theorem step2 (c : Ctx G A α β s j h) : ∀ I, G.Indep I → S α I + 1 * S β I ≤ 1 + 63 / 1000 := by
  obtain ⟨ε, hε0, hε, I, hI, hIε⟩ := exists_max c 1
  suffices h : ε ≤ 63 / 1000 from fun K hK => (hε K hK).trans (by linarith)
  by_contra hlt
  push Not at hlt
  have hs := s_ge c
  have hs' := c.s_le
  have hmax := c.max I hI
  have hX := S_nonneg c.hα I
  have hY := S_nonneg c.hβ I
  have hY1 := S_le_one c.hβ I
  have h1 : 1259 / 10000 ≤ S β I := by nlinarith
  rcases le_total (S β I) (6 / 10) with h3 | h3
  · exact exclude (1063 / 1000) 1 (1259 / 10000) (6 / 10) hs' (cubic c hI) (by linarith) h1 h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · obtain ⟨v, hvI, hvA⟩ := exists_A c (I := I) (by linarith)
    have h6 := bar3_ge c hI hvI
    obtain ⟨h7, -⟩ := vert_A c (step1 c) hε hε0 hvA
    have h8 := step2_num h3 hY1 (by linarith : 0 < ε)
    rw [show 1 + ε - S β I = S α I by linarith] at h8
    rcases min_le_iff.1 (h8.trans h6) with h9 | h9 <;> linarith

/-! ### Step 3 -/

/-- **Step 3**: `η = 0`. -/
theorem step3 (c : Ctx G A α β s j h) : ∀ I, G.Indep I → S α I + 3 / 2 * s * S β I ≤ 1 + 0 := by
  obtain ⟨η, hη0, hη, I, hI, hIη⟩ := exists_max c (3 / 2 * s)
  suffices h : η ≤ 0 from fun K hK => (hη K hK).trans (by linarith)
  by_contra hlt
  push Not at hlt
  have hs := s_ge c
  have hs' := c.s_le
  have hX := S_nonneg c.hα I
  have hX1 := S_le_one c.hα I
  have hY := S_nonneg c.hβ I
  have hY1 := S_le_one c.hβ I
  have h2 : 3 / 2 * s * S β I ≤ 791 / 1000 * S β I := mul_le_mul_of_nonneg_right (by linarith) hY
  have hYpos : 0 < S β I := by
    rcases hY.eq_or_lt with h | h
    · rw [← h, mul_zero] at hIη; linarith
    · exact h
  have hbar1 : ∀ v ∈ A, 1 - L G α α α β v ≤ 159 / 1000 := by
    intro v hv
    obtain ⟨-, h4, h5, -⟩ := vert_A c (step1 c) (step2 c) (by norm_num) hv
    have l2 := L_nonneg (G := G) c.hα c.hα c.hβ c.hβ v
    have h6 : 3 / 2 * s * L G α α β β v ≤ 791 / 1000 * L G α α β β v :=
      mul_le_mul_of_nonneg_right (by linarith) l2
    linarith
  obtain ⟨z, hzI, hzA⟩ := exists_B c hYpos
  have h7 := transfer1 c hbar1 hzA
  have h8 := vert_B c (step2 c) (by norm_num) z
  have l4 := L_le_one (G := G) c.hβ c.hβ c.hβ c.hβ z
  have h9 := bar0_ge c hI hzI
  have h10 : S α I ≤ 965 / 1000 := by
    by_contra h
    push Not at h
    have := pow_lt_pow_left₀ h (by norm_num) (n := 4) (by norm_num)
    norm_num at this
    linarith
  rcases le_total (S β I) (8 / 10) with h3 | h3
  · exact exclude 1 (791 / 1000) (4 / 100) (8 / 10) hs' (cubic c hI) (by linarith) (by linarith) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · have h11 : 209 / 1000 ≤ S α I := by linarith
    obtain ⟨v, hvI, hvA⟩ := exists_A c (I := I) (by linarith)
    have h6 := bar3_ge c hI hvI
    obtain ⟨h12, -⟩ := vert_A c (step1 c) (step2 c) (by norm_num) hvA
    have h13 : (8 / 10 : ℝ) ^ 3 ≤ S β I ^ 3 := pow_le_pow_left₀ (by norm_num) h3 3
    have h14 : 209 / 1000 * (8 / 10 : ℝ) ^ 3 ≤ S α I * S β I ^ 3 := mul_le_mul h11 h13 (by norm_num) hX
    norm_num at h14
    linarith

/-! ### Step 4 -/

/-- **Step 4**: `ε ≤ 0.025`. -/
theorem step4 (c : Ctx G A α β s j h) : ∀ I, G.Indep I → S α I + 1 * S β I ≤ 1 + 25 / 1000 := by
  obtain ⟨ε, hε0, hε, I, hI, hIε⟩ := exists_max c 1
  suffices h : ε ≤ 25 / 1000 from fun K hK => (hε K hK).trans (by linarith)
  by_contra hlt
  push Not at hlt
  have hs := s_ge c
  have hs' := c.s_le
  have hε1 : ε ≤ 63 / 1000 := by linarith [step2 c I hI]
  have hmax := c.max I hI
  have hY := S_nonneg c.hβ I
  have hY1 := S_le_one c.hβ I
  have h1 : 499 / 10000 ≤ S β I := by nlinarith
  rcases le_total (S β I) (6 / 10) with h3 | h3
  · exact exclude (1025 / 1000) 1 (499 / 10000) (6 / 10) hs' (cubic c hI) (by linarith) h1 h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · obtain ⟨v, hvI, hvA⟩ := exists_A c (I := I) (by linarith)
    have h6 := bar3_ge c hI hvI
    obtain ⟨h7, -⟩ := vert_A c (step3 c) hε hε0 hvA
    have h8 := step2_num h3 hY1 (by linarith : 0 < ε)
    rw [show 1 + ε - S β I = S α I by linarith] at h8
    rcases min_le_iff.1 (h8.trans h6) with h9 | h9 <;> linarith

/-! ### Step 5 -/

/-- (3.46) -/
theorem vert_A' (c : Ctx G A α β s j h) {v : V} (hv : v ∈ A) :
    1 - L G α β β β v ≤ 25 / 1000 ∧ L G α α β β v ≤ 81 / 1000 ∧ 1 - L G α α α β v ≤ 70 / 1000 := by
  obtain ⟨h1, h2, h3, -⟩ := vert_A c (step3 c) (step4 c) (by norm_num) hv
  have l2 := L_nonneg (G := G) c.hα c.hα c.hβ c.hβ v
  have h6 : 3 / 2 * s * L G α α β β v ≤ 791 / 1000 * L G α α β β v :=
    mul_le_mul_of_nonneg_right (by linarith [c.s_le]) l2
  exact ⟨by linarith, by linarith, by linarith⟩

theorem step5_num {Y : ℝ} (hY : 5 / 10 ≤ Y) (hY1 : Y ≤ 1) : 3 / 100 ≤ (1 - 97 / 100 * Y) * Y ^ 3 := by
  have h := affine_ge (n := 4) ![1, 0, 0, 0] ![-97 / 100, 1, 1, 1] (p := 5 / 10) (q := 1) (y := Y)
    (k := 3 / 100) (by norm_num) hY hY1
    (by intro i; fin_cases i <;> simp <;> norm_num)
    (by intro i; fin_cases i <;> simp <;> norm_num) (by norm_num)
    (by simp [Fin.prod_univ_succ]; norm_num)
    (by simp [Fin.prod_univ_succ]; norm_num)
  refine h.trans_eq ?_; simp [Fin.prod_univ_succ]; ring

/-- **Step 5**: `X + 0.97 Y ≤ 1` for every independent set. -/
theorem step5 (c : Ctx G A α β s j h) {I : Finset V} (hI : G.Indep I) : S α I + 97 / 100 * S β I ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have hs' := c.s_le
  have hX := S_nonneg c.hα I
  have hX1 := S_le_one c.hα I
  have hY := S_nonneg c.hβ I
  have hY1 := S_le_one c.hβ I
  have hYpos : 0 < S β I := by linarith
  obtain ⟨z, hzI, hzA⟩ := exists_B c hYpos
  have h7 := transfer1 c (fun v hv => (vert_A' c hv).2.2) hzA
  have h8 := vert_B c (step4 c) (by norm_num) z
  have l4 := L_le_one (G := G) c.hβ c.hβ c.hβ c.hβ z
  have h9 := bar0_ge c hI hzI
  have h10 : S α I ≤ 81 / 100 := by
    by_contra h
    push Not at h
    have := pow_lt_pow_left₀ h (by norm_num) (n := 4) (by norm_num)
    norm_num at this
    linarith
  rcases le_total (S β I) (5 / 10) with h3 | h3
  · exact exclude 1 (97 / 100) (19 / 100) (5 / 10) hs' (cubic c hI) (by linarith) (by linarith) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · obtain ⟨v, hvI, hvA⟩ := exists_A c (I := I) (by linarith)
    have h6 := bar3_ge c hI hvI
    have h11 := (vert_A' c hvA).1
    have h12 := step5_num h3 hY1
    have h13 : (1 - 97 / 100 * S β I) * S β I ^ 3 ≤ S α I * S β I ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

end Turan5.Large
