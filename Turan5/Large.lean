import Turan5.Large.Steps

/-!
# Proposition 3.16: the range `a ≥ 0.655`

The end of the proof: `B` is independent, the quadratic bound (3.48), the variance, and the theorem `stepLarge`.
-/

set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

namespace Turan5

open Finset

namespace Large

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : FiveGraph V} {A : Finset V} {α β : V → ℝ} {s j h : ℝ}

/-! ### The set `B` is independent -/

theorem step5_adj (c : Ctx G A α β s j h) (v : V) :
    L G α α α β v + 97 / 100 * L G α α β β v ≤ 1 ∧ L G α β β β v + 97 / 100 * L G β β β β v ≤ 1 := by
  obtain ⟨-, h1, -, h2⟩ := adj' c (fun I hI => step5 c hI) v
  exact ⟨h1, h2⟩

theorem vert_A'' (c : Ctx G A α β s j h) {v : V} (hv : v ∈ A) :
    1 - L G α α α β v ≤ 277 / 10000 ∧
      (1 - L G α α α β v) + s ^ 2 * (1 - L G α β β β v) ≤ 287 / 10000 := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := w_bounds (s_ge c) c.s_le
  have hs := c.s_le
  obtain ⟨-, -, h3, h4⟩ := vert_A c (step3 c) (step4 c) (by norm_num) hv
  obtain ⟨h5, -⟩ := step5_adj c v
  obtain ⟨-, -, h6, h7⟩ := adj' c (step4 c) v
  have h8 := (vert_A' c hv).1
  have h9 := link_A c hv
  have l2 := L_nonneg (G := G) c.hα c.hα c.hβ c.hβ v
  have h10 : (s ^ 2 - s ^ 3 / 4) * (L G α α β β v - 25 / 1000) ≤ (s ^ 2 - s ^ 3 / 4) * (1 - L G α β β β v) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h11 : 392 / 1000 * L G α α β β v ≤ (97 / 100 - 3 / 2 * s + s ^ 2 - s ^ 3 / 4) * L G α α β β v :=
    mul_le_mul_of_nonneg_right (by linarith) l2
  have h12 : L G α α β β v ≤ 285 / 10000 := by linarith
  have h13 : 3 / 2 * s * L G α α β β v ≤ 791 / 1000 * L G α α β β v :=
    mul_le_mul_of_nonneg_right (by linarith) l2
  have h14 : s ^ 3 / 4 * L G β β β β v ≤ 37 / 1000 * (5 / 100) :=
    mul_le_mul w4 (by linarith) (L_nonneg c.hβ c.hβ c.hβ c.hβ v) (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- `B` contains no edge. -/
theorem indep_B (c : Ctx G A α β s j h) : G.Indep Aᶜ := by
  intro f hf hsub
  obtain ⟨z, hz⟩ : f.Nonempty := card_pos.1 (by rw [G.card_eq_five f hf]; norm_num)
  have hcard : (f.erase z).card = 4 := by rw [card_erase_of_mem hz, G.card_eq_five f hf]
  obtain ⟨v₁, v₂, v₃, v₄, -, -, -, -, -, -, h4⟩ := card_eq_four.1 hcard
  have he : ({z, v₁, v₂, v₃, v₄} : Finset V) ∈ G.edges := by rw [← h4, insert_erase hz]; exact hf
  have hmem : ∀ u ∈ f, u ∉ A := fun u hu => mem_compl.1 (hsub hu)
  have hmem' : ∀ u ∈ f.erase z, u ∉ A := fun u hu => hmem u (mem_of_mem_erase hu)
  have hs := s_ge c
  have hs' := c.s_le
  have w4 := (w_bounds hs hs').2.2.2.1
  have key : ∀ u, u ∉ A →
      (1 - L G α α α α u) + 6 * s ^ 2 * (1 - L G α α β β u) ≤ 4 * s * (152 / 1000) + 1 / 5000 := by
    intro u hu
    have h1 := transfer13 c (fun v hv => (vert_A'' c hv).2) hu
    have h2 : s ^ 3 / 4 * L G β β β β u ≤ 37 / 1000 * 1 :=
      mul_le_mul w4 (L_le_one c.hβ c.hβ c.hβ c.hβ u) (L_nonneg c.hβ c.hβ c.hβ c.hβ u) (by norm_num)
    exact (link_B c u).trans (add_le_add_left (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) _)
  have h0 := union_bound c.nbhds c.hα c.hα c.hα c.hα he
  have h2 := union_bound c.nbhds c.hα c.hα c.hβ c.hβ he
  have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 6 * s ^ 2)
  have k0 := key z (hmem z hz)
  have k1 := key v₁ (hmem' _ (by simp [h4]))
  have k2 := key v₂ (hmem' _ (by simp [h4]))
  have k3 := key v₃ (hmem' _ (by simp [h4]))
  have k4 := key v₄ (hmem' _ (by simp [h4]))
  nlinarith [sq_nonneg (s - 1 / 4)]

theorem L4_eq_zero (c : Ctx G A α β s j h) {z : V} (hz : z ∉ A) : L G β β β β z = 0 := by
  have h1 := one_sub_L_ge c.hβ c.hβ c.hβ c.hβ (indep_B c) (mem_compl.2 hz)
  have h2 : 1 ≤ S β Aᶜ := by
    rw [← M_const c.hβ 1]
    exact M_mono_supp c.hβ fun v hv => by simp [(c.suppβ v).1 hv]
  have h3 : S β Aᶜ = 1 := le_antisymm (S_le_one c.hβ _) h2
  rw [h3] at h1
  linarith [L_nonneg (G := G) c.hβ c.hβ c.hβ c.hβ z]

theorem e5_eq_zero (c : Ctx G A α β s j h) : e5 G β = 0 := by
  refine le_antisymm ?_ (e_mem c).2.2.2.2.1
  exact M_le_const c.hβ fun v hv => (L4_eq_zero c ((c.suppβ v).1 hv)).le

/-- (3.47) -/
theorem bar0_lt (c : Ctx G A α β s j h) {z : V} (hz : z ∉ A) : 1 - L G α α α α z < 16 / 100 := by
  have h1 := vert_B c (step4 c) (by norm_num) z
  rw [L4_eq_zero c hz] at h1
  have h2 := transfer1 c (fun v hv => (vert_A'' c hv).1) hz
  linarith

/-! ### The quadratic bound -/

theorem quad_num1 {X : ℝ} (h1 : 25 / 1000 ≤ X) (h2 : X ≤ 51 / 100) :
    255 / 10000 ≤ X * (55 / 100 * (1 - X) + 1 / 2 * (1 - X) ^ 2) ^ 3 := by
  have h := affine_ge (n := 7) ![0, 1, 1, 1, 105 / 100, 105 / 100, 105 / 100]
    ![1, -1, -1, -1, -1 / 2, -1 / 2, -1 / 2] (k := 255 / 10000) (by norm_num) h1 h2
    (by intro i; fin_cases i <;> simp <;> norm_num)
    (by intro i; fin_cases i <;> simp <;> norm_num) (by norm_num)
    (by simp [Fin.prod_univ_succ]; norm_num)
    (by simp [Fin.prod_univ_succ]; norm_num)
  refine h.trans_eq ?_; simp [Fin.prod_univ_succ]; left; ring

theorem quad_num2 {X : ℝ} (h1 : 51 / 100 ≤ X) (h2 : X ≤ 64 / 100) :
    96 / 10000 ≤ X ^ 3 * (389 / 1000 - 104 / 100 * (X - 51 / 100)) *
      (X - 527 / 1000 * (1 - (389 / 1000 - 104 / 100 * (X - 51 / 100)))) := by
  have h := affine_ge (n := 5) ![0, 0, 0, 389 / 1000 + 104 / 100 * (51 / 100),
      -527 / 1000 * (1 - (389 / 1000 + 104 / 100 * (51 / 100)))]
    ![1, 1, 1, -104 / 100, 1 - 527 / 1000 * (104 / 100)] (k := 96 / 10000) (by norm_num) h1 h2
    (by intro i; fin_cases i <;> simp <;> norm_num)
    (by intro i; fin_cases i <;> simp <;> norm_num) (by norm_num)
    (by simp [Fin.prod_univ_succ]; norm_num)
    (by simp [Fin.prod_univ_succ]; norm_num)
  refine h.trans_eq ?_; simp [Fin.prod_univ_succ]; ring

/-- (3.48) -/
theorem quad (c : Ctx G A α β s j h) {I : Finset V} (hI : G.Indep I) :
    S β I ≤ 55 / 100 * (1 - S α I) + 1 / 2 * (1 - S α I) ^ 2 := by
  have hs' := c.s_le
  have hX := S_nonneg c.hα I
  have hX1 := S_le_one c.hα I
  have hY := S_nonneg c.hβ I
  have hY1 := S_le_one c.hβ I
  by_contra hlt
  push Not at hlt
  have hr : 0 ≤ 55 / 100 * (1 - S α I) + 1 / 2 * (1 - S α I) ^ 2 :=
    add_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)
  have hYpos : 0 < S β I := by linarith
  rcases le_total (S α I) (25 / 1000) with h1 | h1
  · nlinarith
  rcases le_total (S α I) (51 / 100) with h2 | h2
  · obtain ⟨v, hvI, hvA⟩ := exists_A c (I := I) (by linarith)
    have h3 := bar3_ge c hI hvI
    have h4 := (vert_A' c hvA).1
    have h5 := quad_num1 h1 h2
    have h6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hlt.le 3) hX
    linarith
  · obtain ⟨z, hzI, hzA⟩ := exists_B c hYpos
    have h3 := bar0_ge c hI hzI
    have h4 := bar0_lt c hzA
    have h5 : S α I ≤ 64 / 100 := by
      by_contra h
      push Not at h
      have := pow_lt_pow_left₀ h (by norm_num) (n := 4) (by norm_num)
      norm_num at this
      linarith
    have h6 := quad_num2 h2 h5
    have h7 := cubic c hI
    set U := 389 / 1000 - 104 / 100 * (S α I - 51 / 100) with hU
    have hU0 : 0 < U := by linarith
    have h8 : U ≤ S β I := by nlinarith [sq_nonneg (S α I - 51 / 100)]
    have h9 : S α I - 527 / 1000 * (1 - U) ≤ S α I - s * (1 - S β I) := by nlinarith
    have h10 : 0 < S α I - 527 / 1000 * (1 - U) := by linarith
    have h11 : S α I ^ 3 * U * (S α I - 527 / 1000 * (1 - U)) ≤
        S α I ^ 3 * S β I * (S α I - s * (1 - S β I)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h8 (by positivity)) h9 h10.le (by positivity)
    linarith

/-! ### The variance -/

theorem link1_le (c : Ctx G A α β s j h) {z : V} (hz : z ∉ A) :
    L G α α α β z ≤ 945 / 1000 * (1 - L G α α α α z) := by
  set h := 1 - L G α α α α z with hh
  have h16 : h < 16 / 100 := bar0_lt c hz
  have h0 : 0 ≤ h := by linarith [L_le_one (G := G) c.hα c.hα c.hα c.hα z]
  -- the variance lemma for `F = 1 - e`
  have hv := variance c.hα (fun u v w x => 1 - e G z u v w x)
    (fun u v w x => by rw [e_swap23]) (fun u v w x => by rw [e_swap34]) (fun u v w x => by rw [e_swap45])
  have hsq : ∀ u v w x, (1 - e G z u v w x) ^ 2 = 1 - e G z u v w x := by
    intro u v w x; unfold e; split_ifs <;> norm_num
  simp only [hsq] at hv
  rw [← one_sub_L c.hα c.hα c.hα c.hα, ← hh] at hv
  have hf : ∀ u v w, M α (fun x => 1 - e G z u v w x) = 1 - S α (nb G z u v w) := by
    intro u v w; rw [M_sub, M_const c.hα, S_nb]
  simp only [hf] at hv
  have h1 : h = M α fun u => M α fun v => M α fun w => (1 - S α (nb G z u v w)) := by
    rw [hh, one_sub_L c.hα c.hα c.hα c.hα]; simp only [hf]
  have h2 : L G α α α β z ≤ M α fun u => M α fun v => M α fun w =>
      (55 / 100 * (1 - S α (nb G z u v w)) + 1 / 2 * (1 - S α (nb G z u v w)) ^ 2) := by
    rw [L_eq_S]
    exact M_mono c.hα fun u => M_mono c.hα fun v => M_mono c.hα fun w => quad c (nb_indep c.nbhds z u v w)
  have h3 : (M α fun u => M α fun v => M α fun w =>
      (55 / 100 * (1 - S α (nb G z u v w)) + 1 / 2 * (1 - S α (nb G z u v w)) ^ 2)) =
      55 / 100 * h + 1 / 2 * M α fun u => M α fun v => M α fun w => (1 - S α (nb G z u v w)) ^ 2 := by
    rw [h1]; simp only [M_add, M_mul]
  rw [h3] at h2
  nlinarith

theorem e2_le' (c : Ctx G A α β s j h) : e2 G α β ≤ 945 / 1000 * (1 - e1 G α β) := by
  rw [← e2_eq, ← e1_eq, ← M_const c.hβ 1, ← M_sub, ← M_mul]
  refine M_mono_supp c.hβ fun z hz => ?_
  have := link1_le c ((c.suppβ z).1 hz)
  simpa only [M_const c.hβ] using this

/-- `M₁ > 0` -/
theorem e1_lt_one (c : Ctx G A α β s j h) : e1 G α β < 1 := by
  obtain ⟨v, -, hv⟩ := exists_of_S_pos c.hα (I := A) (by rw [S_A c]; norm_num)
  obtain ⟨z, hz⟩ : ∃ z, 0 < β z := by
    by_contra h
    push Not at h
    have h1 := c.hβ.sum_one
    have h2 : ∑ v, β v ≤ 0 := sum_nonpos fun v _ => h v
    linarith
  have h0 : e G z v v v v = 0 := by
    unfold e
    rw [ite_eq_right]
    intro h
    have h1 := G.card_eq_five _ h
    have h2 : ({z, v, v, v, v} : Finset V) = {z, v} := by simp
    rw [h2] at h1
    have := Finset.card_le_two (a := z) (b := v)
    omega
  have h1 : 1 - e1 G α β = M β fun z => M α fun u => M α fun v => M α fun w => M α fun x =>
      (1 - e G z u v w x) := by
    have h2 : M β (fun z => 1 - L G α α α α z) = 1 - M β (L G α α α α) := by rw [M_sub, M_const c.hβ]
    rw [← e1_eq, ← h2]
    exact congrArg (M β) (funext fun z => one_sub_L c.hα c.hα c.hα c.hα z)
  have n1 : ∀ z u v w, 0 ≤ M α fun x => (1 - e G z u v w x) := fun z u v w =>
    M_nonneg c.hα fun x => e_bar_nonneg G z u v w x
  have n2 : ∀ z u v, 0 ≤ M α fun w => M α fun x => (1 - e G z u v w x) := fun z u v =>
    M_nonneg c.hα fun w => n1 z u v w
  have n3 : ∀ z u, 0 ≤ M α fun v => M α fun w => M α fun x => (1 - e G z u v w x) := fun z u =>
    M_nonneg c.hα fun v => n2 z u v
  have n4 : ∀ z, 0 ≤ M α fun u => M α fun v => M α fun w => M α fun x => (1 - e G z u v w x) := fun z =>
    M_nonneg c.hα fun u => n3 z u
  have s1 := single_le_M c.hβ n4 z
  have s2 := single_le_M c.hα (n3 z) v
  have s3 := single_le_M c.hα (n2 z v) v
  have s4 := single_le_M c.hα (n1 z v v) v
  have s5 := single_le_M c.hα (e_bar_nonneg G z v v v) v
  rw [h0, sub_zero, mul_one] at s5
  have p4 := (mul_pos hv hv).trans_le ((mul_le_mul_of_nonneg_left s5 hv.le).trans s4)
  have p3 := (mul_pos hv p4).trans_le s3
  have p2 := (mul_pos hv p3).trans_le s2
  have p1 := (mul_pos hz p2).trans_le s1
  linarith

/-- The end of the proof of Proposition 3.16, with an error: all terms of the loss are small. -/
theorem loss_terms (c : Ctx G A α β s j h) :
    99 / 5000 * s * (1 - e1 G α β) + 7 * s ^ 3 * (1 - e3 G α β) + 4 / 5 * (s - 1 / 2) ^ 2 ≤ 4 * h ∧
    e2 G α β ≤ 945 / 1000 * (1 - e1 G α β) ∧ 97 / 100 * e4 G α β ≤ 1 - e3 G α β := by
  have hs := s_ge c
  have hs' := c.s_le
  have hE := sum_E c
  rw [e5_eq_zero c] at hE
  have h1 := e2_le' c
  have h2 := e1_lt_one c
  obtain ⟨-, -, ⟨-, h3'⟩, ⟨h4, -⟩, -⟩ := e_mem c
  have h3 : e3 G α β + 97 / 100 * e4 G α β ≤ 1 := by
    unfold e3 e4
    rw [← M_mul, ← M_add]
    exact M_le_const c.hα fun v _ => (step5_adj c v).2
  have h5 : 0 ≤ 3 * s ^ 3 * (1 - e3 G α β - 97 / 100 * e4 G α β) := mul_nonneg (by positivity) (by linarith)
  have h6 : 0 ≤ s ^ 3 * e4 G α β * (291 / 100 - 5 * s) :=
    mul_nonneg (mul_nonneg (by positivity) h4) (by linarith)
  have h7 : 10 * s ^ 2 * e2 G α β ≤ 10 * s ^ 2 * (945 / 1000 * (1 - e1 G α β)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h8 : 0 ≤ s * (1 - e1 G α β) * (5 - 99 / 5000 - 945 / 100 * s) :=
    mul_nonneg (mul_nonneg c.s_pos.le (by linarith)) (by linarith)
  exact ⟨by linarith, h1, by linarith⟩

theorem contradiction (c : Ctx G A α β s j 0) : False := by
  obtain ⟨h1, -, -⟩ := loss_terms c
  have h2 : 0 < s * (1 - e1 G α β) := mul_pos c.s_pos (by linarith [e1_lt_one c])
  have h3 : 0 ≤ s ^ 3 * (1 - e3 G α β) :=
    mul_nonneg (pow_nonneg c.s_pos.le 3) (by linarith [(e_mem c).2.2.1.2])
  linarith [sq_nonneg (s - 1 / 2)]

end Large

/-- **Proposition 3.16.** The range `a ≥ 0.655`. -/
theorem stepLarge : StepLarge := by
  intro V _ _ G μ A hc hA ha
  obtain ⟨α, β, s, j, c⟩ := Large.ctx_of_counterexample hc hA ha
  exact Large.contradiction c

end Turan5
