import Powers.Main.Small

/-!
# Part Main: the edges outside `A`, parts (c) and (e) of the main inequality
-/

namespace Powers

open Finset

set_option linter.unusedSectionVars false

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

variable {G : KGraph k V} {A : Finset V}

/-- `V \ (A ∪ Z)` is a largest set outside `A` that contains no edge. -/
structure Transversal (G : KGraph k V) (A Z : Finset V) : Prop where
  sub : Z ⊆ univ \ A
  indep : ∀ e ∈ G.edges, ¬ e ⊆ (univ \ A) \ Z
  largest : ∀ I ⊆ univ \ A, (∀ e ∈ G.edges, ¬ e ⊆ I) → I.card + Z.card ≤ (univ \ A).card

theorem exists_transversal (hk : 1 ≤ k) (G : KGraph k V) (A : Finset V) : ∃ Z : Finset V, Transversal G A Z := by
  classical
  obtain ⟨I, hI, hmax⟩ := exists_max_image ((univ \ A).powerset.filter fun I => ∀ e ∈ G.edges, ¬ e ⊆ I) card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, fun e he h => by
      have h1 := G.card_eq e he
      rw [subset_empty.1 h, card_empty] at h1
      omega⟩⟩
  obtain ⟨h1, h2⟩ := mem_filter.1 hI
  rw [mem_powerset] at h1
  refine ⟨(univ \ A) \ I, sdiff_subset, ?_, fun J hJ hJ' => ?_⟩
  · rw [Finset.sdiff_sdiff_eq_self h1]
    exact h2
  · have h3 := hmax J (mem_filter.2 ⟨mem_powerset.2 hJ, hJ'⟩)
    have h4 := card_sdiff_add_card_eq_card h1
    omega

theorem Transversal.meets {Z : Finset V} (hZ : Transversal G A Z) : ∀ e ∈ G.edges, e ⊆ univ \ A → (e ∩ Z).Nonempty := by
  intro e he heB
  by_contra h
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at h
  exact hZ.indep e he fun v hv => mem_sdiff.2 ⟨heB hv, disjoint_left.1 h hv⟩

/-- Part (e), second statement. -/
theorem Transversal.card_edges_le {Z : Finset V} (hZ : Transversal G A Z) :
    (G.edges.filter fun e => e ⊆ univ \ A).card ≤ Z.card * (univ \ A).card.choose (k - 1) := by
  have h1 : (G.edges.filter fun e => e ⊆ univ \ A) ⊆
      Z.biUnion fun v => ((univ \ A).powersetCard (k - 1)).image (insert v) := by
    intro e he
    obtain ⟨he, heB⟩ := mem_filter.1 he
    obtain ⟨v, hv⟩ := hZ.meets e he heB
    obtain ⟨hve, hvZ⟩ := mem_inter.1 hv
    refine mem_biUnion.2 ⟨v, hvZ, mem_image.2 ⟨e.erase v, mem_powersetCard.2 ⟨(erase_subset _ _).trans heB, ?_⟩, insert_erase hve⟩⟩
    rw [card_erase_of_mem hve, G.card_eq e he]
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  rw [← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun v _ => ?_
  exact card_image_le.trans (card_powersetCard _ _).le

/-- The loss of every set inside `A`. -/
theorem Setup.lossIn_term_ge (h : Setup G A) {Z : Finset V} (hZ : Transversal G A Z) {p : ℝ} (hp : 1 ≤ p) {T : Finset V}
    (hT : T.card + 1 = k) (hTA : T ⊆ A) :
    (Z.card : ℝ) * ((univ \ A).card : ℝ) ^ (p - 1) ≤ ((univ \ A).card : ℝ) ^ p - ((G.nbhd T).card : ℝ) ^ p := by
  have h1 : (G.nbhd T).card + Z.card ≤ (univ \ A).card := hZ.largest _ (h.nbhd_sub hT hTA) (h.indep T hT)
  have h2 : ((G.nbhd T).card : ℝ) + Z.card ≤ (univ \ A).card := by exact_mod_cast h1
  have h3 := rpow_sub_ge (u := (univ \ A).card) (v := (G.nbhd T).card) (by positivity) (by linarith [(Nat.cast_nonneg Z.card : (0 : ℝ) ≤ _)]) hp
  refine le_trans ?_ h3
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem card_typ_zero (A : Finset V) (r : ℕ) :
    (((univ : Finset V).powersetCard r).filter fun T => typ A T = 0).card = A.card.choose r := by
  rw [card_typ A r 0 (Nat.zero_le _)]
  simp

/-- Part (e), first statement. -/
theorem Setup.partE (h : Setup G A) (hk : 1 ≤ k) {Z : Finset V} (hZ : Transversal G A Z) {p : ℝ} (hp : 1 ≤ p) :
    (A.card.choose (k - 1) : ℝ) * Z.card * ((univ \ A).card : ℝ) ^ (p - 1) ≤ lossIn G A p := by
  have h1 := card_nsmul_le_sum (((univ : Finset V).powersetCard (k - 1)).filter fun T => typ A T = 0)
    (fun T => ((univ \ A).card : ℝ) ^ p - ((G.nbhd T).card : ℝ) ^ p) ((Z.card : ℝ) * ((univ \ A).card : ℝ) ^ (p - 1))
    (fun T hT => h.lossIn_term_ge hZ hp ((mem_sets hk).1 (mem_filter.1 hT).1) (typ_eq_zero.1 (mem_filter.1 hT).2))
  rw [card_typ_zero, nsmul_eq_mul] at h1
  rw [mul_assoc]
  exact h1

/-- The codegrees inside `V \ A` of the sets outside `A`. -/
theorem sum_outside_le (hk : 2 ≤ k) {Z : Finset V} (hZ : Transversal G A Z) {p : ℝ} (hp : 1 ≤ p) :
    ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter (fun T => typ A T = k - 1), ((G.nbhd T \ A).card : ℝ) ^ p ≤
      (Z.card : ℝ) * ((univ \ A).card : ℝ) ^ (p - 1) * (k * ((univ \ A).card : ℝ) ^ (k - 1) / (k - 1).factorial) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
  have hp0 : 0 ≤ p := by linarith
  set m : ℝ := ((univ \ A).card : ℝ) with hm
  have hm0 : 0 ≤ m := by positivity
  have hzm : (Z.card : ℝ) ≤ m := by rw [hm]; exact_mod_cast card_le_card hZ.sub
  have hz0 : (0 : ℝ) ≤ Z.card := by positivity
  -- each term
  have h1 : ∀ T ∈ ((univ : Finset V).powersetCard (r + 1)).filter (fun T => typ A T = r + 1),
      ((G.nbhd T \ A).card : ℝ) ^ p ≤ (Z.card : ℝ) ^ p + if Disjoint T Z then 0 else m ^ p := by
    intro T hT
    obtain ⟨hT1, hT2⟩ := mem_filter.1 hT
    have hTc := (mem_powersetCard.1 hT1).2
    split_ifs with hd
    · rw [add_zero]
      refine Real.rpow_le_rpow (by positivity) ?_ hp0
      have : G.nbhd T \ A ⊆ Z := by
        intro v hv
        obtain ⟨hv, hvA⟩ := mem_sdiff.1 hv
        by_contra hvZ
        have hTB : T ⊆ univ \ A := typ_eq_card.1 (by rw [hT2, hTc])
        refine hZ.indep _ (mem_nbhd.1 hv) fun w hw => ?_
        rcases mem_insert.1 hw with rfl | hw
        · simp [hvA, hvZ]
        · exact mem_sdiff.2 ⟨hTB hw, disjoint_left.1 hd hw⟩
      exact_mod_cast card_le_card this
    · have h2 : ((G.nbhd T \ A).card : ℝ) ^ p ≤ m ^ p :=
        Real.rpow_le_rpow (by positivity) (by rw [hm]; exact_mod_cast card_le_card (sdiff_subset_sdiff (subset_univ _) subset_rfl)) hp0
      have h3 : (0 : ℝ) ≤ (Z.card : ℝ) ^ p := by positivity
      linarith
  -- the numbers of sets
  have h2 : (((univ : Finset V).powersetCard (r + 1)).filter (fun T => typ A T = r + 1)).card = (univ \ A).card.choose (r + 1) := by
    rw [card_typ A (r + 1) (r + 1) le_rfl]; simp
  have h3 : ((((univ : Finset V).powersetCard (r + 1)).filter (fun T => typ A T = r + 1)).filter fun T => ¬ Disjoint T Z).card ≤
      Z.card * (univ \ A).card.choose r := by
    have h4 : (((univ : Finset V).powersetCard (r + 1)).filter (fun T => typ A T = r + 1)).filter (fun T => ¬ Disjoint T Z) ⊆
        Z.biUnion fun v => ((univ : Finset V).powersetCard (r + 1)).filter fun T => v ∈ T ∧ typ A T = r + 1 := by
      intro T hT
      obtain ⟨hT, hd⟩ := mem_filter.1 hT
      obtain ⟨hT1, hT2⟩ := mem_filter.1 hT
      obtain ⟨v, hv, hvZ⟩ := not_disjoint_iff.1 hd
      exact mem_biUnion.2 ⟨v, hvZ, mem_filter.2 ⟨hT1, hv, hT2⟩⟩
    refine (card_le_card h4).trans (card_biUnion_le.trans ?_)
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun v hv => ?_
    refine (card_contain_le A r (mem_sdiff.1 (hZ.sub hv)).2 (fun j => j = r + 1)).trans (le_of_eq ?_)
    have h5 : (((univ : Finset V).powersetCard r).filter fun T => typ A T + 1 = r + 1) =
        ((univ : Finset V).powersetCard r).filter fun T => typ A T = r := filter_congr fun T _ => by omega
    rw [h5, card_typ A r r le_rfl]
    simp
  have h4 : ((univ \ A).card.choose (r + 1) : ℝ) ≤ m ^ (r + 1) / (r + 1).factorial := choose_le _ _
  have h5 : ((univ \ A).card.choose r : ℝ) ≤ m ^ r / r.factorial := choose_le _ _
  have h6 : ((((((univ : Finset V).powersetCard (r + 1)).filter (fun T => typ A T = r + 1)).filter fun T => ¬ Disjoint T Z).card : ℕ) : ℝ) ≤
      Z.card * (m ^ r / r.factorial) := by
    refine le_trans (by exact_mod_cast h3 : _ ≤ (Z.card : ℝ) * ((univ \ A).card.choose r : ℝ)) ?_
    gcongr
  -- powers
  have h7 : (Z.card : ℝ) ^ p ≤ Z.card * m ^ (p - 1) := by
    rcases hz0.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
    · have h8 : (Z.card : ℝ) ^ p = Z.card * (Z.card : ℝ) ^ (p - 1) := by
        nth_rewrite 2 [← Real.rpow_one (Z.card : ℝ)]
        rw [← Real.rpow_add h0]
        congr 1
        ring
      rw [h8]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz0 hzm (by linarith)) hz0
  have h8 : m ^ p ≤ m * m ^ (p - 1) := by
    rcases hm0.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
    · refine le_of_eq ?_
      nth_rewrite 2 [← Real.rpow_one m]
      rw [← Real.rpow_add h0]
      congr 1
      ring
  have hq : 0 ≤ m ^ (p - 1) := by positivity
  show ∑ T ∈ ((univ : Finset V).powersetCard (r + 1)).filter (fun T => typ A T = r + 1), ((G.nbhd T \ A).card : ℝ) ^ p ≤
    (Z.card : ℝ) * m ^ (p - 1) * (((r + 2 : ℕ) : ℝ) * m ^ (r + 1) / (r + 1).factorial)
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, sum_const, h2, nsmul_eq_mul, sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
  have hfac : ((r + 1).factorial : ℝ) = (r + 1) * r.factorial := by rw [Nat.factorial_succ]; push_cast; ring
  have hf0 : (0 : ℝ) < r.factorial := by positivity
  calc _ ≤ m ^ (r + 1) / (r + 1).factorial * (Z.card * m ^ (p - 1)) + Z.card * (m ^ r / r.factorial) * (m * m ^ (p - 1)) := by
        gcongr
    _ = _ := by
        rw [hfac]
        push_cast
        field_simp
        ring

/-- Part (c). -/
theorem Setup.partC (h : Setup G A) (hk : 3 ≤ k) (hodd : Odd k) {Z : Finset V} (hZ : Transversal G A Z) {p : ℝ} (hp : 1 ≤ p) :
    ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter (fun T => typ A T = k - 1), ((G.nbhd T \ A).card : ℝ) ^ p ≤
      θ₃ k (ratio A) * (lossIn G A p + (k : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ ((k : ℝ) - 2 + p)) := by
  have hV := h.card_V
  have hmn : ((univ \ A).card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
  have hZn : (Z.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
  have hE := h.partE (by omega) hZ hp
  have hchoose := choose_ge (r := k - 1) (card_le_univ A) (by omega)
  have hA := h.ratio_pos
  have hθ : θ₃ k (ratio A) = k * ((1 - ratio A) / ratio A) ^ (k - 1) := by unfold θ₃; rw [ite_eq_left hodd]
  have hθ0 : 0 ≤ θ₃ k (ratio A) := by
    rw [hθ]
    have := ratio_le_one A
    exact mul_nonneg (by positivity) (pow_nonneg (div_nonneg (by linarith) hA.le) _)
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have h1 : (k : ℝ) * ((univ \ A).card : ℝ) ^ (k - 1) = θ₃ k (ratio A) * (A.card : ℝ) ^ (k - 1) := by
    rw [hθ, card_compl_eq_ratio A hV, card_eq_ratio A hV, mul_pow, mul_pow, div_pow]
    field_simp
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  set m : ℝ := ((univ \ A).card : ℝ) with hm
  set y : ℝ := (Z.card : ℝ) * m ^ (p - 1) with hy
  have hm0 : 0 ≤ m := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hyn : y ≤ n ^ p := by
    have h2 : n ^ p = n * n ^ (p - 1) := by
      nth_rewrite 2 [← Real.rpow_one n]
      rw [← Real.rpow_add hn]
      congr 1
      ring
    rw [h2]
    exact mul_le_mul hZn (Real.rpow_le_rpow hm0 hmn (by linarith)) (by positivity) hn.le
  refine (sum_outside_le (by omega) hZ hp).trans ?_
  rw [h1]
  have hf : (1 : ℝ) ≤ (k - 1).factorial := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
  have h3 : (A.card : ℝ) ^ (k - 1) / (k - 1).factorial ≤ (A.card.choose (k - 1) : ℝ) + (k : ℝ) ^ 2 * n ^ (k - 2) := by
    have h4 : (((k - 1 : ℕ) : ℝ)) ^ 2 * n ^ (k - 1 - 1) / (k - 1).factorial ≤ (k : ℝ) ^ 2 * n ^ (k - 2) := by
      have h5 : (((k - 1 : ℕ) : ℝ)) ^ 2 ≤ (k : ℝ) ^ 2 := by
        have : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le _ _
        gcongr
      rw [show k - 1 - 1 = k - 2 by omega]
      exact (div_le_self (by positivity) hf).trans (by gcongr)
    rw [sub_div] at hchoose
    linarith
  calc y * (θ₃ k (ratio A) * (A.card : ℝ) ^ (k - 1) / (k - 1).factorial)
      = θ₃ k (ratio A) * (y * ((A.card : ℝ) ^ (k - 1) / (k - 1).factorial)) := by ring
    _ ≤ θ₃ k (ratio A) * (y * ((A.card.choose (k - 1) : ℝ) + (k : ℝ) ^ 2 * n ^ (k - 2))) := by gcongr
    _ = θ₃ k (ratio A) * ((A.card.choose (k - 1) : ℝ) * Z.card * m ^ (p - 1) + (k : ℝ) ^ 2 * (n ^ (k - 2) * y)) := by rw [hy]; ring
    _ ≤ θ₃ k (ratio A) * (lossIn G A p + (k : ℝ) ^ 2 * (n ^ (k - 2) * n ^ p)) := by gcongr
    _ = _ := by rw [hndef, pow_mul_rpow' hV (by omega)]

end Powers
