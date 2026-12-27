import Powers.Stable.Range

/-!
# The distance to the odd 4-graph in terms of the missing edges of one type (Lemma lem:prop4)
-/

namespace Powers

open Finset

variable {n : ℕ} {G : KGraph 4 (Fin n)} {A : Finset (Fin n)}

theorem ne_zero (h : Setup G A) : G.ne A 0 = 0 := by
  rw [KGraph.ne, card_eq_zero, filter_eq_empty_iff]
  intro e he h0
  rw [typ, card_eq_zero, sdiff_eq_empty_iff_subset] at h0
  exact not_subset_of_setup h he h0

/-- The triples with `j` vertices outside `A`. -/
def trip (A : Finset (Fin n)) (j : ℕ) : Finset (Finset (Fin n)) := ((univ : Finset (Fin n)).powersetCard 3).filter fun T => typ A T = j

theorem trip_card {T : Finset (Fin n)} {j : ℕ} (hT : T ∈ trip A j) : T.card = 3 := (mem_powersetCard.1 (mem_filter.1 hT).1).2

theorem trip_zero (A : Finset (Fin n)) : trip A 0 = A.powersetCard 3 := by
  ext T
  simp only [trip, mem_filter, mem_powersetCard, typ, card_eq_zero, sdiff_eq_empty_iff_subset, subset_univ, true_and]
  tauto

theorem codeg_split (T : Finset (Fin n)) : (G.nbhd T).card = (G.nbhd T ∩ A).card + (G.nbhd T \ A).card := (card_inter_add_card_sdiff _ _).symm

/-- `M₃`: the number of 4-sets with three vertices outside `A` that are not edges. -/
noncomputable def Mthree (G : KGraph 4 (Fin n)) (A : Finset (Fin n)) : ℝ := ((univ \ A).card.choose 3 : ℝ) * A.card - G.ne A 3

theorem missing_eq (h : Setup G A) : missing G A = ((univ \ A).card : ℝ) * (A.card.choose 3 : ℝ) - G.ne A 1 := by
  have h1 : ∑ T ∈ trip A 0, (G.nbhd T \ A).card = (0 + 1) * G.ne A (0 + 1) := sum_codeg_B G (by norm_num) A 0
  rw [trip_zero] at h1
  unfold missing
  rw [sum_sub_distrib, sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]
  congr 1
  have h2 : ∑ T ∈ A.powersetCard 3, (G.nbhd T).card = G.ne A 1 := by
    rw [zero_add, one_mul] at h1
    rw [← h1]
    refine sum_congr rfl fun T hT => ?_
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 hT
    have := nbhd_subset_compl h h3 h4
    congr 1
    ext v
    simp only [mem_sdiff]
    exact ⟨fun hv => ⟨hv, (mem_sdiff.1 (this hv)).2⟩, fun hv => hv.1⟩
  exact_mod_cast h2

theorem two_ne_two (h : Setup G A) : 2 * (G.ne A 2 : ℝ) ≤ (n : ℝ) ^ 3 + 3 * missing G A := by
  have hA : ∑ T ∈ trip A 1, (G.nbhd T ∩ A).card = (4 - 1) * G.ne A 1 := sum_codeg_A G (by norm_num) A 1
  have hB : ∑ T ∈ trip A 1, (G.nbhd T \ A).card = (1 + 1) * G.ne A (1 + 1) := sum_codeg_B G (by norm_num) A 1
  have hc : (trip A 1).card = (univ \ A).card.choose 1 * A.card.choose (3 - 1) := card_typ A 3 1 (by norm_num)
  have h1 : ∑ T ∈ trip A 1, ((G.nbhd T ∩ A).card + (G.nbhd T \ A).card) ≤ (trip A 1).card * A.card := by
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun T hT => ?_
    rw [← codeg_split]
    exact h.max T (by rw [trip_card hT])
  rw [sum_add_distrib, hA, hB, hc] at h1
  norm_num at h1
  have h2 := choose_le A.card 2
  norm_num [Nat.factorial] at h2
  have h3 : A.card.choose 2 * (A.card - 2) = A.card.choose 3 * 3 := (Nat.choose_succ_right_eq A.card 2).symm
  have h4 : (A.card.choose 2 : ℝ) * (A.card - 2) ≤ A.card.choose 3 * 3 := by
    have h5 : ((A.card : ℝ) - 2) ≤ ((A.card - 2 : ℕ) : ℝ) := by
      have : A.card ≤ (A.card - 2) + 2 := by omega
      have : (A.card : ℝ) ≤ ((A.card - 2 : ℕ) : ℝ) + 2 := by exact_mod_cast this
      linarith
    have h6 : (A.card.choose 2 : ℝ) * ((A.card - 2 : ℕ) : ℝ) = A.card.choose 3 * 3 := by exact_mod_cast h3
    rw [← h6]
    exact mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
  have h1' : 3 * (G.ne A 1 : ℝ) + 2 * G.ne A 2 ≤ (univ \ A).card * A.card.choose 2 * A.card := by exact_mod_cast h1
  rw [missing_eq h]
  have hl : ((univ \ A).card : ℝ) ≤ n := by exact_mod_cast (card_le_univ _).trans (Fintype.card_fin n).le
  have hm : (A.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ _).trans (Fintype.card_fin n).le
  have hl0 : (0 : ℝ) ≤ (univ \ A).card := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have h7 := mul_le_mul_of_nonneg_left h4 hl0
  have h8 : ((univ \ A).card : ℝ) * (2 * A.card.choose 2) ≤ n * (n : ℝ) ^ 2 := by
    refine mul_le_mul hl ?_ (by positivity) (by positivity)
    have : (A.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr
    linarith
  nlinarith

/-- `3 M₃ ≤ ∑ (|B| - d_B)` over the triples with two vertices outside `A`. -/
theorem three_Mthree (G : KGraph 4 (Fin n)) (A : Finset (Fin n)) :
    3 * Mthree G A ≤ ∑ T ∈ trip A 2, (((univ \ A).card : ℝ) - (G.nbhd T \ A).card) := by
  have hB : ∑ T ∈ trip A 2, (G.nbhd T \ A).card = (2 + 1) * G.ne A (2 + 1) := sum_codeg_B G (by norm_num) A 2
  have hc : (trip A 2).card = (univ \ A).card.choose 2 * A.card.choose (3 - 2) := card_typ A 3 2 (by norm_num)
  norm_num at hB hc
  have hB' : ∑ T ∈ trip A 2, ((G.nbhd T \ A).card : ℝ) = 3 * G.ne A 3 := by exact_mod_cast hB
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hB', hc, Mthree]
  have h3 : (univ \ A).card.choose 2 * ((univ \ A).card - 2) = (univ \ A).card.choose 3 * 3 := (Nat.choose_succ_right_eq _ 2).symm
  have h4 : (univ \ A).card.choose 3 * 3 ≤ (univ \ A).card.choose 2 * (univ \ A).card := by
    rw [← h3]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h5 : ((univ \ A).card.choose 3 : ℝ) * 3 ≤ (univ \ A).card.choose 2 * (univ \ A).card := by exact_mod_cast h4
  have := mul_le_mul_of_nonneg_right h5 (show (0 : ℝ) ≤ A.card from Nat.cast_nonneg _)
  push_cast
  linarith

theorem four_ne_four (h : Setup G A) : 4 * (G.ne A 4 : ℝ) ≤ Mthree G A := by
  have hA : ∑ T ∈ trip A 3, (G.nbhd T ∩ A).card = (4 - 3) * G.ne A 3 := sum_codeg_A G (by norm_num) A 3
  have hB : ∑ T ∈ trip A 3, (G.nbhd T \ A).card = (3 + 1) * G.ne A (3 + 1) := sum_codeg_B G (by norm_num) A 3
  have hc : (trip A 3).card = (univ \ A).card.choose 3 * A.card.choose (3 - 3) := card_typ A 3 3 (by norm_num)
  have h1 : ∑ T ∈ trip A 3, ((G.nbhd T ∩ A).card + (G.nbhd T \ A).card) ≤ (trip A 3).card * A.card := by
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun T hT => ?_
    rw [← codeg_split]
    exact h.max T (by rw [trip_card hT])
  rw [sum_add_distrib, hA, hB, hc] at h1
  norm_num at h1
  have h1' : (G.ne A 3 : ℝ) + 4 * G.ne A 4 ≤ (univ \ A).card.choose 3 * A.card := by exact_mod_cast h1
  unfold Mthree
  linarith

theorem dist_le_missing (h : Setup G A) : (dist G (odd 4 A) : ℝ) ≤ missing G A + G.ne A 2 + Mthree G A + G.ne A 4 := by
  let Q : ℕ → Finset (Finset (Fin n)) := fun j => ((univ : Finset (Fin n)).powersetCard 4).filter fun e => typ A e = j
  let H : ℕ → Finset (Finset (Fin n)) := fun j => G.edges.filter fun e => typ A e = j
  have hHQ : ∀ j, H j ⊆ Q j := by
    intro j e he
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, G.card_eq e h1⟩, h2⟩
  have hH0 : H 0 = ∅ := card_eq_zero.1 (ne_zero h)
  have hsub : symmDiff G.edges (odd 4 A).edges ⊆ ((Q 1 \ H 1) ∪ H 2) ∪ ((Q 3 \ H 3) ∪ H 4) := by
    intro e he
    simp only [mem_union, mem_sdiff]
    rcases mem_symmDiff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hc := G.card_eq e h1
      have hle : typ A e ≤ 4 := (card_le_card sdiff_subset).trans hc.le
      have hn0 : typ A e ≠ 0 := fun h0 => by
        have : e ∈ H 0 := mem_filter.2 ⟨h1, h0⟩
        rw [hH0] at this
        exact absurd this (notMem_empty _)
      have hno : ¬ (Odd (typ A e) ∧ typ A e < 4) := fun ho =>
        h2 (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hc⟩, ho⟩)
      have hmem : e ∈ H (typ A e) := mem_filter.2 ⟨h1, rfl⟩
      generalize typ A e = j at hle hn0 hno hmem
      interval_cases j
      · exact absurd rfl hn0
      · exact absurd ⟨by decide, by norm_num⟩ hno
      · exact Or.inl (Or.inr hmem)
      · exact absurd ⟨by decide, by norm_num⟩ hno
      · exact Or.inr (Or.inr hmem)
    · obtain ⟨h3, h4, h5⟩ := mem_filter.1 h1
      have h5 : typ A e < 4 := h5
      have h4 : Odd (typ A e) := h4
      have hmem : e ∈ Q (typ A e) := mem_filter.2 ⟨h3, rfl⟩
      have hnH : ∀ j, e ∉ H j := fun j hj => h2 (mem_filter.1 hj).1
      generalize typ A e = j at h4 h5 hmem
      interval_cases j
      · exact absurd h4 (by decide)
      · exact Or.inl (Or.inl ⟨hmem, hnH _⟩)
      · exact absurd h4 (by decide)
      · exact Or.inr (Or.inl ⟨hmem, hnH _⟩)
  have hle := (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add (card_union_le _ _) (card_union_le _ _)))
  rw [card_sdiff_of_subset (hHQ 1), card_sdiff_of_subset (hHQ 3)] at hle
  have hQ1 : (Q 1).card = (univ \ A).card.choose 1 * A.card.choose (4 - 1) := card_typ A 4 1 (by norm_num)
  have hQ3 : (Q 3).card = (univ \ A).card.choose 3 * A.card.choose (4 - 3) := card_typ A 4 3 (by norm_num)
  have hc1 := card_le_card (hHQ 1)
  have hc3 := card_le_card (hHQ 3)
  have hle' : ((symmDiff G.edges (odd 4 A).edges).card : ℝ) ≤ (((Q 1).card : ℝ) - (H 1).card + (H 2).card) + (((Q 3).card : ℝ) - (H 3).card + (H 4).card) := by
    rw [← Nat.cast_sub hc1, ← Nat.cast_sub hc3]
    exact_mod_cast hle
  rw [missing_eq h, Mthree]
  refine hle'.trans (le_of_eq ?_)
  rw [hQ1, hQ3]
  norm_num
  change _ - (G.ne A 1 : ℝ) + G.ne A 2 + (_ - (G.ne A 3 : ℝ) + G.ne A 4) = _
  ring

end Powers
