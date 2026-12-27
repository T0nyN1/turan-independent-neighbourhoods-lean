import PowersFive.Glue.Range

/-!
# Counting edges by the number of vertices outside a largest neighbourhood, in terms of `missing`
-/

namespace PowersFive

open Finset Powers

variable {n : ℕ} {G : KGraph 5 (Fin n)} {A : Finset (Fin n)}

theorem ne_zero (h : Setup G A) : G.ne A 0 = 0 := by
  rw [KGraph.ne, card_eq_zero, filter_eq_empty_iff]
  intro e he h0
  rw [typ, card_eq_zero, sdiff_eq_empty_iff_subset] at h0
  exact not_subset_of_setup h he h0

/-- The 4-sets with `j` vertices outside `A`. -/
def quad (A : Finset (Fin n)) (j : ℕ) : Finset (Finset (Fin n)) := ((univ : Finset (Fin n)).powersetCard 4).filter fun T => typ A T = j

theorem quad_card {T : Finset (Fin n)} {j : ℕ} (hT : T ∈ quad A j) : T.card = 4 := (mem_powersetCard.1 (mem_filter.1 hT).1).2

theorem quad_zero (A : Finset (Fin n)) : quad A 0 = A.powersetCard 4 := by
  ext T
  simp only [quad, mem_filter, mem_powersetCard, typ, card_eq_zero, sdiff_eq_empty_iff_subset, subset_univ, true_and]
  tauto

theorem codeg_split (T : Finset (Fin n)) : (G.nbhd T).card = (G.nbhd T ∩ A).card + (G.nbhd T \ A).card := (card_inter_add_card_sdiff _ _).symm

theorem quad_inter (G : KGraph 5 (Fin n)) (A : Finset (Fin n)) (j : ℕ) : ∑ T ∈ quad A j, (G.nbhd T ∩ A).card = (5 - j) * G.ne A j :=
  sum_codeg_A G (by norm_num) A j

theorem quad_sdiff (G : KGraph 5 (Fin n)) (A : Finset (Fin n)) (j : ℕ) : ∑ T ∈ quad A j, (G.nbhd T \ A).card = (j + 1) * G.ne A (j + 1) :=
  sum_codeg_B G (by norm_num) A j

theorem card_quad (A : Finset (Fin n)) (j : ℕ) (hj : j ≤ 4) : (quad A j).card = (univ \ A).card.choose j * A.card.choose (4 - j) := card_typ A 4 j hj

theorem missing_eq (h : Setup G A) : missing G A = ((univ \ A).card : ℝ) * (A.card.choose 4 : ℝ) - G.ne A 1 := by
  have h1 := quad_sdiff G A 0
  rw [quad_zero] at h1
  unfold missing
  rw [sum_sub_distrib, sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]
  congr 1
  have h2 : ∑ T ∈ A.powersetCard 4, (G.nbhd T).card = G.ne A 1 := by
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

/-- Few edges have exactly two vertices outside `A`. -/
theorem two_ne_two (h : Setup G A) : 2 * (G.ne A 2 : ℝ) ≤ (n : ℝ) ^ 4 + 4 * missing G A := by
  have hA := quad_inter G A 1
  have hB := quad_sdiff G A 1
  have hc := card_quad A 1 (by norm_num)
  have h1 : ∑ T ∈ quad A 1, ((G.nbhd T ∩ A).card + (G.nbhd T \ A).card) ≤ (quad A 1).card * A.card := by
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun T hT => ?_
    rw [← codeg_split]
    exact h.max T (by rw [quad_card hT])
  rw [sum_add_distrib, hA, hB, hc] at h1
  norm_num at h1
  have h2 := choose_le A.card 3
  norm_num [Nat.factorial] at h2
  have h3 : A.card.choose 3 * (A.card - 3) = A.card.choose 4 * 4 := (Nat.choose_succ_right_eq A.card 3).symm
  have h4 : (A.card.choose 3 : ℝ) * (A.card - 3) ≤ A.card.choose 4 * 4 := by
    have h5 : ((A.card : ℝ) - 3) ≤ ((A.card - 3 : ℕ) : ℝ) := by
      have : A.card ≤ (A.card - 3) + 3 := by omega
      have : (A.card : ℝ) ≤ ((A.card - 3 : ℕ) : ℝ) + 3 := by exact_mod_cast this
      linarith
    have h6 : (A.card.choose 3 : ℝ) * ((A.card - 3 : ℕ) : ℝ) = A.card.choose 4 * 4 := by exact_mod_cast h3
    rw [← h6]
    exact mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
  have h1' : 4 * (G.ne A 1 : ℝ) + 2 * G.ne A 2 ≤ (univ \ A).card * A.card.choose 3 * A.card := by exact_mod_cast h1
  rw [missing_eq h]
  have hl := card_le_n (univ \ A)
  have hm := card_le_n A
  have hl0 : (0 : ℝ) ≤ (univ \ A).card := Nat.cast_nonneg _
  have h7 := mul_le_mul_of_nonneg_left h4 hl0
  have h8 : ((univ \ A).card : ℝ) * (3 * A.card.choose 3) ≤ n * (n : ℝ) ^ 3 := by
    refine mul_le_mul hl ?_ (by positivity) (by positivity)
    have : (A.card : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := by gcongr
    have : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
    linarith
  nlinarith

/-- A neighbourhood cannot have many vertices in `A` and many outside `A`. -/
theorem inter_mul_le (h : Setup G A) {T : Finset (Fin n)} (hT : T.card = 4) :
    ((G.nbhd T ∩ A).card.choose 4 : ℝ) * (G.nbhd T \ A).card ≤ missing G A := by
  have h1 : ((G.nbhd T ∩ A).card.choose 4 : ℝ) * (G.nbhd T \ A).card = ∑ _R ∈ (G.nbhd T ∩ A).powersetCard 4, ((G.nbhd T \ A).card : ℝ) := by
    rw [sum_const, card_powersetCard, nsmul_eq_mul]
  rw [h1]
  unfold missing
  refine (sum_le_sum fun R hR => ?_).trans (sum_le_sum_of_subset_of_nonneg (powersetCard_mono inter_subset_right) fun R hR _ => ?_)
  · obtain ⟨h2, h3⟩ := mem_powersetCard.1 hR
    have h4 := nbhd_disjoint h.indep (by rw [hT]) (by rw [h3]) (h2.trans inter_subset_left)
    have h5 := nbhd_subset_compl h (h2.trans inter_subset_right) h3
    have h6 : (G.nbhd T \ A) ∪ G.nbhd R ⊆ univ \ A := union_subset (sdiff_subset_sdiff (subset_univ _) (Subset.refl _)) h5
    have h7 := card_le_card h6
    rw [card_union_of_disjoint (disjoint_of_subset_left sdiff_subset h4.symm)] at h7
    have : ((G.nbhd T \ A).card : ℝ) + (G.nbhd R).card ≤ (univ \ A).card := by exact_mod_cast h7
    linarith
  · obtain ⟨h2, h3⟩ := mem_powersetCard.1 hR
    exact sub_nonneg.2 (by exact_mod_cast card_le_card (nbhd_subset_compl h h2 h3))

/-- Few edges are disjoint from `A`. -/
theorem choose_mul_ne_five (h : Setup G A) : (A.card.choose 4 : ℝ) * G.ne A 5 ≤ missing G A * (n.choose 4 : ℝ) := by
  have h1 : (A.card.choose 4 : ℝ) * G.ne A 5 = ∑ _T ∈ A.powersetCard 4, (G.ne A 5 : ℝ) := by
    rw [sum_const, card_powersetCard, nsmul_eq_mul]
  rw [h1]
  unfold missing
  rw [sum_mul]
  refine sum_le_sum fun T hT => ?_
  obtain ⟨h2, h3⟩ := mem_powersetCard.1 hT
  have h4 := nbhd_subset_compl h h2 h3
  have h5 : (((univ \ A).card : ℝ) - (G.nbhd T).card) = (((univ \ A) \ G.nbhd T).card : ℝ) := by
    rw [card_sdiff_of_subset h4, Nat.cast_sub (card_le_card h4)]
  rw [h5]
  have h6 : G.edges.filter (fun e => typ A e = 5) ⊆
      (((univ \ A) \ G.nbhd T) ×ˢ (univ : Finset (Fin n)).powersetCard 4).image fun x => insert x.1 x.2 := by
    intro e he
    obtain ⟨he1, he2⟩ := mem_filter.1 he
    have hc := G.card_eq e he1
    have hn := h.indep T (by rw [h3]) e he1
    obtain ⟨v, hv, hvn⟩ := not_subset.1 hn
    have hd : e \ A = e := eq_of_subset_of_card_le sdiff_subset (by rw [hc]; exact he2.ge)
    have hvA : v ∉ A := by
      rw [← hd] at hv
      exact (mem_sdiff.1 hv).2
    refine mem_image.2 ⟨(v, e.erase v), mem_product.2 ⟨mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, hvA⟩, hvn⟩, mem_powersetCard.2 ⟨subset_univ _, ?_⟩⟩, insert_erase hv⟩
    rw [card_erase_of_mem hv, hc]
  have h7 := (card_le_card h6).trans card_image_le
  rw [card_product, card_powersetCard, card_univ, Fintype.card_fin] at h7
  exact_mod_cast h7

/-- The number of 5-sets with three vertices outside `A` that are not edges. -/
noncomputable def Mthree (G : KGraph 5 (Fin n)) (A : Finset (Fin n)) : ℝ := ((univ \ A).card.choose 3 : ℝ) * A.card.choose 2 - G.ne A 3

theorem Mthree_nonneg (G : KGraph 5 (Fin n)) (A : Finset (Fin n)) : 0 ≤ Mthree G A := by
  have h1 : G.edges.filter (fun e => typ A e = 3) ⊆ ((univ : Finset (Fin n)).powersetCard 5).filter fun e => typ A e = 3 := by
    intro e he
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, G.card_eq e h1⟩, h2⟩
  have h2 := card_le_card h1
  rw [card_typ A 5 3 (by norm_num)] at h2
  unfold Mthree
  rw [sub_nonneg]
  exact_mod_cast h2

theorem dist_le_missing (h : Setup G A) :
    (dist G (odd 5 A) : ℝ) ≤ missing G A + G.ne A 2 + Mthree G A + G.ne A 4 + G.ne A 5 := by
  let Q : ℕ → Finset (Finset (Fin n)) := fun j => ((univ : Finset (Fin n)).powersetCard 5).filter fun e => typ A e = j
  let H : ℕ → Finset (Finset (Fin n)) := fun j => G.edges.filter fun e => typ A e = j
  have hHQ : ∀ j, H j ⊆ Q j := by
    intro j e he
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, G.card_eq e h1⟩, h2⟩
  have hH0 : H 0 = ∅ := card_eq_zero.1 (ne_zero h)
  have hsub : symmDiff G.edges (odd 5 A).edges ⊆ (((Q 1 \ H 1) ∪ H 2) ∪ ((Q 3 \ H 3) ∪ H 4)) ∪ H 5 := by
    intro e he
    simp only [mem_union, mem_sdiff]
    rcases mem_symmDiff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hc := G.card_eq e h1
      have hle : typ A e ≤ 5 := (card_le_card sdiff_subset).trans hc.le
      have hn0 : typ A e ≠ 0 := fun h0 => by
        have : e ∈ H 0 := mem_filter.2 ⟨h1, h0⟩
        rw [hH0] at this
        exact absurd this (notMem_empty _)
      have hno : ¬ (Odd (typ A e) ∧ typ A e < 5) := fun ho =>
        h2 (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hc⟩, ho⟩)
      have hmem : e ∈ H (typ A e) := mem_filter.2 ⟨h1, rfl⟩
      generalize typ A e = j at hle hn0 hno hmem
      interval_cases j
      · exact absurd rfl hn0
      · exact absurd ⟨by decide, by norm_num⟩ hno
      · exact Or.inl (Or.inl (Or.inr hmem))
      · exact absurd ⟨by decide, by norm_num⟩ hno
      · exact Or.inl (Or.inr (Or.inr hmem))
      · exact Or.inr hmem
    · obtain ⟨h3, h4, h5⟩ := mem_filter.1 h1
      have h5 : typ A e < 5 := h5
      have h4 : Odd (typ A e) := h4
      have hmem : e ∈ Q (typ A e) := mem_filter.2 ⟨h3, rfl⟩
      have hnH : ∀ j, e ∉ H j := fun j hj => h2 (mem_filter.1 hj).1
      generalize typ A e = j at h4 h5 hmem
      interval_cases j
      · exact absurd h4 (by decide)
      · exact Or.inl (Or.inl (Or.inl ⟨hmem, hnH _⟩))
      · exact absurd h4 (by decide)
      · exact Or.inl (Or.inr (Or.inl ⟨hmem, hnH _⟩))
      · exact absurd h4 (by decide)
  have hle := (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add_left ((card_union_le _ _).trans
    (add_le_add (card_union_le _ _) (card_union_le _ _))) _))
  rw [card_sdiff_of_subset (hHQ 1), card_sdiff_of_subset (hHQ 3)] at hle
  have hQ1 : (Q 1).card = (univ \ A).card.choose 1 * A.card.choose (5 - 1) := card_typ A 5 1 (by norm_num)
  have hQ3 : (Q 3).card = (univ \ A).card.choose 3 * A.card.choose (5 - 3) := card_typ A 5 3 (by norm_num)
  have hc1 := card_le_card (hHQ 1)
  have hc3 := card_le_card (hHQ 3)
  have hle' : ((symmDiff G.edges (odd 5 A).edges).card : ℝ) ≤
      (((Q 1).card : ℝ) - (H 1).card + (H 2).card) + (((Q 3).card : ℝ) - (H 3).card + (H 4).card) + (H 5).card := by
    rw [← Nat.cast_sub hc1, ← Nat.cast_sub hc3]
    exact_mod_cast hle
  rw [missing_eq h, Mthree]
  refine hle'.trans (le_of_eq ?_)
  rw [hQ1, hQ3]
  norm_num
  change _ - (G.ne A 1 : ℝ) + G.ne A 2 + (_ - (G.ne A 3 : ℝ) + G.ne A 4) + (G.ne A 5 : ℝ) = _
  ring

end PowersFive
