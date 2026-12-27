import Turan5.Defs

/-!
# Sanity checks: odd 5-graphs

The number of edges of `odd A`, and `odd A` has independent neighbourhoods.
-/

namespace Turan5

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of sets with `i` elements in `A` and `j` elements outside of `A`. -/
theorem card_split (A : Finset V) (i j : ℕ) :
    (univ.filter fun e : Finset V => (e ∩ A).card = i ∧ (e \ A).card = j).card =
      A.card.choose i * (Fintype.card V - A.card).choose j := by
  rw [← Finset.card_compl, ← Finset.card_powersetCard, ← Finset.card_powersetCard,
    ← Finset.card_product]
  refine Finset.card_nbij' (fun e => (e ∩ A, e \ A)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro e he
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
    exact ⟨⟨inter_subset_right, he.1⟩, fun v hv => mem_compl.2 (mem_sdiff.1 hv).2, he.2⟩
  · intro p hp
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    have e1 : (p.1 ∪ p.2) ∩ A = p.1 := by
      ext v
      have := @h1 v; have := @h3 v
      simp only [mem_compl] at this
      simp only [mem_inter, mem_union]; tauto
    have e2 : (p.1 ∪ p.2) \ A = p.2 := by
      ext v
      have := @h1 v; have := @h3 v
      simp only [mem_compl] at this
      simp only [mem_sdiff, mem_union]; tauto
    simp [e1, e2, h2, h4]
  · intro e _
    ext v
    simp only [mem_union, mem_inter, mem_sdiff]; tauto
  · intro p hp
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hp
    obtain ⟨⟨h1, _⟩, h3, _⟩ := hp
    refine Prod.ext ?_ ?_ <;> ext v <;> have := @h1 v <;> have := @h3 v <;>
      simp only [mem_compl] at this <;>
      simp only [mem_inter, mem_union, mem_sdiff] <;> tauto

/-- An edge of `odd A` has four vertices in `A` and one outside, or two in `A` and three outside. -/
theorem mem_odd (A : Finset V) (e : Finset V) :
    e ∈ (odd A).edges ↔ ((e ∩ A).card = 4 ∧ (e \ A).card = 1) ∨
      ((e ∩ A).card = 2 ∧ (e \ A).card = 3) := by
  have h := Finset.card_inter_add_card_sdiff e A
  have hd : ¬ Disjoint e A ↔ (e ∩ A).card ≠ 0 := by
    rw [Finset.disjoint_iff_inter_eq_empty, ne_eq, Finset.card_eq_zero]
  simp only [odd, mem_filter, mem_powersetCard, subset_univ, true_and, hd, Nat.odd_iff]
  omega

theorem card_odd (A : Finset V) : (odd A).edges.card = exOdd (Fintype.card V) A.card := by
  have h : (odd A).edges =
      (univ.filter fun e : Finset V => (e ∩ A).card = 4 ∧ (e \ A).card = 1) ∪
        (univ.filter fun e : Finset V => (e ∩ A).card = 2 ∧ (e \ A).card = 3) := by
    ext e
    rw [mem_odd]
    simp
  rw [h, Finset.card_union_of_disjoint, card_split, card_split]
  · simp [exOdd]
  · rw [Finset.disjoint_left]
    intro e h1 h2
    have h1 := (mem_filter.1 h1).2
    have h2 := (mem_filter.1 h2).2
    omega

/-- `odd A` has independent neighbourhoods. -/
theorem odd_indepNbhds (A : Finset V) : (odd A).IndepNbhds := by
  intro T hT e he hsub
  have key : ∀ v ∈ e, (v ∈ A ↔ Odd (T \ A).card) := by
    intro v hv
    have hv := (mem_filter.1 (hsub hv)).2
    have hvT : v ∉ T := by
      intro h
      have := (odd A).card_eq_five _ hv
      rw [insert_eq_of_mem h] at this
      omega
    have ho := (mem_filter.1 hv).2.1
    by_cases hA : v ∈ A
    · rw [Finset.insert_sdiff_of_mem _ hA] at ho
      exact iff_of_true hA ho
    · rw [Finset.insert_sdiff_of_notMem _ hA, Finset.card_insert_of_notMem
        fun h => hvT (mem_sdiff.1 h).1, Nat.odd_add_one] at ho
      exact iff_of_false hA ho
  obtain ⟨h1, h2⟩ := (mem_filter.1 he).2
  by_cases h : Odd (T \ A).card
  · have : e \ A = ∅ := Finset.sdiff_eq_empty_iff_subset.2 fun v hv => (key v hv).2 h
    rw [this] at h1
    simp at h1
  · exact h2 (Finset.disjoint_left.2 fun v hv hA => h ((key v hv).1 hA))

end Turan5
