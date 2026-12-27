import Powers.Stab.Clone

/-!
# Differences at a vertex

`dz G H z` is the number of edges through `z` in which `G` and `H` differ. The two ideal links of `z` are the links of `z` in `odd k (insert z A)`
and in `odd k (A.erase z)`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Powers.Stab

open Finset

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of edges through `z` in which `G` and `H` differ. -/
def dz (G H : KGraph k V) (z : V) : ℕ := ((symmDiff G.edges H.edges).filter fun e => z ∈ e).card

theorem dz_comm (G H : KGraph k V) (z : V) : dz G H z = dz H G z := by unfold dz; rw [symmDiff_comm]

theorem dist_comm' (G H : KGraph k V) : dist G H = dist H G := by unfold dist; rw [symmDiff_comm]

theorem dz_triangle (G H K : KGraph k V) (z : V) : dz G K z ≤ dz G H z + dz H K z := by
  unfold dz
  refine (card_le_card fun e he => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_symmDiff, mem_union] at he ⊢
  tauto

theorem dist_triangle' (G H K : KGraph k V) : dist G K ≤ dist G H + dist H K := by
  unfold dist
  refine (card_le_card fun e he => ?_).trans (card_union_le _ _)
  simp only [mem_symmDiff, mem_union] at he ⊢
  tauto

theorem symm_card {G H : KGraph k V} {e : Finset V} (he : e ∈ symmDiff G.edges H.edges) : e.card = k := by
  rcases mem_symmDiff.1 he with h | h
  · exact G.card_eq e h.1
  · exact H.card_eq e h.1

theorem sum_dz (G H : KGraph k V) : ∑ z, dz G H z = k * dist G H := by
  unfold dz dist
  simp_rw [card_filter]
  rw [sum_comm]
  rw [sum_congr rfl fun e he => show _ = k by
    rw [← card_filter, filter_mem_eq_inter, univ_inter, symm_card he], sum_const, smul_eq_mul, mul_comm]

/-- The number of `(r + 2)`-sets that contain two given vertices. -/
theorem card_through_two (r : ℕ) {y z : V} (hyz : y ≠ z) :
    (((univ : Finset V).powersetCard (r + 2)).filter fun e => y ∈ e ∧ z ∈ e).card ≤ Fintype.card V ^ r := by
  calc _ ≤ (((univ : Finset V).powersetCard r).image fun S => insert y (insert z S)).card := by
        refine card_le_card fun e he => ?_
        obtain ⟨h1, h2, h3⟩ := mem_filter.1 he
        have h1 := (mem_powersetCard.1 h1).2
        have h4 : z ∈ e.erase y := mem_erase.2 ⟨hyz.symm, h3⟩
        refine mem_image.2 ⟨(e.erase y).erase z, mem_powersetCard.2 ⟨subset_univ _, ?_⟩, by rw [insert_erase h4, insert_erase h2]⟩
        rw [card_erase_of_mem h4, card_erase_of_mem h2, h1]; rfl
    _ ≤ _ := card_image_le
    _ ≤ _ := by rw [card_powersetCard, card_univ]; exact Nat.choose_le_pow _ _

/-- Moving other vertices changes few edges through `z`. -/
theorem dz_odd_le (hk : 2 ≤ k) {A A' : Finset V} {z : V} (hz : z ∉ symmDiff A A') :
    dz (odd k A) (odd k A') z ≤ (symmDiff A A').card * Fintype.card V ^ (k - 2) := by
  unfold dz
  calc _ ≤ ((symmDiff A A').biUnion fun y => ((univ : Finset V).powersetCard (k - 2 + 2)).filter fun e => y ∈ e ∧ z ∈ e).card := by
        refine card_le_card fun e he => ?_
        obtain ⟨h1, h2⟩ := mem_filter.1 he
        have hc := symm_card h1
        by_contra hcon
        have hy : ∀ y ∈ e, y ∈ A ↔ y ∈ A' := by
          intro y hye
          by_contra hne
          refine hcon (mem_biUnion.2 ⟨y, mem_symmDiff.2 (by tauto), mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, by omega⟩, hye, h2⟩⟩)
        have ht : typ A e = typ A' e := by
          unfold typ; congr 1; ext y; simp only [mem_sdiff]
          constructor
          · rintro ⟨a, b⟩; exact ⟨a, fun h => b ((hy y a).2 h)⟩
          · rintro ⟨a, b⟩; exact ⟨a, fun h => b ((hy y a).1 h)⟩
        rcases mem_symmDiff.1 h1 with ⟨a, b⟩ | ⟨a, b⟩
        · exact b (mem_odd.2 (ht ▸ mem_odd.1 a))
        · exact b (mem_odd.2 (ht ▸ mem_odd.1 a))
    _ ≤ ∑ _y ∈ symmDiff A A', Fintype.card V ^ (k - 2) :=
        card_biUnion_le.trans (sum_le_sum fun y hy => card_through_two (k - 2) fun h => hz (h ▸ hy))
    _ = _ := by rw [sum_const, smul_eq_mul]

theorem insert_mem_symm (hk : 2 ≤ k) {A A' S : Finset V} {y : V} (hy : y ∈ symmDiff A A') (hS : S ⊆ A ∩ A') (hSc : S.card + 1 = k) :
    insert y S ∈ symmDiff (odd k A).edges (odd k A').edges := by
  have hyS : y ∉ S := fun h => by
    have := mem_inter.1 (hS h)
    rcases mem_symmDiff.1 hy with h' | h' <;> tauto
  have hc : (insert y S).card = k := by rw [card_insert_of_notMem hyS, hSc]
  have h1 : typ A S = 0 := typ_eq_zero.2 (hS.trans inter_subset_left)
  have h2 : typ A' S = 0 := typ_eq_zero.2 (hS.trans inter_subset_right)
  rcases mem_symmDiff.1 hy with ⟨a, b⟩ | ⟨a, b⟩
  · refine mem_symmDiff.2 (Or.inr ⟨mem_odd.2 ⟨hc, ?_, ?_⟩, fun h => ?_⟩)
    · rw [typ_insert_notMem b hyS, h2]; decide
    · rw [typ_insert_notMem b hyS, h2]; omega
    · have := (mem_odd.1 h).2.1
      rw [typ_insert_mem a, h1] at this
      exact absurd this (by decide)
  · refine mem_symmDiff.2 (Or.inl ⟨mem_odd.2 ⟨hc, ?_, ?_⟩, fun h => ?_⟩)
    · rw [typ_insert_notMem b hyS, h1]; decide
    · rw [typ_insert_notMem b hyS, h1]; omega
    · have := (mem_odd.1 h).2.1
      rw [typ_insert_mem a, h2] at this
      exact absurd this (by decide)

/-- The two ideal links of a vertex are far apart. -/
theorem le_dz_odd (hk : 2 ≤ k) {A A' : Finset V} {y : V} (hy : y ∈ symmDiff A A') :
    (A ∩ A').card.choose (k - 1) ≤ dz (odd k A) (odd k A') y := by
  rw [← card_powersetCard]
  refine card_le_card_of_injOn (insert y) (fun S hS => ?_) fun S hS S' hS' h => ?_
  · obtain ⟨h1, h2⟩ := mem_powersetCard.1 hS
    exact mem_filter.2 ⟨insert_mem_symm hk hy h1 (by omega), mem_insert_self _ _⟩
  · have hn : ∀ S ∈ (A ∩ A').powersetCard (k - 1), y ∉ S := fun S hS h => by
      have := mem_inter.1 ((mem_powersetCard.1 hS).1 h)
      rcases mem_symmDiff.1 hy with h' | h' <;> tauto
    rw [← erase_insert (hn S hS), ← erase_insert (hn S' hS')]
    exact congrArg (fun T => T.erase y) h

/-- Lemma 4.6. -/
theorem two_parts (hk : 2 ≤ k) (A A' : Finset V) :
    (symmDiff A A').card * (A ∩ A').card.choose (k - 1) ≤ dist (odd k A) (odd k A') := by
  rw [← card_powersetCard, ← card_product]
  refine card_le_card_of_injOn (fun x => insert x.1 x.2) (fun x hx => ?_) fun x hx x' hx' h => ?_
  · obtain ⟨h1, h2⟩ := mem_product.1 hx
    obtain ⟨h2, h3⟩ := mem_powersetCard.1 h2
    exact insert_mem_symm hk h1 h2 (by omega)
  · have hn : ∀ x ∈ symmDiff A A' ×ˢ (A ∩ A').powersetCard (k - 1), ∀ y ∈ symmDiff A A', y ∉ x.2 := fun x hx y hy h => by
      have := mem_inter.1 ((mem_powersetCard.1 (mem_product.1 hx).2).1 h)
      rcases mem_symmDiff.1 hy with h' | h' <;> tauto
    have h1 := (mem_product.1 hx).1
    have h1' := (mem_product.1 hx').1
    have h : insert x.1 x.2 = insert x'.1 x'.2 := h
    have e : x.1 = x'.1 := by
      have : x.1 ∈ insert x'.1 x'.2 := h ▸ mem_insert_self _ _
      exact (mem_insert.1 this).resolve_right (hn x' hx' _ h1)
    refine Prod.ext e ?_
    rw [← erase_insert (hn x hx _ h1), ← erase_insert (hn x' hx' _ h1'), h, e]

/-! ## The copies of a vertex -/

variable {m : ℕ}

/-- The partition of `V` that is seen by the `i`-th copy of `z`. -/
def part (A' : Finset (V ⊕ Fin m)) (z : V) (i : Fin m) : Finset V := univ.filter fun v => emb z i v ∈ A'

theorem image_mem_symm (G : KGraph k V) (z : V) (A' : Finset (V ⊕ Fin m)) (i : Fin m) {e : Finset V}
    (he : e ∈ symmDiff G.edges (odd k (part A' z i)).edges) :
    e.image (emb z i) ∈ symmDiff (G.pull (cl z m)).edges (odd k A').edges := by
  have hc := symm_card he
  have hc' : (e.image (emb z i)).card = k := by rw [card_image_of_injective _ (emb_inj z i), hc]
  have h1 : e.image (emb z i) ∈ (G.pull (cl z m)).edges ↔ e ∈ G.edges := by
    simp only [KGraph.pull, mem_filter, mem_powersetCard, subset_univ, true_and, hc', image_cl_emb]
  have ht : typ A' (e.image (emb z i)) = typ (part A' z i) e := by
    unfold typ
    rw [← card_image_of_injective (e \ part A' z i) (emb_inj z i)]
    congr 1
    ext w
    simp only [mem_sdiff, mem_image, part, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, h⟩; exact ⟨v, ⟨hv, h⟩, rfl⟩
    · rintro ⟨v, ⟨hv, h⟩, rfl⟩; exact ⟨⟨v, hv, rfl⟩, h⟩
  have h2 : e.image (emb z i) ∈ (odd k A').edges ↔ e ∈ (odd k (part A' z i)).edges := by
    rw [mem_odd, mem_odd, hc', hc, ht]
  rw [mem_symmDiff, h1, h2, ← mem_symmDiff]
  exact he

theorem dist_part_le (G : KGraph k V) (z : V) (A' : Finset (V ⊕ Fin m)) (i : Fin m) :
    dist G (odd k (part A' z i)) ≤ dist (G.pull (cl z m)) (odd k A') :=
  card_le_card_of_injOn (fun e => e.image (emb z i)) (fun _ he => image_mem_symm G z A' i he)
    fun _ _ _ _ h => image_injective (emb_inj z i) h

theorem sum_dz_part_le (G : KGraph k V) (z : V) (A' : Finset (V ⊕ Fin m)) :
    ∑ i, dz G (odd k (part A' z i)) z ≤ dist (G.pull (cl z m)) (odd k A') := by
  unfold dz
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun x => x.2.image (emb z x.1)) (fun x hx => ?_) fun x hx x' hx' h => ?_
  · exact image_mem_symm G z A' x.1 (mem_filter.1 (mem_sigma.1 hx).2).1
  · obtain ⟨i, e⟩ := x
    obtain ⟨j, e'⟩ := x'
    have h : e.image (emb z i) = e'.image (emb z j) := h
    have hz : z ∈ e := (mem_filter.1 (mem_sigma.1 hx).2).2
    have h1 : Sum.inr i ∈ e'.image (emb z j) := h ▸ mem_image.2 ⟨z, hz, by simp [emb]⟩
    have hij : i = j := by
      obtain ⟨v, -, hv⟩ := mem_image.1 h1
      unfold emb at hv
      split_ifs at hv
      exact (Sum.inr_injective hv).symm
    subst hij
    rw [image_injective (emb_inj z i) h]

theorem card_part_ge (A' : Finset (V ⊕ Fin m)) (z : V) (i : Fin m) : A'.card ≤ (part A' z i).card + 1 + m := by
  have h : A' ⊆ ((part A' z i).image Sum.inl ∪ {Sum.inl z}) ∪ univ.image Sum.inr := by
    rintro (v | j) hv
    · refine mem_union_left _ (mem_union.2 ?_)
      by_cases hvz : v = z
      · right; rw [hvz]; exact mem_singleton_self _
      · left; exact mem_image.2 ⟨v, mem_filter.2 ⟨mem_univ _, by unfold emb; rw [if_neg hvz]; exact hv⟩, rfl⟩
    · exact mem_union_right _ (mem_image.2 ⟨j, mem_univ _, rfl⟩)
  refine (card_le_card h).trans ((card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add card_image_le ?_)) ?_))
  · rw [card_singleton]
  · exact card_image_le.trans_eq (by rw [card_univ, Fintype.card_fin])

end Powers.Stab
