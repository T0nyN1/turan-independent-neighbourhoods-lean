import Powers.Stab.Arith

/-! # The number of wrong and of missing edges in terms of the losses

`B` is the complement of `A`. The bounds do not depend on the parity of `k`: the edges inside `B` meet the small set `Z` of part (e) of the main
inequality, for even `k` as well, so step (5) of the paper is not needed. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Powers.Stab

open Finset

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Types -/

theorem typ_erase_mem {A e : Finset V} {v : V} (hv : v ∈ A) : typ A (e.erase v) = typ A e := by
  unfold typ
  congr 1
  ext x
  simp only [mem_sdiff, mem_erase]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨fun h => h2 (h ▸ hv), h1⟩, h2⟩

theorem typ_erase_notMem {A e : Finset V} {v : V} (hv : v ∉ A) (hve : v ∈ e) : typ A (e.erase v) + 1 = typ A e := by
  unfold typ
  have : e.erase v \ A = (e \ A).erase v := by
    ext x; simp only [mem_sdiff, mem_erase]; tauto
  rw [this, card_erase_add_one (mem_sdiff.2 ⟨hve, hv⟩)]

theorem typ_insert_mem {A T : Finset V} {v : V} (hv : v ∈ A) : typ A (insert v T) = typ A T := by
  unfold typ; rw [insert_sdiff_of_mem _ hv]

theorem typ_insert_notMem {A T : Finset V} {v : V} (hv : v ∉ A) (hvT : v ∉ T) : typ A (insert v T) = typ A T + 1 := by
  unfold typ; rw [insert_sdiff_of_notMem _ hv, card_insert_of_notMem (fun h => hvT (mem_sdiff.1 h).1)]

theorem typ_le (A T : Finset V) : typ A T ≤ T.card := card_le_card sdiff_subset

theorem typ_eq_zero {A T : Finset V} : typ A T = 0 ↔ T ⊆ A := by
  unfold typ; rw [card_eq_zero, sdiff_eq_empty_iff_subset]

theorem typ_eq_card {A T : Finset V} : typ A T = T.card ↔ T ⊆ univ \ A := by
  unfold typ
  constructor
  · intro h x hx
    have := eq_of_subset_of_card_le (sdiff_subset (s := T) (t := A)) h.ge
    rw [← this] at hx
    exact mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hx).2⟩
  · intro h
    congr 1
    exact sdiff_eq_self_iff_disjoint.2 (disjoint_left.2 fun x hx hxA => (mem_sdiff.1 (h hx)).2 hxA)

theorem mem_odd {A e : Finset V} : e ∈ (odd k A).edges ↔ e.card = k ∧ Odd (typ A e) ∧ typ A e < k := by
  simp [odd, typ, mem_powersetCard]

theorem card_pred {T : Finset V} (hk : 1 ≤ k) (hT : T ∈ (univ : Finset V).powersetCard (k - 1)) : T.card + 1 = k := by
  have := (mem_powersetCard.1 hT).2; omega

/-- The number of `(r + 1)`-sets that contain a vertex. -/
theorem card_through (r : ℕ) (z : V) :
    (((univ : Finset V).powersetCard (r + 1)).filter fun e => z ∈ e).card ≤ Fintype.card V ^ r := by
  calc _ ≤ (((univ : Finset V).powersetCard r).image (insert z)).card := by
        refine card_le_card fun e he => ?_
        obtain ⟨h1, h2⟩ := mem_filter.1 he
        have h1 := (mem_powersetCard.1 h1).2
        refine mem_image.2 ⟨e.erase z, mem_powersetCard.2 ⟨subset_univ _, ?_⟩, insert_erase h2⟩
        rw [card_erase_of_mem h2, h1]; rfl
    _ ≤ _ := card_image_le
    _ ≤ _ := by rw [card_powersetCard, card_univ]; exact Nat.choose_le_pow _ _

/-- The number of `(r + 1)`-sets that meet a set. -/
theorem card_meet (r : ℕ) (Z : Finset V) :
    (((univ : Finset V).powersetCard (r + 1)).filter fun e => (e ∩ Z).Nonempty).card ≤ Z.card * Fintype.card V ^ r := by
  calc _ ≤ (Z.biUnion fun z => ((univ : Finset V).powersetCard (r + 1)).filter fun e => z ∈ e).card := by
        refine card_le_card fun e he => ?_
        obtain ⟨h1, z, hz⟩ := mem_filter.1 he
        exact mem_biUnion.2 ⟨z, (mem_inter.1 hz).2, mem_filter.2 ⟨h1, (mem_inter.1 hz).1⟩⟩
    _ ≤ ∑ _z ∈ Z, Fintype.card V ^ r := card_biUnion_le.trans (sum_le_sum fun z _ => card_through r z)
    _ = _ := by rw [sum_const, smul_eq_mul]

/-! ## The partition given by a largest neighbourhood -/

variable {G : KGraph k V} {A : Finset V}

theorem setup_indepA (h : Setup G A) {e : Finset V} (he : e ∈ G.edges) : ¬ e ⊆ A := by
  obtain ⟨T, hT, rfl⟩ := h.nbhd
  exact h.indep T hT e he

theorem setup_disj (h : Setup G A) {T : Finset V} (hT : T.card + 1 = k) (hTA : T ⊆ A) : Disjoint (G.nbhd T) A := by
  obtain ⟨T₀, hT₀, rfl⟩ := h.nbhd
  exact nbhd_disjoint h.indep hT₀ hT hTA

theorem setup_le_target (h : Setup G A) (hk : 2 ≤ k) {T : Finset V} (hT : T.card + 1 = k) (ht : typ A T = 0 ∨ Odd (typ A T)) :
    (G.nbhd T).card ≤ target k A T := by
  unfold target
  rcases ht with ht | ht
  · rw [ht, if_neg (by decide), if_pos (by omega)]
    refine card_le_card fun x hx => mem_sdiff.2 ⟨mem_univ _, fun hA => ?_⟩
    exact disjoint_left.1 (setup_disj h hT (typ_eq_zero.1 ht)) hx hA
  · rw [if_pos ht]; exact h.max T hT

theorem loss_nonneg (h : Setup G A) (hk : 2 ≤ k) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ loss G A p := by
  refine sum_nonneg fun T hT => sub_nonneg.2 ?_
  obtain ⟨hT, ht⟩ := mem_filter.1 hT
  refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hp
  exact_mod_cast setup_le_target h hk (card_pred (by omega) hT) ht

theorem deficit_nonneg (G : KGraph k V) (A : Finset V) (p : ℝ) : 0 ≤ deficit G A p :=
  sum_nonneg fun _ _ => le_max_left _ _

/-- The sum of `d_A` over the sets with an even positive number of vertices in `B`. -/
def evenA (G : KGraph k V) (A : Finset V) : ℕ :=
  ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter (fun T => 2 ≤ typ A T ∧ Even (typ A T)), (G.nbhd T ∩ A).card

/-! ## Wrong edges -/

/-- Edges with an even number of vertices in `B` and at least one vertex in `A`. -/
theorem card_even_le (h : Setup G A) (hk : 1 ≤ k) :
    ((G.edges.filter fun e => Even (typ A e) ∧ (e ∩ A).Nonempty).card : ℝ) ≤ evenA G A := by
  have key := sum_nbhd G hk fun T v => if (2 ≤ typ A T ∧ Even (typ A T)) ∧ v ∈ A then (1 : ℝ) else 0
  have e1 : (evenA G A : ℝ) = ∑ T ∈ (univ : Finset V).powersetCard (k - 1), ∑ v ∈ G.nbhd T,
      if (2 ≤ typ A T ∧ Even (typ A T)) ∧ v ∈ A then (1 : ℝ) else 0 := by
    unfold evenA
    push_cast
    rw [sum_filter]
    refine sum_congr rfl fun T _ => ?_
    split_ifs with hT
    · simp only [hT, true_and, and_self]
      rw [sum_boole, filter_mem_eq_inter]
    · simp [hT]
  rw [e1, key, card_filter]
  push_cast
  refine sum_le_sum fun e he => ?_
  have h0 : ∀ v ∈ e, (0 : ℝ) ≤ if (2 ≤ typ A (e.erase v) ∧ Even (typ A (e.erase v))) ∧ v ∈ A then (1 : ℝ) else 0 :=
    fun v _ => by split_ifs <;> norm_num
  split_ifs with hc
  · obtain ⟨hev, v, hv⟩ := hc
    obtain ⟨hve, hvA⟩ := mem_inter.1 hv
    refine le_trans ?_ (single_le_sum h0 hve)
    have ht : typ A e ≠ 0 := fun h0 => setup_indepA h he (typ_eq_zero.1 h0)
    have h2 : 2 ≤ typ A e := by obtain ⟨r, hr⟩ := hev; omega
    rw [typ_erase_mem hvA, if_pos ⟨⟨h2, hev⟩, hvA⟩]
  · exact sum_nonneg h0

/-- Edges inside `B`. -/
theorem card_inside_le (hk : 1 ≤ k) {Z : Finset V} (hZ : ∀ e ∈ G.edges, e ⊆ univ \ A → (e ∩ Z).Nonempty) :
    (G.edges.filter fun e => e ⊆ univ \ A).card ≤ Z.card * Fintype.card V ^ (k - 1) := by
  refine le_trans (card_le_card fun e he => ?_) (card_meet (k - 1) Z)
  obtain ⟨h1, h2⟩ := mem_filter.1 he
  exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, by rw [G.card_eq e h1]; omega⟩, hZ e h1 h2⟩

/-! ## Missing edges -/

/-- The edges of `H` that are not edges of `G`. -/
def missGraph (G H : KGraph k V) : KGraph k V where
  edges := H.edges \ G.edges
  card_eq := fun e he => H.card_eq e (mem_sdiff.1 he).1

theorem nbhd_missGraph (G H : KGraph k V) (T : Finset V) : (missGraph G H).nbhd T = H.nbhd T \ G.nbhd T := by
  ext v; simp [mem_nbhd, missGraph]

theorem card_missing_le (h : Setup G A) (hk : 2 ≤ k) {p : ℝ} (hp : 1 ≤ p) :
    (((odd k A).edges \ G.edges).card : ℝ) * ((univ \ A).card : ℝ) ^ (p - 1) ≤
      loss G A p + deficit G A p + evenA G A * ((univ \ A).card : ℝ) ^ (p - 1) := by
  set b : ℝ := (((univ \ A).card : ℕ) : ℝ) with hb
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  have key := sum_nbhd (missGraph G (odd k A)) (by omega) fun _ v => if v ∉ A then (1 : ℝ) else 0
  have h1 : (((odd k A).edges \ G.edges).card : ℝ) ≤ ∑ e ∈ (missGraph G (odd k A)).edges, ∑ v ∈ e, if v ∉ A then (1 : ℝ) else 0 := by
    rw [card_eq_sum_ones]
    push_cast
    refine sum_le_sum fun e he => ?_
    obtain ⟨-, ho, -⟩ := mem_odd.1 (mem_sdiff.1 he).1
    have : 0 < typ A e := ho.pos
    obtain ⟨v, hv⟩ := card_pos.1 this
    obtain ⟨hve, hvA⟩ := mem_sdiff.1 hv
    refine le_trans ?_ (single_le_sum (fun v _ => by split_ifs <;> norm_num) hve)
    rw [if_pos hvA]
  rw [← key] at h1
  refine (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hb0 _)).trans ?_
  unfold loss deficit evenA
  push_cast
  rw [sum_filter, sum_filter, sum_filter, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun T hT => ?_
  have hT' := card_pred (by omega) hT
  have hlt := setup_le_target h hk hT'
  have hl : (typ A T = 0 ∨ Odd (typ A T)) → 0 ≤ (target k A T : ℝ) ^ p - ((G.nbhd T).card : ℝ) ^ p := fun ht =>
    sub_nonneg.2 (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hlt ht) (by linarith))
  rw [nbhd_missGraph, sum_boole, nbhd_odd A hT']
  -- the number of missing vertices in `B`
  have hcard : ((((univ \ A) \ G.nbhd T).card : ℕ) : ℝ) = b - (G.nbhd T).card + (G.nbhd T ∩ A).card := by
    have e1 := card_sdiff_add_card_inter (univ \ A) (G.nbhd T)
    have e2 := card_sdiff_add_card_inter (G.nbhd T) A
    have e3 : (univ \ A) ∩ G.nbhd T = G.nbhd T \ A := by ext x; simp [and_comm]
    rw [e3] at e1
    have e1' : ((((univ \ A) \ G.nbhd T).card : ℕ) : ℝ) + ((G.nbhd T \ A).card : ℝ) = b := by rw [hb]; exact_mod_cast e1
    have e2' : ((G.nbhd T \ A).card : ℝ) + ((G.nbhd T ∩ A).card : ℝ) = (G.nbhd T).card := by exact_mod_cast e2
    linarith
  by_cases ho : Odd (typ A T)
  · -- nothing is counted
    have hz : (((if Odd (typ A T) then A \ T else if typ A T + 1 < k then (univ \ A) \ T else ∅) \ G.nbhd T).filter fun v => v ∉ A) = ∅ := by
      rw [if_pos ho]
      exact filter_eq_empty_iff.2 fun v hv => not_not.2 (mem_sdiff.1 (mem_sdiff.1 hv).1).1
    rw [hz, if_pos (Or.inr ho), if_neg (fun h => (Nat.not_even_iff_odd.2 ho) h.2), if_neg (fun h => (Nat.not_even_iff_odd.2 ho) h.2)]
    simpa using hl (Or.inr ho)
  have hev : Even (typ A T) := Nat.not_odd_iff_even.1 ho
  rw [if_neg ho]
  by_cases hlast : typ A T + 1 < k
  · rw [if_pos hlast]
    have hsub : ((((((univ \ A) \ T) \ G.nbhd T).filter fun v => v ∉ A).card : ℕ) : ℝ) ≤ b - (G.nbhd T).card + (G.nbhd T ∩ A).card := by
      rw [← hcard]
      exact_mod_cast card_le_card fun v hv => by
        obtain ⟨h1, -⟩ := mem_filter.1 hv
        obtain ⟨h1, h2⟩ := mem_sdiff.1 h1
        exact mem_sdiff.2 ⟨(mem_sdiff.1 h1).1, h2⟩
    have htar : target k A T = (univ \ A).card := by unfold target; rw [if_neg ho, if_pos hlast]
    have hbp : 0 ≤ b ^ (p - 1) := Real.rpow_nonneg hb0 _
    have hmain : (b - (G.nbhd T).card) * b ^ (p - 1) ≤ max 0 (b ^ p - ((G.nbhd T).card : ℝ) ^ p) := by
      rcases le_total ((G.nbhd T).card : ℝ) b with hle | hle
      · refine le_trans ?_ (le_max_right _ _)
        rw [mul_comm]; exact rpow_sub_ge (Nat.cast_nonneg _) hle hp
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hbp) (le_max_left _ _)
    refine (mul_le_mul_of_nonneg_right hsub hbp).trans ?_
    rw [htar, ← hb]
    by_cases h0 : typ A T = 0
    · have hdis := setup_disj h hT' (typ_eq_zero.1 h0)
      rw [disjoint_iff_inter_eq_empty.1 hdis, card_empty, Nat.cast_zero, add_zero, if_pos (Or.inl h0),
        if_neg (by omega), if_neg (by omega)]
      have := hl (Or.inl h0)
      rw [htar, ← hb] at this
      rw [max_eq_right this] at hmain
      linarith
    · have h2 : 2 ≤ typ A T := by obtain ⟨r, hr⟩ := hev; omega
      rw [if_neg (by tauto), if_pos ⟨h2, hev⟩, if_pos ⟨h2, hev⟩, add_mul]
      linarith
  · rw [if_neg hlast, empty_sdiff, filter_empty, card_empty, Nat.cast_zero, zero_mul]
    have hbp : 0 ≤ b ^ (p - 1) := Real.rpow_nonneg hb0 _
    have i1 : 0 ≤ if typ A T = 0 ∨ Odd (typ A T) then (target k A T : ℝ) ^ p - ((G.nbhd T).card : ℝ) ^ p else 0 := by
      split_ifs with hh
      · exact hl hh
      · exact le_rfl
    have i2 : 0 ≤ if 2 ≤ typ A T ∧ Even (typ A T) then max 0 ((target k A T : ℝ) ^ p - ((G.nbhd T).card : ℝ) ^ p) else 0 := by
      split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    have i3 : 0 ≤ (if 2 ≤ typ A T ∧ Even (typ A T) then ((G.nbhd T ∩ A).card : ℝ) else 0) * b ^ (p - 1) := by
      refine mul_nonneg ?_ hbp
      split_ifs
      · exact Nat.cast_nonneg _
      · exact le_rfl
    linarith

/-- All edges in which `G` and the odd `k`-graph differ. -/
theorem dist_le (h : Setup G A) (hk : 2 ≤ k) {p : ℝ} (hp : 1 ≤ p) (hB : (univ \ A).Nonempty) {Z : Finset V}
    (hZ : ∀ e ∈ G.edges, e ⊆ univ \ A → (e ∩ Z).Nonempty) :
    (dist G (odd k A) : ℝ) ≤ 2 * evenA G A + Z.card * (Fintype.card V : ℝ) ^ (k - 1) +
      (loss G A p + deficit G A p) / ((univ \ A).card : ℝ) ^ (p - 1) := by
  have hb : (0 : ℝ) < ((univ \ A).card : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos (by exact_mod_cast hB.card_pos) _
  have h1 := card_even_le h (by omega)
  have h2 : (((G.edges.filter fun e => e ⊆ univ \ A).card : ℕ) : ℝ) ≤ Z.card * (Fintype.card V : ℝ) ^ (k - 1) := by
    exact_mod_cast card_inside_le (by omega) hZ
  have h3 := card_missing_le h hk hp
  have h3' : (((odd k A).edges \ G.edges).card : ℝ) ≤ (loss G A p + deficit G A p) / ((univ \ A).card : ℝ) ^ (p - 1) + evenA G A := by
    rw [div_add' _ _ _ hb.ne', le_div_iff₀ hb]; exact h3
  have h4 : dist G (odd k A) ≤ (G.edges.filter fun e => Even (typ A e) ∧ (e ∩ A).Nonempty).card +
      (G.edges.filter fun e => e ⊆ univ \ A).card + ((odd k A).edges \ G.edges).card := by
    unfold dist
    refine (card_le_card ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    intro e he
    rcases mem_symmDiff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine mem_union_left _ (mem_union.2 ?_)
      by_cases hs : e ⊆ univ \ A
      · exact Or.inr (mem_filter.2 ⟨h1, hs⟩)
      · left
        have hne : (e ∩ A).Nonempty := by
          obtain ⟨x, hx, hx'⟩ := not_subset.1 hs
          exact ⟨x, mem_inter.2 ⟨hx, by simpa using hx'⟩⟩
        refine mem_filter.2 ⟨h1, ?_, hne⟩
        by_contra ho
        refine h2 (mem_odd.2 ⟨G.card_eq e h1, Nat.not_even_iff_odd.1 ho, ?_⟩)
        have hle := typ_le A e
        rw [G.card_eq e h1] at hle
        refine lt_of_le_of_ne hle fun heq => hs (typ_eq_card.1 ?_)
        rw [heq, G.card_eq e h1]
    · exact mem_union_right _ (mem_sdiff.2 ⟨h1, h2⟩)
  have h4' : (dist G (odd k A) : ℝ) ≤ ((G.edges.filter fun e => Even (typ A e) ∧ (e ∩ A).Nonempty).card : ℝ) +
      ((G.edges.filter fun e => e ⊆ univ \ A).card : ℝ) + (((odd k A).edges \ G.edges).card : ℝ) := by exact_mod_cast h4
  linarith

end Powers.Stab
