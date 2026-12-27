import Powers.Defs

/-!
# Common lemmas: disjoint neighbourhoods, pulling back along a map, odd k-graphs, double counting, the function F
-/

namespace Powers

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {k : ℕ} {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- `|T ∩ B|` for `B = V \ A`. -/
def typ (A T : Finset V) : ℕ := (T \ A).card

/-- The `k`-graph on `W` whose edges are the `k`-sets that `f` maps to edges. With a suitable `f` this is deletion of vertices, cloning,
blowing up, replacing a vertex by a clone of another one, or renaming. -/
def KGraph.pull (G : KGraph k V) (f : W → V) : KGraph k W where
  edges := ((univ : Finset W).powersetCard k).filter fun E => E.image f ∈ G.edges
  card_eq := fun _ he => (mem_powersetCard.1 (mem_filter.1 he).1).2

/-- The number of edges with `i` vertices outside `A`. -/
def KGraph.ne (G : KGraph k V) (A : Finset V) (i : ℕ) : ℕ := (G.edges.filter fun e => typ A e = i).card

/-! ## Neighbourhoods -/

theorem mem_nbhd {G : KGraph k V} {T : Finset V} {v : V} : v ∈ G.nbhd T ↔ insert v T ∈ G.edges := by
  simp [KGraph.nbhd]

theorem notMem_of_mem_nbhd {G : KGraph k V} {T : Finset V} (hT : T.card + 1 = k) {v : V} (hv : v ∈ G.nbhd T) : v ∉ T := by
  intro h
  have h1 := G.card_eq _ (mem_nbhd.1 hv)
  rw [insert_eq_of_mem h] at h1
  omega

theorem nbhd_disjoint {G : KGraph k V} (hG : G.IndepNbhds) {T T' : Finset V} (hT : T.card + 1 = k) (hT' : T'.card + 1 = k)
    (h : T' ⊆ G.nbhd T) : Disjoint (G.nbhd T') (G.nbhd T) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  exact hG T hT _ (mem_nbhd.1 h1) (insert_subset h2 h)

omit [Fintype V] [DecidableEq W] in
theorem Base.mem_pull {G : KGraph k V} {f : W → V} {E : Finset W} : E ∈ (G.pull f).edges ↔ E.card = k ∧ E.image f ∈ G.edges := by
  simp [KGraph.pull, mem_powersetCard]

theorem pull_indep {G : KGraph k V} (hG : G.IndepNbhds) (f : W → V) : (G.pull f).IndepNbhds := by
  intro T hT e he hsub
  have hcard := (Base.mem_pull.1 he).1
  have hne : e.Nonempty := by
    rw [← card_pos]; omega
  have key : ∀ w ∈ e, f w ∈ G.nbhd (T.image f) := by
    intro w hw
    have h1 := (Base.mem_pull.1 (mem_nbhd.1 (hsub hw))).2
    rw [image_insert] at h1
    exact mem_nbhd.2 h1
  have hT' : (T.image f).card + 1 = k := by
    obtain ⟨w, hw⟩ := hne
    have h1 := G.card_eq _ (mem_nbhd.1 (key w hw))
    have h2 := card_insert_le (f w) (T.image f)
    have h3 : (T.image f).card ≤ T.card := card_image_le
    omega
  exact hG _ hT' _ (Base.mem_pull.1 he).2 (image_subset_iff.2 key)

/-- The neighbourhood of `T` in a pulled back `k`-graph. -/
theorem nbhd_pull (G : KGraph k V) (f : W → V) {T : Finset W} (hT : T.card + 1 = k) (hf : (T.image f).card = T.card) :
    (G.pull f).nbhd T = univ.filter fun w => f w ∈ G.nbhd (T.image f) := by
  ext w
  simp only [mem_nbhd, Base.mem_pull, mem_filter, mem_univ, true_and, image_insert]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have h1 : f w ∉ T.image f := notMem_of_mem_nbhd (by omega) (mem_nbhd.2 h)
  rw [card_insert_of_notMem (fun h2 => h1 (mem_image_of_mem f h2)), hT]

theorem nbhd_pull_empty (G : KGraph k V) (f : W → V) {T : Finset W} (hT : T.card + 1 = k) (hf : (T.image f).card < T.card) :
    (G.pull f).nbhd T = ∅ := by
  ext w
  simp only [mem_nbhd, Base.mem_pull, image_insert, notMem_empty, iff_false, not_and]
  intro _ h
  have h1 := G.card_eq _ h
  have h2 := card_insert_le (f w) (T.image f)
  omega

omit [Fintype V] [DecidableEq W] in
theorem Base.mem_pull_equiv {G : KGraph k V} {e : W ≃ V} {E : Finset W} : E ∈ (G.pull e).edges ↔ E.map e.toEmbedding ∈ G.edges := by
  rw [Base.mem_pull, map_eq_image]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [← G.card_eq _ h]
  exact (card_image_of_injective _ e.injective).symm

theorem Base.edges_pull_equiv_map (G : KGraph k V) (e : W ≃ V) :
    (G.pull e).edges.map (Finset.mapEmbedding e.toEmbedding).toEmbedding = G.edges := by
  ext E
  simp only [Finset.mem_map, Base.mem_pull_equiv, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
  constructor
  · rintro ⟨E', h, rfl⟩; exact h
  · intro h
    refine ⟨E.map e.symm.toEmbedding, ?_, ?_⟩
    · convert h using 1; ext x; simp
    · ext x; simp

theorem S_pull_equiv (G : KGraph k V) (e : W ≃ V) (p : ℝ) : (G.pull e).S p = G.S p := by
  unfold KGraph.S
  refine sum_bij' (fun T _ => T.map e.toEmbedding) (fun T _ => T.map e.symm.toEmbedding) ?_ ?_ ?_ ?_ ?_
  · intro T hT; simpa [mem_powersetCard] using hT
  · intro T hT; simpa [mem_powersetCard] using hT
  · intro T _; ext x; simp
  · intro T _; ext x; simp
  · intro T _
    congr 2
    refine card_bij (fun v _ => e v) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro v hv
      rw [mem_nbhd, Base.mem_pull_equiv, map_insert] at hv
      exact mem_nbhd.2 hv
    · intro v hv
      refine ⟨e.symm v, ?_, by simp⟩
      rw [mem_nbhd, Base.mem_pull_equiv, map_insert]
      simpa using mem_nbhd.1 hv

theorem edges_pull_equiv (G : KGraph k V) (e : W ≃ V) : (G.pull e).edges.card = G.edges.card := by
  conv_rhs => rw [← Base.edges_pull_equiv_map G e, card_map]

theorem dist_pull_equiv (G H : KGraph k V) (e : W ≃ V) : dist (G.pull e) (H.pull e) = dist G H := by
  unfold dist
  conv_rhs => rw [← Base.edges_pull_equiv_map G e, ← Base.edges_pull_equiv_map H e, map_eq_image, map_eq_image,
    ← image_symmDiff _ _ (Finset.mapEmbedding e.toEmbedding).toEmbedding.injective, card_image_of_injective _ (Finset.mapEmbedding e.toEmbedding).toEmbedding.injective]

theorem Base.mem_odd {A E : Finset V} : E ∈ (odd k A).edges ↔ E.card = k ∧ Odd (typ A E) ∧ typ A E < k := by
  simp [odd, typ, mem_powersetCard]

theorem odd_pull_equiv (A : Finset V) (e : W ≃ V) : (odd k A).pull e = odd k (A.map e.symm.toEmbedding) := by
  apply KGraph.ext
  ext E
  rw [Base.mem_pull_equiv, Base.mem_odd, Base.mem_odd]
  have h : typ A (E.map e.toEmbedding) = typ (A.map e.symm.toEmbedding) E := by
    unfold typ
    rw [← card_map e.toEmbedding (s := E \ _)]
    congr 1
    ext x; simp
  rw [h, card_map]

theorem Base.card_fiber_image (m : ℕ) (T' : Finset V) :
    (((univ : Finset (V × Fin m)).powersetCard T'.card).filter fun T => T.image Prod.fst = T').card = m ^ T'.card := by
  have h : (Fintype.piFinset fun _ : T' => (univ : Finset (Fin m))).card = m ^ T'.card := by
    rw [Fintype.card_piFinset]; simp
  rw [← h]
  symm
  refine card_bij (fun f _ => T'.attach.image fun v => (v.1, f v)) ?_ ?_ ?_
  · intro f _
    rw [mem_filter, mem_powersetCard]
    refine ⟨⟨subset_univ _, ?_⟩, ?_⟩
    · rw [card_image_of_injective _ (fun u v huv => Subtype.ext (Prod.ext_iff.1 huv).1), card_attach]
    · rw [image_image]; ext x; simp
  · intro f _ f' _ hff
    funext v
    have h1 : (v.1, f v) ∈ T'.attach.image fun v => (v.1, f' v) := by
      rw [← hff]; exact mem_image.2 ⟨v, mem_attach _ _, rfl⟩
    obtain ⟨u, _, hu⟩ := mem_image.1 h1
    have h2 : u = v := Subtype.ext (Prod.ext_iff.1 hu).1
    subst h2; exact (Prod.ext_iff.1 hu).2.symm
  · intro T hT
    rw [mem_filter, mem_powersetCard] at hT
    obtain ⟨⟨_, h1⟩, h2⟩ := hT
    have hinj : Set.InjOn Prod.fst (T : Set (V × Fin m)) := by
      apply injOn_of_card_image_eq; rw [h2, h1]
    have h3 : ∀ v : T', ∃ i : Fin m, (v.1, i) ∈ T := by
      rintro ⟨v, hv⟩
      rw [← h2] at hv
      obtain ⟨⟨a, i⟩, hx, rfl⟩ := mem_image.1 hv
      exact ⟨i, hx⟩
    choose f hf using h3
    refine ⟨f, by simp, ?_⟩
    ext ⟨a, i⟩
    simp only [mem_image, mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨v, hv, h4⟩
      rw [← h4]; exact hf ⟨v, hv⟩
    · intro h4
      have h5 : a ∈ T' := by rw [← h2]; exact mem_image.2 ⟨_, h4, rfl⟩
      exact ⟨a, h5, hinj (hf ⟨a, h5⟩) h4 rfl⟩

/-- Every vertex is replaced by `m` copies. -/
theorem S_blow (G : KGraph k V) (hk : 1 ≤ k) {p : ℝ} (hp : 0 < p) (m : ℕ) :
    (G.pull (Prod.fst : V × Fin m → V)).S p = (m : ℝ) ^ ((k : ℝ) - 1 + p) * G.S p := by
  have hexp : (m : ℝ) ^ ((k : ℝ) - 1 + p) = (m : ℝ) ^ (k - 1) * (m : ℝ) ^ p := by
    rw [← Real.rpow_natCast, Nat.cast_sub hk, Nat.cast_one]
    have h1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                                          linarith
    exact Real.rpow_add_of_nonneg (Nat.cast_nonneg m) h1 hp.le
  have hcod : ∀ T ∈ (univ : Finset (V × Fin m)).powersetCard (k - 1),
      (((G.pull (Prod.fst : V × Fin m → V)).nbhd T).card : ℝ) ^ p =
        if (T.image Prod.fst).card = k - 1 then (m : ℝ) ^ p * ((G.nbhd (T.image Prod.fst)).card : ℝ) ^ p else 0 := by
    intro T hT
    have hTc := (mem_powersetCard.1 hT).2
    split_ifs with h
    · rw [nbhd_pull G _ (by omega) (by omega)]
      have h1 : (univ.filter fun w : V × Fin m => w.1 ∈ G.nbhd (T.image Prod.fst)) = G.nbhd (T.image Prod.fst) ×ˢ univ := by
        ext w; simp
      rw [h1, card_product, card_univ, Fintype.card_fin, Nat.cast_mul, mul_comm, Real.mul_rpow (by positivity) (by positivity)]
    · have h2 : (T.image Prod.fst).card ≤ T.card := card_image_le
      rw [nbhd_pull_empty G _ (by omega) (by omega), card_empty, Nat.cast_zero, Real.zero_rpow hp.ne']
  unfold KGraph.S
  have hmaps : ∀ T ∈ ((univ : Finset (V × Fin m)).powersetCard (k - 1)).filter (fun T => (T.image Prod.fst).card = k - 1),
      T.image Prod.fst ∈ (univ : Finset V).powersetCard (k - 1) :=
    fun T hT => mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hT).2⟩
  rw [sum_congr rfl hcod, ← sum_filter, ← sum_fiberwise_of_maps_to hmaps, mul_sum]
  refine sum_congr rfl fun T' hT' => ?_
  have hT'c := (mem_powersetCard.1 hT').2
  rw [sum_congr rfl (g := fun _ => (m : ℝ) ^ p * ((G.nbhd T').card : ℝ) ^ p) (fun T hT => by rw [(mem_filter.1 hT).2]), sum_const,
    filter_filter]
  have h3 : ((univ : Finset (V × Fin m)).powersetCard (k - 1)).filter
      (fun T => (T.image Prod.fst).card = k - 1 ∧ T.image Prod.fst = T') =
      ((univ : Finset (V × Fin m)).powersetCard T'.card).filter fun T => T.image Prod.fst = T' := by
    rw [hT'c]
    refine filter_congr fun T _ => ⟨fun h => h.2, fun h => ⟨by rw [h, hT'c], h⟩⟩
  rw [h3, Base.card_fiber_image, hT'c, nsmul_eq_mul, hexp]
  push_cast; ring

theorem exists_best (k n : ℕ) (hk : 1 ≤ k) (p : ℝ) : ∃ G : KGraph k (Fin n), G.Best p := by
  have hfin : Finite (KGraph k (Fin n)) := Finite.of_injective (fun G => G.edges) fun G H h => KGraph.ext h
  have hne : ({G : KGraph k (Fin n) | G.IndepNbhds}).Nonempty :=
    ⟨⟨∅, by simp⟩, fun T _ e he => by simp at he⟩
  obtain ⟨G, hG, hmax⟩ := Set.exists_max_image {G : KGraph k (Fin n) | G.IndepNbhds} (fun G => G.S p) (Set.toFinite _) hne
  exact ⟨G, hG, fun H hH => hmax H hH⟩

/-! ## Odd k-graphs -/

omit [Fintype V] in
theorem Base.typ_insert_mem {A T : Finset V} {v : V} (hv : v ∈ A) : typ A (insert v T) = typ A T := by
  unfold typ; rw [insert_sdiff_of_mem _ hv]

omit [Fintype V] in
theorem Base.typ_insert_notMem {A T : Finset V} {v : V} (hv : v ∉ A) (hT : v ∉ T) : typ A (insert v T) = typ A T + 1 := by
  unfold typ
  rw [insert_sdiff_of_notMem _ hv, card_insert_of_notMem (by simp [hT])]

omit [Fintype V] in
theorem Base.typ_le_card (A T : Finset V) : typ A T ≤ T.card := card_le_card sdiff_subset

omit [Fintype V] in
theorem Base.typ_add_card_inter (A T : Finset V) : typ A T + (T ∩ A).card = T.card := by
  unfold typ; exact card_sdiff_add_card_inter T A

theorem nbhd_odd (A : Finset V) {T : Finset V} (hT : T.card + 1 = k) :
    (odd k A).nbhd T = if Odd (typ A T) then A \ T else if typ A T + 1 < k then (univ \ A) \ T else ∅ := by
  have hle := Base.typ_le_card A T
  ext v
  rw [mem_nbhd, Base.mem_odd]
  by_cases hvT : v ∈ T
  · rw [insert_eq_of_mem hvT]
    have h1 : v ∉ (if Odd (typ A T) then A \ T else if typ A T + 1 < k then (univ \ A) \ T else ∅) := by
      split_ifs <;> simp [hvT]
    simp only [h1, iff_false, not_and]
    omega
  · rw [card_insert_of_notMem hvT]
    by_cases hvA : v ∈ A
    · rw [Base.typ_insert_mem hvA]
      split_ifs with h1 h2 <;> simp [hvA, hvT, h1]
      omega
    · rw [Base.typ_insert_notMem hvA hvT, Nat.odd_add_one]
      split_ifs with h1 h2 <;> simp [hvA, hvT, h1] <;> omega

theorem odd_indep (k : ℕ) (A : Finset V) : (odd k A).IndepNbhds := by
  intro T hT e he hsub
  rw [nbhd_odd A hT] at hsub
  obtain ⟨h1, h2, h3⟩ := Base.mem_odd.1 he
  have h4 := Base.typ_add_card_inter A e
  split_ifs at hsub with h5 h6
  · have : typ A e = 0 := by
      unfold typ; rw [card_eq_zero, sdiff_eq_empty_iff_subset]
      exact hsub.trans sdiff_subset
    rw [this] at h2; simp at h2
  · have : e ∩ A = ∅ := by
      rw [← disjoint_iff_inter_eq_empty]
      exact (disjoint_sdiff_self_left (x := A) (y := univ)).mono_left (hsub.trans sdiff_subset)
    rw [this, card_empty] at h4; omega
  · rw [subset_empty] at hsub
    subst hsub; simp at h1; omega

/-- The codegree in an odd `k`-graph of a set with `j` vertices in `B`; `a = |A|`, `b = |B|`. -/
def oddCodeg (k a b j : ℕ) : ℕ := if Odd j then a - (k - 1 - j) else if j + 1 < k then b - j else 0

theorem card_nbhd_odd (A : Finset V) {T : Finset V} (hT : T.card + 1 = k) :
    ((odd k A).nbhd T).card = oddCodeg k A.card (univ \ A).card (typ A T) := by
  have h4 := Base.typ_add_card_inter A T
  rw [nbhd_odd A hT, oddCodeg]
  split_ifs
  · rw [card_sdiff]; congr 1; omega
  · rw [card_sdiff]; congr 1
    unfold typ; congr 1; ext x; simp
  · simp

theorem card_typ (A : Finset V) (r j : ℕ) (hj : j ≤ r) :
    (((univ : Finset V).powersetCard r).filter fun T => typ A T = j).card = (univ \ A).card.choose j * A.card.choose (r - j) := by
  rw [← card_powersetCard, ← card_powersetCard, ← card_product]
  refine card_bij' (fun T _ => (T \ A, T ∩ A)) (fun x _ => x.1 ∪ x.2) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_product] at hT ⊢
    have h4 := Base.typ_add_card_inter A T
    refine ⟨⟨sdiff_subset_sdiff (subset_univ _) le_rfl, hT.2⟩, inter_subset_right, by omega⟩
  · rintro ⟨X, Y⟩ h
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_product] at h ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have hXA : Disjoint X A := (disjoint_sdiff_self_left (x := A) (y := univ)).mono_left h1
    refine ⟨?_, ?_⟩
    · rw [card_union_of_disjoint (hXA.mono_right h3)]; omega
    · unfold typ
      rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 h3, union_empty, sdiff_eq_self_of_disjoint hXA, h2]
  · intro T _; exact sdiff_union_inter T A
  · rintro ⟨X, Y⟩ h
    simp only [mem_powersetCard, mem_product] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have hXA : Disjoint X A := (disjoint_sdiff_self_left (x := A) (y := univ)).mono_left h1
    simp only [Prod.mk.injEq]
    constructor
    · rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 h3, union_empty, sdiff_eq_self_of_disjoint hXA]
    · rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hXA, empty_union, inter_eq_left.2 h3]

theorem S_odd (hk : 1 ≤ k) (A : Finset V) (p : ℝ) :
    (odd k A).S p = ∑ j ∈ range k,
      ((univ \ A).card.choose j * A.card.choose (k - 1 - j) : ℝ) * ((oddCodeg k A.card (univ \ A).card j : ℕ) : ℝ) ^ p := by
  unfold KGraph.S
  rw [← sum_fiberwise_of_maps_to (s := (univ : Finset V).powersetCard (k - 1)) (t := range k) (g := fun T => typ A T)]
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [sum_congr rfl (g := fun _ => ((oddCodeg k A.card (univ \ A).card j : ℕ) : ℝ) ^ p), sum_const, card_typ A _ _ (by omega),
      nsmul_eq_mul, Nat.cast_mul]
    intro T hT
    rw [mem_filter, mem_powersetCard] at hT
    rw [card_nbhd_odd A (by omega), hT.2]
  · intro T hT
    rw [mem_powersetCard] at hT
    have := Base.typ_le_card A T
    rw [mem_range]; omega

/-! ## Double counting -/

/-- Pairs of an edge and a vertex of it. -/
theorem sum_nbhd (G : KGraph k V) (hk : 1 ≤ k) (h : Finset V → V → ℝ) :
    ∑ T ∈ (univ : Finset V).powersetCard (k - 1), ∑ v ∈ G.nbhd T, h T v = ∑ e ∈ G.edges, ∑ v ∈ e, h (e.erase v) v := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨insert x.2 x.1, x.2⟩) (fun x _ => ⟨x.1.erase x.2, x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T, v⟩ hx
    simp only [mem_sigma] at hx ⊢
    exact ⟨mem_nbhd.1 hx.2, mem_insert_self _ _⟩
  · rintro ⟨e, v⟩ hx
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and] at hx ⊢
    refine ⟨?_, ?_⟩
    · rw [card_erase_of_mem hx.2, G.card_eq _ hx.1]
    · rw [mem_nbhd, insert_erase hx.2]; exact hx.1
  · rintro ⟨T, v⟩ hx
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and] at hx
    have := notMem_of_mem_nbhd (by omega) hx.2
    simp [erase_insert this]
  · rintro ⟨e, v⟩ hx
    simp only [mem_sigma] at hx
    simp [insert_erase hx.2]
  · rintro ⟨T, v⟩ hx
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and] at hx
    have := notMem_of_mem_nbhd (by omega) hx.2
    simp [erase_insert this]

omit [Fintype V] in
theorem Base.typ_erase_mem {A e : Finset V} {v : V} (hv : v ∈ A) : typ A (e.erase v) = typ A e := by
  unfold typ; congr 1; ext x; simp only [mem_sdiff, mem_erase]; constructor
  · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨fun h2 => h' (h2 ▸ hv), h⟩, h'⟩

omit [Fintype V] in
theorem Base.typ_erase_notMem {A e : Finset V} {v : V} (hv : v ∉ A) (he : v ∈ e) : typ A (e.erase v) + 1 = typ A e := by
  have h := Base.typ_insert_notMem hv (notMem_erase v e)
  rw [insert_erase he] at h; omega

theorem sum_codeg_A (G : KGraph k V) (hk : 1 ≤ k) (A : Finset V) (j : ℕ) :
    ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter (fun T => typ A T = j), (G.nbhd T ∩ A).card = (k - j) * G.ne A j := by
  have h := sum_nbhd G hk (fun T v => if typ A T = j ∧ v ∈ A then (1 : ℝ) else 0)
  have h1 : ∑ T ∈ (univ : Finset V).powersetCard (k - 1), ∑ v ∈ G.nbhd T, (if typ A T = j ∧ v ∈ A then (1 : ℝ) else 0) =
      ((∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter (fun T => typ A T = j), (G.nbhd T ∩ A).card : ℕ) : ℝ) := by
    rw [sum_filter, Nat.cast_sum]
    refine sum_congr rfl fun T _ => ?_
    split_ifs with hT
    · simp only [hT, true_and, sum_boole]
      rw [filter_mem_eq_inter]
    · simp [hT]
  have h2 : ∑ e ∈ G.edges, ∑ v ∈ e, (if typ A (e.erase v) = j ∧ v ∈ A then (1 : ℝ) else 0) = (((k - j) * G.ne A j : ℕ) : ℝ) := by
    unfold KGraph.ne
    rw [mul_comm, ← smul_eq_mul, ← sum_const, sum_filter, Nat.cast_sum]
    refine sum_congr rfl fun e he => ?_
    have h3 : ∀ v ∈ e, (if typ A (e.erase v) = j ∧ v ∈ A then (1 : ℝ) else 0) = if v ∈ A then (if typ A e = j then 1 else 0) else 0 := by
      intro v _
      by_cases hv : v ∈ A
      · simp [hv, Base.typ_erase_mem hv]
      · simp [hv]
    rw [sum_congr rfl h3, ← sum_filter, sum_const, filter_mem_eq_inter, nsmul_eq_mul]
    split_ifs with h4
    · have := Base.typ_add_card_inter A e
      rw [G.card_eq e he] at this
      rw [mul_one]; congr 1; omega
    · simp
  rw [h1, h2] at h
  exact_mod_cast h

theorem sum_codeg_B (G : KGraph k V) (hk : 1 ≤ k) (A : Finset V) (j : ℕ) :
    ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter (fun T => typ A T = j), (G.nbhd T \ A).card = (j + 1) * G.ne A (j + 1) := by
  have h := sum_nbhd G hk (fun T v => if typ A T = j ∧ v ∉ A then (1 : ℝ) else 0)
  have h1 : ∑ T ∈ (univ : Finset V).powersetCard (k - 1), ∑ v ∈ G.nbhd T, (if typ A T = j ∧ v ∉ A then (1 : ℝ) else 0) =
      ((∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter (fun T => typ A T = j), (G.nbhd T \ A).card : ℕ) : ℝ) := by
    rw [sum_filter, Nat.cast_sum]
    refine sum_congr rfl fun T _ => ?_
    split_ifs with hT
    · simp only [hT, true_and, sum_boole]
      rw [filter_notMem_eq_sdiff]
    · simp [hT]
  have h2 : ∑ e ∈ G.edges, ∑ v ∈ e, (if typ A (e.erase v) = j ∧ v ∉ A then (1 : ℝ) else 0) = (((j + 1) * G.ne A (j + 1) : ℕ) : ℝ) := by
    unfold KGraph.ne
    rw [mul_comm, ← smul_eq_mul, ← sum_const, sum_filter, Nat.cast_sum]
    refine sum_congr rfl fun e he => ?_
    have h3 : ∀ v ∈ e, (if typ A (e.erase v) = j ∧ v ∉ A then (1 : ℝ) else 0) =
        if v ∉ A then (if typ A e = j + 1 then 1 else 0) else 0 := by
      intro v hve
      by_cases hv : v ∈ A
      · simp [hv]
      · have := Base.typ_erase_notMem hv hve
        have h5 : typ A (e.erase v) = j ↔ typ A e = j + 1 := by omega
        simp [hv, h5]
    rw [sum_congr rfl h3, ← sum_filter, sum_const, filter_notMem_eq_sdiff, nsmul_eq_mul]
    split_ifs with h4
    · rw [mul_one]; congr 1
    · simp
  rw [h1, h2] at h
  exact_mod_cast h

theorem S_one (G : KGraph k V) (hk : 1 ≤ k) : G.S 1 = k * G.edges.card := by
  have h := sum_nbhd G hk (fun _ _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  unfold KGraph.S
  simp only [Real.rpow_one]
  rw [h, sum_congr rfl (g := fun _ => (k : ℝ)) fun e he => by rw [G.card_eq e he], sum_const, nsmul_eq_mul, mul_comm]

/-! ## Elementary bounds -/

theorem choose_le (m r : ℕ) : (m.choose r : ℝ) ≤ (m : ℝ) ^ r / r.factorial := by
  exact Nat.choose_le_pow_div r m

/-- Bernoulli for natural powers -/
theorem Base.pow_sub_ge {x s : ℝ} (hs : 0 ≤ s) (hsx : s ≤ x) (r : ℕ) : x ^ (r + 1) - (r + 1) * s * x ^ r ≤ (x - s) ^ (r + 1) := by
  have hx : 0 ≤ x := hs.trans hsx
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : (x ^ (r + 1) - (r + 1) * s * x ^ r) * (x - s) ≤ (x - s) ^ (r + 1) * (x - s) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 0 ≤ ((r : ℝ) + 1) * s * s * x ^ r := by positivity
    have h3 : (x ^ (r + 1) - (r + 1) * s * x ^ r) * (x - s) =
        x ^ (r + 1 + 1) - ((r + 1 : ℕ) + 1) * s * x ^ (r + 1) + ((r : ℝ) + 1) * s * s * x ^ r := by
      push_cast; ring
    rw [pow_succ (x - s) (r + 1)]
    linarith

theorem choose_ge {m n r : ℕ} (hm : m ≤ n) (hr : 1 ≤ r) : ((m : ℝ) ^ r - (r : ℝ) ^ 2 * (n : ℝ) ^ (r - 1)) / r.factorial ≤ (m.choose r : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hf : (0 : ℝ) < ((s + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hmn : (m : ℝ) ^ s ≤ (n : ℝ) ^ s := by gcongr
  rw [div_le_iff₀ hf, Nat.add_sub_cancel]
  by_cases h : s + 1 ≤ m
  · have h1 : ((m + 1 - (s + 1)) ^ (s + 1) : ℕ) ≤ (s + 1).factorial * m.choose (s + 1) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.pow_sub_le_descFactorial _ _
    have h2 : (((m + 1 - (s + 1)) ^ (s + 1) : ℕ) : ℝ) ≤ (((s + 1).factorial * m.choose (s + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    rw [show m + 1 - (s + 1) = m - s by omega] at h2
    push_cast [Nat.cast_sub (by omega : s ≤ m)] at h2
    have h3 := Base.pow_sub_ge (x := (m : ℝ)) (s := s) (by positivity) (by exact_mod_cast (by omega : s ≤ m)) s
    have h5 : ((s : ℝ) + 1) * s * (m : ℝ) ^ s ≤ ((s : ℝ) + 1) ^ 2 * (n : ℝ) ^ s := by
      gcongr; nlinarith
    push_cast
    nlinarith
  · have h1 : (0 : ℝ) ≤ (m.choose (s + 1) : ℝ) * ((s + 1).factorial : ℝ) := by positivity
    have h2 : (m : ℝ) ≤ s + 1 := by exact_mod_cast (by omega : m ≤ s + 1)
    have h3 : (m : ℝ) ^ (s + 1) ≤ ((s : ℝ) + 1) ^ 2 * (n : ℝ) ^ s := by
      rw [pow_succ, mul_comm]
      refine mul_le_mul ?_ hmn (by positivity) (by positivity)
      nlinarith
    push_cast
    linarith

/-- `u ^ p - v ^ p ≥ u ^ (p - 1) (u - v)` -/
theorem rpow_sub_ge {u v p : ℝ} (hv : 0 ≤ v) (huv : v ≤ u) (hp : 1 ≤ p) : u ^ (p - 1) * (u - v) ≤ u ^ p - v ^ p := by
  have h : ∀ x : ℝ, 0 ≤ x → x ^ p = x ^ (p - 1) * x := by
    intro x hx
    conv_rhs => rw [← Real.rpow_one x, ← Real.rpow_mul hx, one_mul, ← Real.rpow_add_of_nonneg hx (by linarith) zero_le_one]
    ring_nf
  rw [h u (hv.trans huv), h v hv]
  have h1 : v ^ (p - 1) ≤ u ^ (p - 1) := Real.rpow_le_rpow hv huv (by linarith)
  nlinarith

/-- `u ^ p - v ^ p ≤ p u ^ (p - 1) (u - v)` -/
theorem rpow_sub_le {u v p : ℝ} (hv : 0 ≤ v) (huv : v ≤ u) (hp : 1 ≤ p) : u ^ p - v ^ p ≤ p * u ^ (p - 1) * (u - v) := by
  rcases (hv.trans huv).eq_or_lt with h0 | h0
  · subst h0
    obtain rfl : v = 0 := le_antisymm huv hv
    simp
  · have h1 := one_add_mul_self_le_rpow_one_add (s := v / u - 1) (by have := div_nonneg hv h0.le; linarith) hp
    rw [add_sub_cancel, Real.div_rpow hv h0.le, le_div_iff₀ (Real.rpow_pos_of_pos h0 p)] at h1
    have h2 : u ^ p = u ^ (p - 1) * u := by rw [← Real.rpow_add_one h0.ne']; ring_nf
    have h3 : (1 + p * (v / u - 1)) * u ^ p = u ^ p - p * u ^ (p - 1) * (u - v) := by
      rw [h2]; field_simp; ring
    linarith

/-! ## The function F and its maximum -/

/-- `P_o(a)` -/
noncomputable def Po (k : ℕ) (a : ℝ) : ℝ := (1 - (2 * a - 1) ^ (k - 1)) / 2

/-- `P_e(a)` -/
noncomputable def Pe (k : ℕ) (a : ℝ) : ℝ := (1 + (2 * a - 1) ^ (k - 1)) / 2 - if Odd k then (1 - a) ^ (k - 1) else 0

/-- the odd and the even part of the binomial sum -/
theorem Base.sum_odd_even (r : ℕ) (a b : ℝ) :
    ∑ j ∈ range (r + 1), (r.choose j : ℝ) * a ^ (r - j) * b ^ j * (if Odd j then 1 else 0) = ((a + b) ^ r - (a - b) ^ r) / 2 := by
  have h1 := add_pow b a r
  have h2 := add_pow (-b) a r
  have h3 : a + b = b + a := by ring
  have h4 : a - b = -b + a := by ring
  rw [h3, h4, h1, h2, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rw [hj.neg_pow]; ring
  · rw [(Nat.not_odd_iff_even.1 hj).neg_pow]; ring

theorem Base.factorial_mul_F (hk : 1 ≤ k) (p a : ℝ) :
    ((k - 1).factorial : ℝ) * F k p a = ∑ j ∈ range k, ((k - 1).choose j : ℝ) * a ^ (k - 1 - j) * (1 - a) ^ j * g k j a ^ p := by
  unfold F
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [Nat.cast_choose ℝ (by omega : j ≤ k - 1)]
  field_simp

theorem F_eq (hk : 2 ≤ k) {p : ℝ} (hp : 0 < p) (a : ℝ) :
    ((k - 1).factorial : ℝ) * F k p a = Po k a * a ^ p + Pe k a * (1 - a) ^ p := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  rw [Base.factorial_mul_F (by omega)]
  have h1 := Base.sum_odd_even r a (1 - a)
  have h2 := add_pow (1 - a) a r
  have h3 : ∀ j ∈ range (r + 1), ((r + 1 - 1).choose j : ℝ) * a ^ (r + 1 - 1 - j) * (1 - a) ^ j * g (r + 1) j a ^ p =
      (r.choose j : ℝ) * a ^ (r - j) * (1 - a) ^ j * (if Odd j then 1 else 0) * a ^ p +
      ((1 - a) ^ j * a ^ (r - j) * (r.choose j : ℝ) - (r.choose j : ℝ) * a ^ (r - j) * (1 - a) ^ j * (if Odd j then 1 else 0)) * (1 - a) ^ p -
      (if j = r then (if Odd (r + 1) then (1 - a) ^ r else 0) else 0) * (1 - a) ^ p := by
    intro j hj
    rw [mem_range] at hj
    unfold g
    rw [Nat.add_sub_cancel]
    by_cases h : Odd j
    · have : ¬ (j = r ∧ Odd (r + 1)) := by
        rintro ⟨rfl, h'⟩; exact (Nat.not_odd_iff_even.2 h.add_one) h'
      by_cases hjr : j = r
      · have h' : ¬ Odd (r + 1) := fun h' => this ⟨hjr, h'⟩
        simp only [h, h', ite_true, ite_false]; split_ifs; ring
      · simp only [h, hjr, ite_true, ite_false]; ring
    · by_cases hjr : j = r
      · subst hjr
        have h' : Odd (j + 1) := (Nat.not_odd_iff_even.1 h).add_one
        simp only [h, h', ite_true, ite_false, lt_irrefl, Real.zero_rpow hp.ne', Nat.sub_self, Nat.choose_self]
        push_cast; ring
      · have h' : j + 1 < r + 1 := by omega
        simp only [h, h', hjr, ite_true, ite_false]; ring
  rw [sum_congr rfl h3, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, sum_sub_distrib, h1, ← h2,
    sum_ite_eq' (range (r + 1)) r]
  unfold Po Pe
  simp only [mem_range, lt_add_iff_pos_right, zero_lt_one, ite_true, Nat.add_sub_cancel]
  have e1 : a + (1 - a) = 1 := by ring
  have e2 : 1 - a + a = 1 := by ring
  have e3 : a - (1 - a) = 2 * a - 1 := by ring
  rw [e1, e2, e3, one_pow]
  split_ifs <;> ring

theorem Base.g_mem {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (k j : ℕ) : g k j a ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := ha
  unfold g; split_ifs <;> constructor <;> linarith

theorem F_continuousOn {p : ℝ} (hp : 0 < p) : ContinuousOn (F k p) (Set.Icc 0 1) := by
  apply Continuous.continuousOn
  unfold F
  refine continuous_finsetSum _ fun j _ => ?_
  refine Continuous.mul (((continuous_id.pow _).mul ((continuous_const.sub continuous_id).pow _)).div_const _) ?_
  refine Continuous.rpow_const ?_ (fun _ => Or.inr hp.le)
  unfold g; split_ifs <;> fun_prop

theorem Base.rpow_lip {p P x y : ℝ} (hp : 1 ≤ p) (hpP : p ≤ P) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |x ^ p - y ^ p| ≤ P * |x - y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this hy hx (le_of_not_ge h)
  have h1 := rpow_sub_le hy.1 h hp
  have h2 : y ^ p ≤ x ^ p := Real.rpow_le_rpow hy.1 h (by linarith)
  have h3 : x ^ (p - 1) ≤ 1 := Real.rpow_le_one hx.1 hx.2 (by linarith)
  have h4 : 0 ≤ x ^ (p - 1) := Real.rpow_nonneg hx.1 _
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
  nlinarith

theorem Base.pow_lip {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) : |x ^ r - y ^ r| ≤ r * |x - y| := by
  have h := abs_pow_sub_pow_le x y r
  refine h.trans ?_
  have h1 : max |x| |y| ^ (r - 1) ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    rw [abs_of_nonneg hx.1, abs_of_nonneg hy.1]; exact max_le hx.2 hy.2
  calc |x - y| * r * max |x| |y| ^ (r - 1) ≤ |x - y| * r * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = r * |x - y| := by ring

theorem Base.mul_lip {x x' y y' A B d : ℝ} (hx : |x| ≤ 1) (hy : |y'| ≤ 1) (h1 : |x - x'| ≤ A * d) (h2 : |y - y'| ≤ B * d) :
    |x * y - x' * y'| ≤ (A + B) * d := by
  have h3 : x * y - x' * y' = x * (y - y') + (x - x') * y' := by ring
  rw [h3]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h4 : |x| * |y - y'| ≤ 1 * |y - y'| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have h5 : |x - x'| * |y'| ≤ |x - x'| * 1 := mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  linarith

theorem F_lipschitz (k : ℕ) (P : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 1 ≤ p → p ≤ P → ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ a' ∈ Set.Icc (0 : ℝ) 1,
    |F k p a - F k p a'| ≤ C * |a - a'| := by
  refine ⟨k * (k + k + |P|) + 1, by positivity, ?_⟩
  intro p hp hpP a ha a' ha'
  have hab : ∀ x ∈ Set.Icc (0 : ℝ) 1, 1 - x ∈ Set.Icc (0 : ℝ) 1 := fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have habs : ∀ x ∈ Set.Icc (0 : ℝ) 1, |x| ≤ 1 := fun x hx => by rw [abs_of_nonneg hx.1]; exact hx.2
  have hpowmem : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ r : ℕ, x ^ r ∈ Set.Icc (0 : ℝ) 1 := fun x hx r => ⟨pow_nonneg hx.1 r, pow_le_one₀ hx.1 hx.2⟩
  have hmulmem : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, x * y ∈ Set.Icc (0 : ℝ) 1 :=
    fun x hx y hy => ⟨mul_nonneg hx.1 hy.1, (mul_le_mul hx.2 hy.2 hy.1 zero_le_one).trans_eq (one_mul 1)⟩
  have hg : ∀ j, |g k j a - g k j a'| ≤ |a - a'| := by
    intro j; unfold g
    split_ifs
    · exact le_rfl
    · rw [show 1 - a - (1 - a') = -(a - a') by ring, abs_neg]
    · simp
  have hterm : ∀ j ∈ range k, |a ^ (k - 1 - j) * (1 - a) ^ j / ((k - 1 - j).factorial * j.factorial) * g k j a ^ p -
      a' ^ (k - 1 - j) * (1 - a') ^ j / ((k - 1 - j).factorial * j.factorial) * g k j a' ^ p| ≤ (k + k + |P|) * |a - a'| := by
    intro j hj
    rw [mem_range] at hj
    have h1 : |a ^ (k - 1 - j) - a' ^ (k - 1 - j)| ≤ k * |a - a'| := by
      refine (Base.pow_lip ha ha' _).trans ?_
      have : ((k - 1 - j : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : k - 1 - j ≤ k)
      gcongr
    have h2 : |(1 - a) ^ j - (1 - a') ^ j| ≤ k * |a - a'| := by
      refine (Base.pow_lip (hab a ha) (hab a' ha') _).trans ?_
      rw [show 1 - a - (1 - a') = -(a - a') by ring, abs_neg]
      have : (j : ℝ) ≤ k := by exact_mod_cast hj.le
      gcongr
    have h3 : |g k j a ^ p - g k j a' ^ p| ≤ |P| * |a - a'| := by
      refine (Base.rpow_lip hp (hpP.trans (le_abs_self P)) (Base.g_mem ha k j) (Base.g_mem ha' k j)).trans ?_
      exact mul_le_mul_of_nonneg_left (hg j) (abs_nonneg _)
    have h4 : g k j a' ^ p ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Real.rpow_nonneg (Base.g_mem ha' k j).1 _, Real.rpow_le_one (Base.g_mem ha' k j).1 (Base.g_mem ha' k j).2 (by linarith)⟩
    have h5 := Base.mul_lip (habs _ (hpowmem a ha (k - 1 - j))) (habs _ (hpowmem (1 - a') (hab a' ha') j)) h1 h2
    have h6 := Base.mul_lip (habs _ (hmulmem _ (hpowmem a ha (k - 1 - j)) _ (hpowmem (1 - a) (hab a ha) j))) (habs _ h4) h5 h3
    have h7 : (1 : ℝ) ≤ (k - 1 - j).factorial * j.factorial := by
      exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have h8 : a ^ (k - 1 - j) * (1 - a) ^ j / ((k - 1 - j).factorial * j.factorial) * g k j a ^ p -
      a' ^ (k - 1 - j) * (1 - a') ^ j / ((k - 1 - j).factorial * j.factorial) * g k j a' ^ p =
      (a ^ (k - 1 - j) * (1 - a) ^ j * g k j a ^ p - a' ^ (k - 1 - j) * (1 - a') ^ j * g k j a' ^ p) /
        ((k - 1 - j).factorial * j.factorial) := by ring
    rw [h8, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (k - 1 - j).factorial * j.factorial)]
    exact (div_le_self (abs_nonneg _) h7).trans h6
  unfold F
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  have := abs_nonneg (a - a')
  nlinarith

theorem F_nonneg {p a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ F k p a := by
  unfold F
  refine sum_nonneg fun j _ => ?_
  have h1 := (Base.g_mem ha k j).1
  have h2 : 0 ≤ a := ha.1
  have h3 : 0 ≤ 1 - a := sub_nonneg.2 ha.2
  positivity

theorem F_anti {p q a : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (ha : a ∈ Set.Icc (0 : ℝ) 1) : F k q a ≤ F k p a := by
  unfold F
  refine sum_le_sum fun j _ => ?_
  have h1 := Base.g_mem ha k j
  have h2 : 0 ≤ a := ha.1
  have h3 : 0 ≤ 1 - a := sub_nonneg.2 ha.2
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.rpow_le_rpow_of_exponent_ge' h1.1 h1.2 (by linarith) hpq

theorem F_symm (hk : Even k) (hk2 : 2 ≤ k) {p : ℝ} (hp : 0 < p) (a : ℝ) : F k p (1 - a) = F k p a := by
  have hf : ((k - 1).factorial : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hf
  rw [F_eq hk2 hp, F_eq hk2 hp]
  have h1 : Odd (k - 1) := Nat.Even.sub_odd (by omega) hk odd_one
  have h2 : 2 * (1 - a) - 1 = -(2 * a - 1) := by ring
  unfold Po Pe
  simp only [h2, h1.neg_pow, ite_eq_right (Nat.not_odd_iff_even.2 hk), sub_sub_cancel]
  ring

theorem F_le_lam {p a : ℝ} (hp : 0 < p) (ha : a ∈ Set.Icc (0 : ℝ) 1) : F k p a ≤ lam k p :=
  le_csSup (isCompact_Icc.image_of_continuousOn (F_continuousOn hp)).bddAbove (Set.mem_image_of_mem _ ha)

theorem exists_F_eq_lam {p : ℝ} (hp : 0 < p) : ∃ a ∈ Set.Icc (0 : ℝ) 1, F k p a = lam k p := by
  have h := (isCompact_Icc.image_of_continuousOn (F_continuousOn (k := k) hp)).sSup_mem
    ((Set.nonempty_Icc.2 zero_le_one).image _)
  exact h

theorem lam_le_of {p c : ℝ} (h : ∀ a ∈ Set.Icc (0 : ℝ) 1, F k p a ≤ c) : lam k p ≤ c := by
  refine csSup_le ((Set.nonempty_Icc.2 zero_le_one).image _) ?_
  rintro _ ⟨a, ha, rfl⟩
  exact h a ha

theorem lam_anti {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) : lam k q ≤ lam k p :=
  lam_le_of fun a ha => (F_anti hp hpq ha).trans (F_le_lam (by linarith) ha)

theorem lam_ge (hk : 3 ≤ k) {p : ℝ} (hp : 1 ≤ p) : ((k : ℝ) - 1) / (Real.exp 1 * (p + k - 1)) ≤ ((k - 1).factorial : ℝ) * lam k p := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  set m : ℝ := p + k - 1 with hm
  have hm3 : 3 ≤ m := by linarith
  have hm0 : 0 < m := by linarith
  have ha : (1 - 1 / m) ∈ Set.Icc (0 : ℝ) 1 := by
    have : 1 / m ≤ 1 := by rw [div_le_one hm0]; linarith
    have : 0 ≤ 1 / m := by positivity
    constructor <;> linarith
  have ha0 : 0 < 1 - 1 / m := by
    have : 1 / m < 1 := by rw [div_lt_one hm0]; linarith
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (F_le_lam (k := k) (by linarith : 0 < p) ha) (by positivity))
  rw [Base.factorial_mul_F (by omega)]
  refine le_trans ?_ (single_le_sum (f := fun j => ((k - 1).choose j : ℝ) * (1 - 1 / m) ^ (k - 1 - j) * (1 - (1 - 1 / m)) ^ j *
    g k j (1 - 1 / m) ^ p) (fun j _ => ?_) (mem_range.2 (by omega : 1 < k)))
  · have h1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
    have h2 : (1 - 1 / m) ^ (k - 1 - 1) * (1 - 1 / m) ^ p = (1 - 1 / m) ^ (m - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ha0]
      congr 1
      push_cast [Nat.cast_sub (by omega : 1 ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k)]; rw [hm]; ring
    have h3 : Real.exp (-1) ≤ (1 - 1 / m) ^ (m - 1) := by
      have h4 : 1 - 1 / m = (1 + 1 / (m - 1))⁻¹ := by
        have h8 : m - 1 ≠ 0 := by linarith
        have h9 : 1 + 1 / (m - 1) = m / (m - 1) := by field_simp; ring
        rw [h9, inv_div, sub_div, div_self hm0.ne']
      rw [h4, Real.inv_rpow (by have : 0 < 1 / (m - 1) := by { apply one_div_pos.2; linarith }
                                linarith), Real.exp_neg]
      apply inv_anti₀
      · apply Real.rpow_pos_of_pos
        have : 0 < 1 / (m - 1) := by apply one_div_pos.2; linarith
        linarith
      · have h5 : 1 + 1 / (m - 1) ≤ Real.exp (1 / (m - 1)) := by have := Real.add_one_le_exp (1 / (m - 1)); linarith
        have h6 : 0 < 1 / (m - 1) := by apply one_div_pos.2; linarith
        calc (1 + 1 / (m - 1)) ^ (m - 1) ≤ Real.exp (1 / (m - 1)) ^ (m - 1) := Real.rpow_le_rpow (by linarith) h5 (by linarith)
          _ = Real.exp 1 := by
            rw [← Real.exp_mul, div_mul_cancel₀]; linarith
    have h7 : ((k - 1).choose 1 : ℝ) * (1 - 1 / m) ^ (k - 1 - 1) * (1 - (1 - 1 / m)) ^ 1 * g k 1 (1 - 1 / m) ^ p =
        ((k : ℝ) - 1) * (1 / m) * (1 - 1 / m) ^ (m - 1) := by
      rw [← h2, Nat.choose_one_right, h1]
      unfold g; rw [ite_eq_left odd_one]; ring
    show _ ≤ ((k - 1).choose 1 : ℝ) * (1 - 1 / m) ^ (k - 1 - 1) * (1 - (1 - 1 / m)) ^ 1 * g k 1 (1 - 1 / m) ^ p
    rw [h7]
    calc ((k : ℝ) - 1) / (Real.exp 1 * m) = ((k : ℝ) - 1) * (1 / m) * Real.exp (-1) := by
          rw [Real.exp_neg]; field_simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left h3 ?_
          have : 0 ≤ 1 / m := by positivity
          exact mul_nonneg (by linarith) this
  · have h1 := (Base.g_mem ha k j).1
    have h2 : 0 ≤ 1 - (1 - 1 / m) := by have : 0 ≤ 1 / m := by positivity
                                        linarith
    positivity

theorem lam_pos (hk : 3 ≤ k) {p : ℝ} (hp : 1 ≤ p) : 0 < lam k p := by
  have h := lam_ge hk hp
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 < ((k : ℝ) - 1) / (Real.exp 1 * (p + k - 1)) :=
    div_pos (by linarith) (mul_pos (Real.exp_pos 1) (by linarith))
  exact pos_of_mul_pos_right (h1.trans_le h) (by positivity)

theorem lam_le_half (hk : 3 ≤ k) {p : ℝ} (hp : 1 ≤ p) : ((k - 1).factorial : ℝ) * lam k p ≤ 1 / 2 := by
  obtain ⟨a, ha, h⟩ := exists_F_eq_lam (k := k) (by linarith : 0 < p)
  rw [← h]
  have key : ∀ b ∈ Set.Icc (0 : ℝ) 1, Odd k ∨ 1 / 2 ≤ b → ((k - 1).factorial : ℝ) * F k p b ≤ 1 / 2 := by
    rintro b ⟨hb0, hb1⟩ hor
    rw [F_eq (by omega) (by linarith)]
    have h1 : b ^ p ≤ b := by
      calc b ^ p ≤ b ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hb0 hb1 zero_le_one hp
        _ = b := Real.rpow_one b
    have h2 : (1 - b) ^ p ≤ 1 - b := by
      calc (1 - b) ^ p ≤ (1 - b) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' (by linarith) (by linarith) zero_le_one hp
        _ = 1 - b := Real.rpow_one _
    have h3 : 0 ≤ b ^ p := Real.rpow_nonneg hb0 p
    have h4 : 0 ≤ (1 - b) ^ p := Real.rpow_nonneg (by linarith) p
    have h5 : 0 ≤ (2 * b - 1) ^ (k - 1) := by
      rcases hor with ho | hb
      · exact (Nat.Odd.sub_odd ho odd_one).pow_nonneg _
      · exact pow_nonneg (by linarith) _
    have hPo : Po k b ≤ 1 / 2 := by unfold Po; linarith
    by_cases hb : 1 / 2 ≤ b
    · have h6 : (1 - b) ^ p ≤ b ^ p := Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      have h7 : Po k b + Pe k b ≤ 1 := by
        unfold Po Pe
        have : 0 ≤ if Odd k then (1 - b) ^ (k - 1) else 0 := by
          split_ifs
          · exact pow_nonneg (by linarith) _
          · exact le_rfl
        linarith
      nlinarith
    · have ho : Odd k := hor.resolve_right hb
      push Not at hb
      have h8 : (2 * b - 1) ^ (k - 1) ≤ (1 - b) ^ (k - 1) := by
        have : (2 * b - 1) ^ (k - 1) = (1 - 2 * b) ^ (k - 1) := by
          rw [← (Nat.Odd.sub_odd ho odd_one).neg_pow]; ring_nf
        rw [this]
        exact pow_le_pow_left₀ (by linarith) (by linarith) _
      have hPe : Pe k b ≤ 1 / 2 := by
        unfold Pe; rw [ite_eq_left ho]
        have : 0 ≤ (1 - b) ^ (k - 1) := pow_nonneg (by linarith) _
        linarith
      nlinarith
  rcases Nat.even_or_odd k with he | ho
  · by_cases hb : 1 / 2 ≤ a
    · exact key a ha (Or.inr hb)
    · rw [← F_symm he (by omega) (by linarith)]
      exact key (1 - a) ⟨by linarith [ha.2], by linarith [ha.1]⟩ (Or.inr (by linarith))
  · exact key a ha (Or.inl ho)

theorem Base.F_le_mul (hk : 2 ≤ k) {p a : ℝ} (hp : 1 ≤ p) (ha : a ∈ Set.Icc (0 : ℝ) 1) : ((k - 1).factorial : ℝ) * F k p a ≤ k * (1 - a) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  rw [Base.factorial_mul_F (by omega), sum_range_succ']
  obtain ⟨h0, h1⟩ := ha
  have h2 : (1 - a) ^ p ≤ 1 - a := by
    calc (1 - a) ^ p ≤ (1 - a) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' (by linarith) (by linarith) zero_le_one hp
      _ = 1 - a := Real.rpow_one _
  have h3 := add_pow (1 - a) a r
  have e2 : 1 - a + a = 1 := by ring
  rw [e2, one_pow, sum_range_succ'] at h3
  simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one] at h3 ⊢
  have h4 : ∑ j ∈ range r, (r.choose (j + 1) : ℝ) * a ^ (r - (j + 1)) * (1 - a) ^ (j + 1) * g (r + 1) (j + 1) a ^ p ≤
      ∑ j ∈ range r, (1 - a) ^ (j + 1) * a ^ (r - (j + 1)) * (r.choose (j + 1) : ℝ) := by
    refine sum_le_sum fun j _ => ?_
    have h5 := Base.g_mem ⟨h0, h1⟩ (r + 1) (j + 1)
    have h6 : g (r + 1) (j + 1) a ^ p ≤ 1 := Real.rpow_le_one h5.1 h5.2 (by linarith)
    have h7 : 0 ≤ 1 - a := by linarith
    calc _ ≤ (r.choose (j + 1) : ℝ) * a ^ (r - (j + 1)) * (1 - a) ^ (j + 1) * 1 := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by ring
  have h8 : g (r + 1) 0 a = 1 - a := by
    unfold g; rw [ite_eq_right (by decide), ite_eq_left (by omega)]
  rw [h8]
  have h9 : 1 + (r : ℝ) * (a - 1) ≤ a ^ r := one_add_mul_sub_le_pow (by linarith) r
  have h10 : a ^ r ≤ 1 := pow_le_one₀ h0 h1
  have h11 : 0 ≤ a ^ r := pow_nonneg h0 r
  have h12 : a ^ r * (1 - a) ^ p ≤ 1 - a := by
    calc a ^ r * (1 - a) ^ p ≤ a ^ r * (1 - a) := mul_le_mul_of_nonneg_left h2 h11
      _ ≤ 1 * (1 - a) := mul_le_mul_of_nonneg_right h10 (by linarith)
      _ = 1 - a := one_mul _
  push_cast
  linarith

/-- The constant `b₀`. -/
theorem b_ge (hk : 3 ≤ k) {p a : ℝ} (hp : 1 ≤ p) (ha : a ∈ Set.Icc (0 : ℝ) 1) (h : lam k p / 2 ≤ F k p a) :
    ((k - 1).factorial : ℝ) * lam k p / (2 * k) ≤ 1 - a := by
  have h1 := Base.F_le_mul (by omega : 2 ≤ k) hp ha
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hf : (0 : ℝ) < ((k - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ (by linarith)]
  have h2 := mul_le_mul_of_nonneg_left h hf.le
  linarith

/-! ## Bounds for `S_p` of an odd k-graph, optimality -/

/-- the powers of `n` -/
theorem Base.rpow_split {n p : ℝ} (hn : 0 < n) (hk : 1 ≤ k) : n ^ ((k : ℝ) - 1 + p) = n ^ (k - 1) * n ^ p := by
  rw [Real.rpow_add hn, ← Real.rpow_natCast, Nat.cast_sub hk, Nat.cast_one]

theorem Base.oddCodeg_le (k a b j : ℕ) {n : ℝ} (hn : 0 < n) (hab : (a : ℝ) + b = n) : (oddCodeg k a b j : ℝ) ≤ g k j (a / n) * n := by
  have h1 : 1 - (a : ℝ) / n = b / n := by field_simp; linarith
  unfold oddCodeg g
  rw [h1]
  split_ifs
  · rw [div_mul_cancel₀ _ hn.ne']; exact_mod_cast Nat.sub_le _ _
  · rw [div_mul_cancel₀ _ hn.ne']; exact_mod_cast Nat.sub_le _ _
  · simp

theorem Base.oddCodeg_ge (k a b j : ℕ) {n : ℝ} (hn : 0 < n) (hj : j < k) (hab : (a : ℝ) + b = n) : g k j (a / n) * n - k ≤ (oddCodeg k a b j : ℝ) := by
  have h1 : 1 - (a : ℝ) / n = b / n := by field_simp; linarith
  have h2 : ∀ x y : ℕ, y ≤ k → (x : ℝ) - k ≤ ((x - y : ℕ) : ℝ) := by
    intro x y hy
    have : x ≤ (x - y) + k := by omega
    have : (x : ℝ) ≤ ((x - y : ℕ) : ℝ) + k := by exact_mod_cast this
    linarith
  unfold oddCodeg g
  rw [h1]
  split_ifs
  · rw [div_mul_cancel₀ _ hn.ne']; exact h2 _ _ (by omega)
  · rw [div_mul_cancel₀ _ hn.ne']; exact h2 _ _ (by omega)
  · simp

theorem Base.F_mul (hk : 1 ≤ k) (p : ℝ) (a b : ℕ) {n : ℝ} (hn : 0 < n) (hab : (a : ℝ) + b = n) :
    F k p (a / n) * n ^ ((k : ℝ) - 1 + p) = ∑ j ∈ range k, ((b : ℝ) ^ j / j.factorial) * ((a : ℝ) ^ (k - 1 - j) / (k - 1 - j).factorial) *
      (g k j (a / n) * n) ^ p := by
  have h1 : 1 - (a : ℝ) / n = b / n := by field_simp; linarith
  have ha : (a / n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · rw [div_le_one hn]; have : (0 : ℝ) ≤ b := by positivity
      linarith
  rw [Base.rpow_split hn hk]
  unfold F
  rw [sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [Real.mul_rpow (Base.g_mem ha k j).1 hn.le, h1, div_pow, div_pow]
  have h2 : n ^ (k - 1) = n ^ (k - 1 - j) * n ^ j := by rw [← pow_add]; congr 1; omega
  rw [h2]
  field_simp

theorem S_odd_le (hk : 1 ≤ k) {p : ℝ} (hp : 1 ≤ p) (A : Finset V) (hV : 0 < Fintype.card V) :
    (odd k A).S p ≤ F k p ((A.card : ℝ) / Fintype.card V) * (Fintype.card V : ℝ) ^ ((k : ℝ) - 1 + p) := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have hab : (A.card : ℝ) + (univ \ A).card = Fintype.card V := by
    rw [card_sdiff_of_subset (subset_univ A), card_univ, Nat.cast_sub (card_le_univ A)]; ring
  rw [S_odd hk, Base.F_mul hk p _ _ hn hab]
  refine sum_le_sum fun j _ => ?_
  have h1 := choose_le (univ \ A).card j
  have h2 := choose_le A.card (k - 1 - j)
  have h3 : ((oddCodeg k A.card (univ \ A).card j : ℕ) : ℝ) ^ p ≤ (g k j ((A.card : ℝ) / Fintype.card V) * Fintype.card V) ^ p :=
    Real.rpow_le_rpow (by positivity) (Base.oddCodeg_le k _ _ j hn hab) (by linarith)
  have h4 : (0 : ℝ) ≤ ((oddCodeg k A.card (univ \ A).card j : ℕ) : ℝ) ^ p := by positivity
  gcongr

theorem Base.choose_ge_div {m n : ℕ} (hm : m ≤ n) (hn : 1 ≤ n) (r : ℕ) :
    (m : ℝ) ^ r / r.factorial - (r : ℝ) ^ 2 * (n : ℝ) ^ r / n ≤ (m.choose r : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · refine le_trans ?_ (choose_ge hm hr)
    have h1 : (n : ℝ) ^ r / n = (n : ℝ) ^ (r - 1) := by
      rw [div_eq_iff hn0.ne', ← pow_succ]; congr 1; omega
    have h2 : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
    rw [mul_div_assoc, h1, sub_div]
    have h3 : (r : ℝ) ^ 2 * (n : ℝ) ^ (r - 1) / r.factorial ≤ (r : ℝ) ^ 2 * (n : ℝ) ^ (r - 1) := div_le_self (by positivity) h2
    linarith

/-- one summand of the lower bound for `S_p` -/
theorem Base.term_ge {n x X y Y u v i j L K : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X) (hX : X ≤ i) (hy : 0 ≤ y) (hyY : y ≤ Y) (hY : Y ≤ j)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ L) (h1 : X - x ≤ K * i / n) (h2 : Y - y ≤ K * j / n) (h3 : v - u ≤ K * L / n) :
    X * Y * v - 3 * K * (i * j * L) / n ≤ x * y * u := by
  have e1 : (X - x) * (Y * v) ≤ (K * i / n) * (j * L) := by
    refine mul_le_mul h1 (mul_le_mul hY hv (hu.trans huv) (by linarith)) (mul_nonneg (by linarith) (by linarith)) ?_
    linarith
  have e2 : (Y - y) * (x * v) ≤ (K * j / n) * (i * L) := by
    refine mul_le_mul h2 (mul_le_mul (hxX.trans hX) hv (hu.trans huv) (by linarith)) (mul_nonneg (by linarith) (by linarith)) ?_
    linarith
  have e3 : (v - u) * (x * y) ≤ (K * L / n) * (i * j) := by
    refine mul_le_mul h3 (mul_le_mul (hxX.trans hX) (hyY.trans hY) hy (by linarith)) (mul_nonneg hx hy) ?_
    linarith
  have e4 : X * Y * v - x * y * u = (X - x) * (Y * v) + (Y - y) * (x * v) + (v - u) * (x * y) := by ring
  have e5 : (K * i / n) * (j * L) + (K * j / n) * (i * L) + (K * L / n) * (i * j) = 3 * K * (i * j * L) / n := by ring
  linarith

theorem S_odd_ge (hk : 1 ≤ k) (P : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 1 ≤ p → p ≤ P → ∀ n : ℕ, 1 ≤ n → ∀ A : Finset (Fin n),
    F k p ((A.card : ℝ) / n) * (n : ℝ) ^ ((k : ℝ) - 1 + p) - C * (n : ℝ) ^ ((k : ℝ) - 2 + p) ≤ (odd k A).S p := by
  set K : ℝ := (k : ℝ) ^ 2 + |P| * k with hK
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : 0 < K := by positivity
  refine ⟨k * (3 * K), by positivity, ?_⟩
  intro p hp hpP n hn A
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hA : A.card ≤ n := (card_le_univ A).trans_eq (Fintype.card_fin n)
  have hB : (univ \ A).card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  have hab : (A.card : ℝ) + (univ \ A).card = n := by
    rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin, Nat.cast_sub hA]; ring
  have hpow : (n : ℝ) ^ ((k : ℝ) - 2 + p) = (n : ℝ) ^ (k - 1) * (n : ℝ) ^ p / n := by
    rw [← Base.rpow_split hn0 hk, eq_div_iff hn0.ne', ← Real.rpow_add_one hn0.ne']; congr 1; ring
  rw [S_odd hk, Base.F_mul hk p _ _ hn0 hab, hpow, sub_le_iff_le_add]
  have hsum : (k : ℝ) * (3 * K) * ((n : ℝ) ^ (k - 1) * (n : ℝ) ^ p / n) = ∑ j ∈ range k, 3 * K * ((n : ℝ) ^ (k - 1) * (n : ℝ) ^ p) / n := by
    rw [sum_const, card_range, nsmul_eq_mul]; ring
  rw [hsum, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  rw [mem_range] at hj
  rw [← sub_le_iff_le_add]
  have hpw : (n : ℝ) ^ (k - 1) = (n : ℝ) ^ j * (n : ℝ) ^ (k - 1 - j) := by rw [← pow_add]; congr 1; omega
  have ha : ((A.card : ℝ) / n) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · rw [div_le_one hn0]; exact_mod_cast hA
  have hg := Base.g_mem ha k j
  have hdiv : ∀ m r : ℕ, m ≤ n → (m : ℝ) ^ r / r.factorial ≤ (n : ℝ) ^ r := by
    intro m r hm
    have h2 : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
    have h3 : (m : ℝ) ≤ n := by exact_mod_cast hm
    exact (div_le_self (by positivity) h2).trans (by gcongr)
  have hch : ∀ m r : ℕ, m ≤ n → r ≤ k → (m : ℝ) ^ r / r.factorial - m.choose r ≤ K * (n : ℝ) ^ r / n := by
    intro m r hm hr
    have h1 := Base.choose_ge_div hm hn r
    have h2 : (r : ℝ) ^ 2 * (n : ℝ) ^ r / n ≤ K * (n : ℝ) ^ r / n := by
      have h3 : (r : ℝ) ≤ k := by exact_mod_cast hr
      have h4 : (r : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by gcongr
      have h5 : 0 ≤ |P| * k := by positivity
      gcongr; linarith
    linarith
  rw [hpw]
  refine Base.term_ge (by positivity) (choose_le _ _) (hdiv _ _ hB) (by positivity) (choose_le _ _) (hdiv _ _ hA) (by positivity)
    ?_ ?_ (hch _ _ hB (by omega)) (hch _ _ hA (by omega)) ?_
  · exact Real.rpow_le_rpow (by positivity) (Base.oddCodeg_le k _ _ j hn0 hab) (by linarith)
  · refine Real.rpow_le_rpow (mul_nonneg hg.1 hn0.le) ?_ (by linarith)
    nlinarith [hg.2]
  · have h1 := Base.oddCodeg_ge k _ _ j hn0 hj hab
    have h2 := Base.oddCodeg_le k _ _ j hn0 hab
    have h3 := rpow_sub_le (by positivity) h2 hp
    have h4 : g k j ((A.card : ℝ) / n) * n ≤ n := by nlinarith [hg.2]
    have h5 : (g k j ((A.card : ℝ) / n) * n) ^ (p - 1) ≤ (n : ℝ) ^ (p - 1) :=
      Real.rpow_le_rpow (mul_nonneg hg.1 hn0.le) h4 (by linarith)
    have h6 : (n : ℝ) ^ (p - 1) = (n : ℝ) ^ p / n := by rw [Real.rpow_sub_one hn0.ne']
    refine h3.trans ?_
    have h7 : p * (g k j ((A.card : ℝ) / n) * n) ^ (p - 1) * (g k j ((A.card : ℝ) / n) * n - (oddCodeg k A.card (univ \ A).card j : ℝ)) ≤
        |P| * (n : ℝ) ^ (p - 1) * k := by
      have h8 : p ≤ |P| := hpP.trans (le_abs_self P)
      have h9 : 0 ≤ (g k j ((A.card : ℝ) / n) * n) ^ (p - 1) := Real.rpow_nonneg (mul_nonneg hg.1 hn0.le) _
      have h10 : 0 ≤ (n : ℝ) ^ (p - 1) := by positivity
      refine mul_le_mul (mul_le_mul h8 h5 h9 (abs_nonneg _)) (by linarith) (by linarith) (by positivity)
    refine h7.trans ?_
    rw [h6]
    have h11 : 0 ≤ (n : ℝ) ^ p := by positivity
    have h12 : |P| * k ≤ K := by rw [hK]; have : 0 ≤ (k : ℝ) ^ 2 := by positivity
                                 linarith
    calc |P| * ((n : ℝ) ^ p / n) * k = (|P| * k) * (n : ℝ) ^ p / n := by ring
      _ ≤ K * (n : ℝ) ^ p / n := by gcongr

/-- The largest value over odd `k`-graphs. -/
theorem exists_odd_ge (hk : 3 ≤ k) (P : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 1 ≤ p → p ≤ P → ∀ n : ℕ, 1 ≤ n → ∃ A : Finset (Fin n),
    lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) - C * (n : ℝ) ^ ((k : ℝ) - 2 + p) ≤ (odd k A).S p := by
  obtain ⟨C₁, hC₁, h1⟩ := S_odd_ge (k := k) (by omega) P
  obtain ⟨C₂, hC₂, h2⟩ := F_lipschitz k P
  refine ⟨C₁ + C₂, by linarith, ?_⟩
  intro p hp hpP n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨a, ha, hF⟩ := exists_F_eq_lam (k := k) (by linarith : 0 < p)
  have hm : ⌊a * n⌋₊ ≤ n := by
    have : a * n ≤ n := by nlinarith [ha.2]
    exact Nat.floor_le_of_le this
  obtain ⟨A, _, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := ⌊a * n⌋₊) (by simpa using hm)
  refine ⟨A, le_trans ?_ (h1 p hp hpP n hn A)⟩
  have hf1 := Nat.floor_le (mul_nonneg ha.1 hn0.le)
  have hf2 := Nat.lt_floor_add_one (a * n)
  have ha' : ((A.card : ℝ) / n) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · rw [div_le_one hn0, hA]; exact_mod_cast hm
  have h3 : |a - (A.card : ℝ) / n| ≤ 1 / n := by
    have : a - (A.card : ℝ) / n = (a * n - ⌊a * n⌋₊) / n := by rw [hA]; field_simp
    rw [this, abs_of_nonneg (div_nonneg (by linarith) hn0.le)]
    gcongr; linarith
  have h4 := (le_abs_self _).trans (h2 p hp hpP a ha _ ha')
  rw [hF] at h4
  have h5 : C₂ * |a - (A.card : ℝ) / n| ≤ C₂ * (1 / n) := mul_le_mul_of_nonneg_left h3 hC₂.le
  have hpow : (n : ℝ) ^ ((k : ℝ) - 1 + p) = (n : ℝ) ^ ((k : ℝ) - 2 + p) * n := by
    rw [← Real.rpow_add_one hn0.ne']; congr 1; ring
  have h6 : 0 < (n : ℝ) ^ ((k : ℝ) - 2 + p) := by positivity
  have h7 : (lam k p - F k p ((A.card : ℝ) / n)) * ((n : ℝ) ^ ((k : ℝ) - 2 + p) * n) ≤ C₂ * (1 / n) * ((n : ℝ) ^ ((k : ℝ) - 2 + p) * n) :=
    mul_le_mul_of_nonneg_right (h4.trans h5) (by positivity)
  have h8 : C₂ * (1 / n) * ((n : ℝ) ^ ((k : ℝ) - 2 + p) * n) = C₂ * (n : ℝ) ^ ((k : ℝ) - 2 + p) := by field_simp
  rw [hpow]
  linarith

theorem asympOptimal_iff (hk : 3 ≤ k) {p : ℝ} (hp : 1 ≤ p) :
    AsympOptimal k p ↔ ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : KGraph k (Fin n), G.IndepNbhds →
      G.S p ≤ (lam k p + ε) * (n : ℝ) ^ ((k : ℝ) - 1 + p) := by
  have hl := lam_pos hk hp
  constructor
  · intro h ε hε
    obtain ⟨n₀, hn₀⟩ := h (ε / lam k p) (by positivity)
    refine ⟨max n₀ 1, fun n hn G hG => ?_⟩
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    obtain ⟨A, hA⟩ := hn₀ n ((le_max_left _ _).trans hn) G hG
    have h1 := S_odd_le (k := k) (by omega) hp A (by rw [Fintype.card_fin]; exact hn1)
    rw [Fintype.card_fin] at h1
    have ha : ((A.card : ℝ) / n) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one hn0]; exact_mod_cast (card_le_univ A).trans_eq (Fintype.card_fin n)
    have h2 := F_le_lam (k := k) (by linarith : 0 < p) ha
    have h3 : 0 < (n : ℝ) ^ ((k : ℝ) - 1 + p) := by positivity
    have h4 : (odd k A).S p ≤ lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) := h1.trans (mul_le_mul_of_nonneg_right h2 h3.le)
    calc G.S p ≤ (1 + ε / lam k p) * (odd k A).S p := hA
      _ ≤ (1 + ε / lam k p) * (lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p)) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (lam k p + ε) * (n : ℝ) ^ ((k : ℝ) - 1 + p) := by field_simp
  · intro h ε hε
    obtain ⟨C, hC, h1⟩ := exists_odd_ge hk p
    obtain ⟨n₀, hn₀⟩ := h (ε * lam k p / 2) (by positivity)
    obtain ⟨n₁, hn₁⟩ := exists_nat_ge ((1 + ε) * C / (ε * lam k p / 2))
    refine ⟨max (max n₀ n₁) 1, fun n hn G hG => ?_⟩
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hnn₀ : n₀ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    have hnn₁ : n₁ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    obtain ⟨A, hA⟩ := h1 p hp le_rfl n hn1
    refine ⟨A, (hn₀ n hnn₀ G hG).trans ?_⟩
    have h2 : (1 + ε) * C ≤ ε * lam k p / 2 * n := by
      rw [div_le_iff₀ (by positivity)] at hn₁
      have h3 : (n₁ : ℝ) ≤ n := by exact_mod_cast hnn₁
      have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ ε * lam k p / 2)
      linarith
    have hpow : (n : ℝ) ^ ((k : ℝ) - 1 + p) = (n : ℝ) ^ ((k : ℝ) - 2 + p) * n := by
      rw [← Real.rpow_add_one hn0.ne']; congr 1; ring
    have h6 : 0 < (n : ℝ) ^ ((k : ℝ) - 2 + p) := by positivity
    have h5 := mul_le_mul_of_nonneg_left h2 h6.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hA (by linarith : 0 ≤ 1 + ε))
    rw [hpow]
    nlinarith

end Powers
