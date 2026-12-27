import PowersFive.Steps
import Powers.Local.MargBound

/-!
# Local comparison for 5-graphs: deletion of vertices, small counts

`V` is the vertex set, `n = |V|`. A partition is given by a set `R` and a set `X` of deleted vertices: the parts are `R \ X` and `(V \ R) \ X`.
General lemmas on powers and counts are those of `Powers/Local/Basic.lean`.
-/

namespace PowersFive.Local

open Finset Powers
open Powers.Local (card_meet typ_add typ_insert_mem typ_insert_notMem)

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The 4-sets. -/
abbrev quad (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset V) := (univ : Finset V).powersetCard 4

theorem mem_quad {T : Finset V} : T ∈ quad V ↔ T.card = 4 := by simp [quad]

/-! ## Deletion of vertices -/

/-- The 5-graph without the edges that meet `X`. -/
def del (G : KGraph 5 V) (X : Finset V) : KGraph 5 V where
  edges := G.edges.filter fun e => Disjoint e X
  card_eq := fun e he => G.card_eq e (mem_filter.1 he).1

theorem mem_del {G : KGraph 5 V} {X e : Finset V} : e ∈ (del G X).edges ↔ e ∈ G.edges ∧ Disjoint e X := mem_filter

theorem del_indep {G : KGraph 5 V} (hG : G.IndepNbhds) (X : Finset V) : (del G X).IndepNbhds := by
  intro T hT e he hs
  exact hG T hT e (mem_del.1 he).1 fun v hv => mem_nbhd.2 (mem_del.1 (mem_nbhd.1 (hs hv))).1

theorem nbhd_del (G : KGraph 5 V) {X T : Finset V} (hT : Disjoint T X) : (del G X).nbhd T = G.nbhd T \ X := by
  ext v
  rw [mem_nbhd, mem_del, mem_sdiff, mem_nbhd, disjoint_insert_left]
  tauto

theorem nbhd_del_empty (G : KGraph 5 V) {X T : Finset V} (hT : ¬ Disjoint T X) : (del G X).nbhd T = ∅ := by
  ext v
  rw [mem_nbhd, mem_del, disjoint_insert_left]
  simp [hT]

theorem del_empty (G : KGraph 5 V) : del G ∅ = G := by
  ext e; simp [mem_del]

theorem notMem_of_nbhd (G : KGraph 5 V) {T : Finset V} (hT : T.card = 4) {v : V} (hv : v ∈ G.nbhd T) : v ∉ T :=
  notMem_of_mem_nbhd (by omega) hv

/-! ## Odd 5-graphs -/

theorem mem_odd5 {A e : Finset V} : e ∈ (odd 5 A).edges ↔ e.card = 5 ∧ Odd (typ A e) ∧ typ A e < 5 := by
  simp [odd, typ, mem_filter, mem_powersetCard]

/-- The neighbourhoods in the odd 5-graph without `X`. -/
theorem nbhd_del_odd (R : Finset V) {X T : Finset V} (hT : T.card = 4) (hTX : Disjoint T X) :
    (del (odd 5 R) X).nbhd T = if Odd (typ R T) then (R \ X) \ T else if typ R T = 4 then ∅ else ((univ \ R) \ X) \ T := by
  have h := typ_add R T
  rw [nbhd_del _ hTX, nbhd_odd R (by omega : T.card + 1 = 5)]
  split_ifs with h1 h2 h3 h4
  · ext v; simp only [mem_sdiff]; tauto
  · omega
  · ext v; simp only [mem_sdiff, mem_univ, true_and]; tauto
  · simp
  · omega

/-! ## Counts -/

theorem card_quad_mem (x : V) : ((quad V).filter fun T => x ∈ T).card ≤ Fintype.card V ^ 3 := by
  have h := card_meet ({x} : Finset V) 3
  rw [card_singleton, one_mul] at h
  refine le_trans (card_le_card fun T hT => ?_) h
  rw [mem_filter] at hT ⊢
  exact ⟨hT.1, by simpa using hT.2⟩

theorem card_quad_le : (quad V).card ≤ Fintype.card V ^ 4 := by
  rw [card_powersetCard]; exact Nat.choose_le_pow _ _

/-- The 4-sets of type `j` that avoid `v` and `X` and do not form an edge with `v`. -/
def mis (G : KGraph 5 V) (R X : Finset V) (j : ℕ) (v : V) : ℕ :=
  ((quad V).filter fun T => typ R T = j ∧ Disjoint T X ∧ v ∉ T ∧ insert v T ∉ G.edges).card

/-- The 5-graph of the edges of `H` that are not edges of `G`. -/
def lost (H G : KGraph 5 V) : KGraph 5 V := ⟨H.edges \ G.edges, fun e he => H.card_eq e (mem_sdiff.1 he).1⟩

theorem nbhd_lost (H G : KGraph 5 V) (T : Finset V) : (lost H G).nbhd T = H.nbhd T \ G.nbhd T := by
  ext v; rw [mem_nbhd, mem_sdiff (s := H.nbhd T), mem_nbhd, mem_nbhd]; exact mem_sdiff

theorem ne_lost_le (H G : KGraph 5 V) (A : Finset V) (i : ℕ) : (lost H G).ne A i ≤ dist G H := by
  refine card_le_card fun e he => ?_
  obtain ⟨h1, h2⟩ := mem_sdiff.1 (mem_filter.1 he).1
  exact mem_symmDiff.2 (Or.inr ⟨h1, h2⟩)

/-- Double counting of pairs. -/
theorem sum_mis (G : KGraph 5 V) (A S : Finset V) (j : ℕ) :
    ∑ v ∈ S, mis G A ∅ j v = ∑ T ∈ (quad V).filter (fun T => typ A T = j), (S.filter fun v => v ∉ T ∧ insert v T ∉ G.edges).card := by
  unfold mis
  simp only [card_filter]
  rw [sum_comm]
  rw [sum_filter]
  refine sum_congr rfl fun T _ => ?_
  split_ifs with h
  · refine sum_congr rfl fun v _ => ?_
    simp [h]
  · simp [h]

/-- The missing sets with one vertex outside of `A`, through their vertices in `A`. -/
theorem sum_mis_A (G : KGraph 5 V) (A : Finset V) : ∑ v ∈ A, mis G A ∅ 1 v ≤ 4 * dist G (odd 5 A) := by
  rw [sum_mis]
  have h1 := sum_codeg_A (lost (odd 5 A) G) (by norm_num) A 1
  refine le_trans (le_trans (sum_le_sum fun T hT => card_le_card fun v hv => ?_) h1.le) (Nat.mul_le_mul_left _ (ne_lost_le _ _ _ _))
  obtain ⟨h2, h3, h4⟩ := mem_filter.1 hv
  obtain ⟨h5, h6⟩ := mem_filter.1 hT
  rw [nbhd_lost, mem_inter, mem_sdiff, mem_nbhd, mem_nbhd]
  refine ⟨⟨mem_odd5.2 ⟨by rw [card_insert_of_notMem h3, mem_quad.1 h5], ?_⟩, h4⟩, h2⟩
  rw [typ_insert_mem h2, h6]; decide

/-- The missing sets with one vertex outside of `A`, through this vertex. -/
theorem sum_mis_B (G : KGraph 5 V) (A : Finset V) : ∑ v ∈ univ \ A, mis G A ∅ 0 v ≤ dist G (odd 5 A) := by
  rw [sum_mis]
  have h1 := sum_codeg_B (lost (odd 5 A) G) (by norm_num) A 0
  refine le_trans (le_trans (sum_le_sum fun T hT => card_le_card fun v hv => ?_) h1.le) ?_
  · obtain ⟨h2, h3, h4⟩ := mem_filter.1 hv
    have h2 := (mem_sdiff.1 h2).2
    obtain ⟨h5, h6⟩ := mem_filter.1 hT
    rw [nbhd_lost, mem_sdiff, mem_sdiff, mem_nbhd, mem_nbhd]
    refine ⟨⟨mem_odd5.2 ⟨by rw [card_insert_of_notMem h3, mem_quad.1 h5], ?_⟩, h4⟩, h2⟩
    rw [typ_insert_notMem h2 h3, h6]; decide
  · rw [zero_add, one_mul]; exact ne_lost_le _ _ _ _

theorem sum_card_diff (G H : KGraph 5 V) : ∑ T ∈ quad V, (symmDiff (G.nbhd T) (H.nbhd T)).card = 5 * dist G H := by
  let D : KGraph 5 V := ⟨symmDiff G.edges H.edges, fun e he => by
    rcases mem_symmDiff.1 he with h | h
    · exact G.card_eq e h.1
    · exact H.card_eq e h.1⟩
  have h := sum_nbhd D (by norm_num) fun _ _ => (1 : ℝ)
  have h1 : ∀ T, D.nbhd T = symmDiff (G.nbhd T) (H.nbhd T) := by
    intro T; ext v
    rw [mem_nbhd, mem_symmDiff (s := G.nbhd T), mem_nbhd, mem_nbhd]; exact mem_symmDiff
  have h2 : ∑ e ∈ D.edges, ∑ v ∈ e, (1 : ℝ) = 5 * dist G H := by
    have : ∀ e ∈ D.edges, ∑ v ∈ e, (1 : ℝ) = 5 := fun e he => by rw [sum_const, D.card_eq e he]; norm_num
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_comm]; rfl
  rw [h2] at h
  simp only [sum_const, nsmul_eq_mul, mul_one, h1] at h
  exact_mod_cast h

/-- Lower bound for the number of 4-sets. -/
theorem choose_four_ge {z : ℕ} {t : ℝ} (ht : 6 ≤ t) (h : t < z) : t ^ 4 / 384 < (z.choose 4 : ℝ) := by
  have h2 : 3 ≤ z := by
    have : (6 : ℝ) < z := lt_of_le_of_lt ht h
    exact_mod_cast (show (3 : ℝ) ≤ z by linarith)
  have h3 : (z.choose 4 : ℝ) = z * (z - 1) * (z - 2) * (z - 3) / 24 := by
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' h2
    rw [Nat.cast_choose_eq_ascPochhammer_div]
    simp [ascPochhammer, Nat.factorial]
    ring
  have h4 : t / 2 < z - 3 := by linarith
  have h5 : (t / 2) ^ 4 < (z - 3 : ℝ) ^ 4 := pow_lt_pow_left₀ h4 (by linarith) (by norm_num)
  have h6 : (z - 3 : ℝ) ^ 4 ≤ z * (z - 1) * (z - 2) * (z - 3) := by
    have h0 : 0 ≤ (z : ℝ) - 3 := by linarith
    have e : (z - 3 : ℝ) ^ 4 = (z - 3) * (z - 3) * (z - 3) * (z - 3) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ h0
    refine mul_le_mul (mul_le_mul (by linarith) (by linarith) h0 (by linarith)) (by linarith) h0 (mul_nonneg (by linarith) (by linarith))
  rw [h3]
  have h7 : (t / 2) ^ 4 = t ^ 4 / 16 := by ring
  linarith

/-- The 4-subsets in `R` of a neighbourhood are missing in the links of its vertices. -/
theorem few {G : KGraph 5 V} (hG : G.IndepNbhds) {R X T Z : Finset V} {z : V} (hT : T.card = 4) (hz : z ∈ G.nbhd T)
    (hZ : Z ⊆ G.nbhd T) (hzZ : z ∉ Z) (hZR : Z ⊆ R) (hZX : Disjoint Z X) : Z.card.choose 4 ≤ mis G R X 0 z := by
  rw [← card_powersetCard]
  refine card_le_card fun T' hT' => ?_
  obtain ⟨h1, h2⟩ := mem_powersetCard.1 hT'
  refine mem_filter.2 ⟨mem_quad.2 h2, ?_, disjoint_of_subset_left h1 hZX, fun h => hzZ (h1 h), fun he =>
    hG T (by omega) _ he (insert_subset hz (h1.trans hZ))⟩
  unfold typ; rw [card_eq_zero, sdiff_eq_empty_iff_subset]; exact h1.trans hZR

/-- The number of 4-sets of type `j` that avoid `X`. -/
theorem card_typ_sub (R X : Finset V) (j i : ℕ) (hij : j + i = 4) :
    ((quad V).filter fun T => typ R T = j ∧ Disjoint T X).card = ((univ \ R) \ X).card.choose j * (R \ X).card.choose i := by
  rw [← card_powersetCard, ← card_powersetCard, ← card_product]
  refine card_nbij' (fun T => (T \ R, T ∩ R)) (fun q => q.1 ∪ q.2) ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨h3, h4, h2⟩ := mem_filter.1 (mem_coe.1 hT)
    have h5 := typ_add R T
    rw [mem_quad.1 h3, h4] at h5
    refine mem_coe.2 (mem_product.2 ⟨mem_powersetCard.2 ⟨fun v hv => ?_, h4⟩,
      mem_powersetCard.2 ⟨fun v hv => ?_, by dsimp only; omega⟩⟩)
    · exact mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hv).2⟩, disjoint_left.1 h2 (mem_sdiff.1 hv).1⟩
    · exact mem_sdiff.2 ⟨(mem_inter.1 hv).2, disjoint_left.1 h2 (mem_inter.1 hv).1⟩
  · rintro ⟨S, S'⟩ hq
    obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 hq)
    obtain ⟨h3, h4⟩ := mem_powersetCard.1 h1
    obtain ⟨h5, h6⟩ := mem_powersetCard.1 h2
    dsimp only at h3 h4 h5 h6 ⊢
    have h3' : ∀ v ∈ S, v ∉ R ∧ v ∉ X := fun v hv => by have := h3 hv; simp only [mem_sdiff, mem_univ, true_and] at this; exact this
    have h5' : ∀ v ∈ S', v ∈ R ∧ v ∉ X := fun v hv => mem_sdiff.1 (h5 hv)
    have h7 : Disjoint S S' := disjoint_left.2 fun v hv hv' => (h3' v hv).1 (h5' v hv').1
    have h8 : (S ∪ S') \ R = S := by
      ext v; simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact absurd (h5' v h).1 h'
      · exact fun h => ⟨Or.inl h, (h3' v h).1⟩
    refine mem_coe.2 (mem_filter.2 ⟨mem_quad.2 (by rw [card_union_of_disjoint h7]; omega), ?_, ?_⟩)
    · unfold typ; rw [h8, h4]
    · refine disjoint_left.2 fun v hv hX => ?_
      rcases mem_union.1 hv with h | h
      · exact (h3' v h).2 hX
      · exact (h5' v h).2 hX
  · intro T _
    exact sdiff_union_inter T R
  · rintro ⟨S, S'⟩ hq
    obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 hq)
    have h3 := (mem_powersetCard.1 h1).1
    have h5 := (mem_powersetCard.1 h2).1
    dsimp only at h3 h5 ⊢
    have h3' : ∀ v ∈ S, v ∉ R := fun v hv => (mem_sdiff.1 (mem_sdiff.1 (h3 hv)).1).2
    have h5' : ∀ v ∈ S', v ∈ R := fun v hv => (mem_sdiff.1 (h5 hv)).1
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ext v <;> simp only [mem_sdiff, mem_inter, mem_union]
    · constructor
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact absurd (h5' v h) h'
      · exact fun h => ⟨Or.inl h, h3' v h⟩
    · constructor
      · rintro ⟨h | h, h'⟩
        · exact absurd h' (h3' v h)
        · exact h
      · exact fun h => ⟨Or.inr h, h5' v h⟩

/-- A 4-set of type `j` that belongs to the links of all five vertices of `e`. -/
theorem exists_common (G : KGraph 5 V) (R X e : Finset V) (he : e.card = 5) (j : ℕ)
    (h : ∑ v ∈ e, mis G R X j v + 5 * Fintype.card V ^ 3 < ((quad V).filter fun T => typ R T = j ∧ Disjoint T X).card) :
    ∃ T ∈ quad V, ∀ v ∈ e, insert v T ∈ G.edges := by
  by_contra hc
  push Not at hc
  have h1 : ((quad V).filter fun T => typ R T = j ∧ Disjoint T X) ⊆
      (e.biUnion fun v => (quad V).filter fun T => typ R T = j ∧ Disjoint T X ∧ v ∉ T ∧ insert v T ∉ G.edges) ∪
        e.biUnion fun v => (quad V).filter fun T => v ∈ T := by
    intro T hT
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hT
    obtain ⟨v, hv, hv'⟩ := hc T h1
    by_cases hvT : v ∈ T
    · exact mem_union_right _ (mem_biUnion.2 ⟨v, hv, mem_filter.2 ⟨h1, hvT⟩⟩)
    · exact mem_union_left _ (mem_biUnion.2 ⟨v, hv, mem_filter.2 ⟨h1, h2, h3, hvT, hv'⟩⟩)
  have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))
  have h3 : ∑ v ∈ e, ((quad V).filter fun T => v ∈ T).card ≤ 5 * Fintype.card V ^ 3 := by
    refine (sum_le_card_nsmul e _ _ fun v _ => card_quad_mem v).trans ?_
    rw [he, smul_eq_mul]
  exact absurd (lt_of_le_of_lt (Nat.add_le_add_left h3 _) h) (not_lt.2 h2)

theorem sum_typ (A : Finset V) (S : Finset (Finset V)) (hS : ∀ T ∈ S, T.card = 4) (f : Finset V → ℝ) :
    ∑ T ∈ S, f T = ∑ T ∈ S.filter (fun T => typ A T = 0), f T + ∑ T ∈ S.filter (fun T => typ A T = 1), f T +
      ∑ T ∈ S.filter (fun T => typ A T = 2), f T + ∑ T ∈ S.filter (fun T => typ A T = 3), f T +
        ∑ T ∈ S.filter (fun T => typ A T = 4), f T := by
  have h : ∀ T ∈ S, typ A T ∈ range 5 := fun T hT => by
    have := typ_add A T
    rw [hS T hT] at this
    rw [mem_range]; omega
  rw [← sum_fiberwise_of_maps_to h f]
  simp [sum_range_succ]

end PowersFive.Local
