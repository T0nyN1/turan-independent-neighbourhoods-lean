import Turan5.Local.Wrong

/-!
# Part (iii): deletion of the exceptional vertices

The paper replaces the vertices whose links are far from both prescribed links by clones. For `p = 1` it is enough to delete
them: `A₂`, `B₂`, `X` is a partition of the vertex set, `X` is the set of exceptional vertices, and `A' = A₂ ∪ X`. The 5-graph
without the vertices of `X` is compared with `O(A₂, B₂)` by part (ii). Every vertex of `X` lies in more edges of
`O(A', V \ A')` than of `G`, by part (i).
-/

namespace Turan5.Local

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The 5-graph without the edges that meet `X`. -/
def del (G : FiveGraph V) (X : Finset V) : FiveGraph V where
  edges := G.edges.filter fun e => Disjoint e X
  card_eq_five := fun e he => G.card_eq_five e (mem_filter.1 he).1

theorem del_indep {G : FiveGraph V} (hG : G.IndepNbhds) (X : Finset V) : (del G X).IndepNbhds := by
  intro T hT e he hs
  refine hG T hT e (mem_filter.1 he).1 fun v hv => ?_
  exact mem_nbhd.2 (mem_filter.1 (mem_nbhd.1 (hs hv))).1

/-! ### Changing the ranges of summation -/

omit [Fintype V] in
theorem step1 {S S' Y : Finset V} (h : S' ⊆ S ∪ Y) {g g' : V → ℝ} {M e n : ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hgM : ∀ x, g x ≤ M) (h' : ∀ x, g' x ≤ g x + e) (hS : (S'.card : ℝ) ≤ n) (he : 0 ≤ e) :
    ∑ x ∈ S', g' x ≤ ∑ x ∈ S, g x + (Y.card * M + n * e) := by
  have h1 : ∑ x ∈ S', g' x ≤ ∑ x ∈ S', g x + S'.card * e := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => h' x
  have h2 : ∑ x ∈ S', g x ≤ ∑ x ∈ S ∪ Y, g x :=
    Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ => hg0 x
  have h3 := Finset.sum_union_inter (s₁ := S) (s₂ := Y) (f := g)
  have h4 : 0 ≤ ∑ x ∈ S ∩ Y, g x := Finset.sum_nonneg fun x _ => hg0 x
  have h5 : ∑ x ∈ Y, g x ≤ Y.card * M := by
    rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ fun x _ => hgM x
  have h6 := mul_le_mul_of_nonneg_right hS he
  linarith

theorem transfer {S₁ S₂ S₃ S₄ T₁ T₂ T₃ T₄ Y : Finset V} (h₁ : T₁ ⊆ S₁ ∪ Y) (h₂ : T₂ ⊆ S₂ ∪ Y)
    (h₃ : T₃ ⊆ S₃ ∪ Y) (h₄ : T₄ ⊆ S₄ ∪ Y) (f : V → V → V → V → ℝ) (f0 : ∀ p q r s, 0 ≤ f p q r s)
    (f1 : ∀ p q r s, f p q r s ≤ 1) :
    ∑ p ∈ T₁, ∑ q ∈ T₂, ∑ r ∈ T₃, ∑ s ∈ T₄, f p q r s ≤
      ∑ p ∈ S₁, ∑ q ∈ S₂, ∑ r ∈ S₃, ∑ s ∈ S₄, f p q r s + 4 * Y.card * (Fintype.card V : ℝ) ^ 3 := by
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hY : (0 : ℝ) ≤ Y.card := Nat.cast_nonneg _
  have c : ∀ S : Finset V, (S.card : ℝ) ≤ n := card_le_n
  have sum_le : ∀ (S : Finset V) (g : V → ℝ) (M : ℝ), 0 ≤ M → (∀ x, g x ≤ M) → ∑ x ∈ S, g x ≤ n * M := by
    intro S g M hM hg
    refine (Finset.sum_le_card_nsmul _ _ _ fun x _ => hg x).trans ?_
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (c S) hM
  have n4 : ∀ p q r, 0 ≤ ∑ s ∈ S₄, f p q r s := fun p q r => Finset.sum_nonneg fun s _ => f0 p q r s
  have n3 : ∀ p q, 0 ≤ ∑ r ∈ S₃, ∑ s ∈ S₄, f p q r s := fun p q => Finset.sum_nonneg fun r _ => n4 p q r
  have n2 : ∀ p, 0 ≤ ∑ q ∈ S₂, ∑ r ∈ S₃, ∑ s ∈ S₄, f p q r s := fun p => Finset.sum_nonneg fun q _ => n3 p q
  have m4 : ∀ p q r, ∑ s ∈ S₄, f p q r s ≤ n * 1 := fun p q r => sum_le _ _ _ (by norm_num) fun s => f1 p q r s
  have m3 : ∀ p q, ∑ r ∈ S₃, ∑ s ∈ S₄, f p q r s ≤ n * (n * 1) := fun p q =>
    sum_le _ _ _ (by positivity) fun r => m4 p q r
  have m2 : ∀ p, ∑ q ∈ S₂, ∑ r ∈ S₃, ∑ s ∈ S₄, f p q r s ≤ n * (n * (n * 1)) := fun p =>
    sum_le _ _ _ (by positivity) fun q => m3 p q
  have k4 : ∀ p q r, ∑ s ∈ T₄, f p q r s ≤ ∑ s ∈ S₄, f p q r s + (Y.card * 1 + n * 0) := fun p q r =>
    step1 h₄ (f0 p q r) (f1 p q r) (fun s => by simp) (c _) le_rfl
  have k3 : ∀ p q, ∑ r ∈ T₃, ∑ s ∈ T₄, f p q r s ≤ ∑ r ∈ S₃, ∑ s ∈ S₄, f p q r s +
      (Y.card * (n * 1) + n * (Y.card * 1 + n * 0)) := fun p q =>
    step1 h₃ (n4 p q) (m4 p q) (k4 p q) (c _) (by positivity)
  have k2 : ∀ p, ∑ q ∈ T₂, ∑ r ∈ T₃, ∑ s ∈ T₄, f p q r s ≤ ∑ q ∈ S₂, ∑ r ∈ S₃, ∑ s ∈ S₄, f p q r s +
      (Y.card * (n * (n * 1)) + n * (Y.card * (n * 1) + n * (Y.card * 1 + n * 0))) := fun p =>
    step1 h₂ (n3 p) (m3 p) (k3 p) (c _) (by positivity)
  have k1 := step1 h₁ n2 m2 k2 (c _) (by positivity)
  refine k1.trans (le_of_eq ?_)
  ring

/-! ### Edges that meet `X` -/

theorem deg_le (G : FiveGraph V) (v : V) : (deg G v : ℝ) ≤ (Fintype.card V : ℝ) ^ 4 := by
  have h1 : deg G v ≤ (Fintype.card V).choose 4 := by
    rw [deg, ← card_lk G.card_eq_five, ← Finset.card_univ, ← Finset.card_powersetCard]
    exact Finset.card_le_card (filter_subset _ _)
  exact_mod_cast h1.trans (Nat.choose_le_pow _ _)

omit [Fintype V] in
theorem meet_le (G : FiveGraph V) (X : Finset V) {d : ℝ} (h : ∀ x ∈ X, (deg G x : ℝ) ≤ d) :
    ((G.edges.filter fun e => ¬ Disjoint e X).card : ℝ) ≤ X.card * d := by
  have h1 : (G.edges.filter fun e => ¬ Disjoint e X) ⊆ X.biUnion fun x => G.edges.filter fun e => x ∈ e := by
    intro e he
    obtain ⟨h1, h2⟩ := mem_filter.1 he
    obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.1 h2
    exact mem_biUnion.2 ⟨x, hx', mem_filter.2 ⟨h1, hx⟩⟩
  have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
  calc ((G.edges.filter fun e => ¬ Disjoint e X).card : ℝ) ≤ ∑ x ∈ X, (deg G x : ℝ) := by exact_mod_cast h2
    _ ≤ X.card • d := Finset.sum_le_card_nsmul _ _ _ h
    _ = _ := nsmul_eq_mul _ _

section
variable {A₂ B₂ X : Finset V} (h1 : Disjoint A₂ B₂) (h2 : Disjoint A₂ X) (h3 : Disjoint B₂ X)
  (hU : ∀ v, v ∈ A₂ ∨ v ∈ B₂ ∨ v ∈ X)
include h1 h2 h3 hU

theorem odd_del : (odd B₂ᶜ).edges.filter (fun e => Disjoint e X) = oddIn A₂ B₂ := by
  have d1 := Finset.disjoint_left.1 h1
  have d2 := Finset.disjoint_left.1 h2
  have d3 := Finset.disjoint_left.1 h3
  ext e
  rw [mem_filter, mem_odd', mem_oddIn, compl_compl]
  constructor
  · rintro ⟨h, hd⟩
    have hd := Finset.disjoint_left.1 hd
    have h4 : e ∩ B₂ᶜ = e ∩ A₂ := by
      ext v
      have := @d1 v; have := @hd v; have := hU v
      simp only [mem_inter, mem_compl]; tauto
    rw [h4] at h
    refine ⟨?_, h⟩
    have h5 : e = (e ∩ A₂) ∪ (e ∩ B₂) := by
      ext v
      have := @hd v; have := hU v
      simp only [mem_inter, mem_union]; tauto
    rw [h5, Finset.card_union_of_disjoint (h1.mono inter_subset_right inter_subset_right)]
    omega
  · rintro ⟨h5, h⟩
    have h6 : (e ∩ A₂) ∪ (e ∩ B₂) = e := by
      refine Finset.eq_of_subset_of_card_le (union_subset inter_subset_left inter_subset_left) ?_
      rw [Finset.card_union_of_disjoint (h1.mono inter_subset_right inter_subset_right)]
      omega
    have h7 : ∀ v ∈ e, v ∈ A₂ ∨ v ∈ B₂ := by
      intro v hv
      rw [← h6] at hv
      simp only [mem_inter, mem_union] at hv; tauto
    have h4 : e ∩ B₂ᶜ = e ∩ A₂ := by
      ext v
      have := @d1 v; have := h7 v
      simp only [mem_inter, mem_compl]; tauto
    rw [h4]
    refine ⟨h, Finset.disjoint_left.2 fun v hv hX => ?_⟩
    rcases h7 v hv with h | h
    · exact d2 h hX
    · exact d3 h hX

omit hU in
/-- A vertex `x ∈ X` lies in almost `(a³ b + a b³) / 6` edges of `O(A', V \ A')` that contain no other vertex of `X`. -/
theorem count_new {x : V} (hx : x ∈ X) :
    (B₂.card * (A₂.card : ℝ) ^ 3 + (B₂.card : ℝ) ^ 3 * A₂.card - 20 * (Fintype.card V : ℝ) ^ 3) / 6 ≤
      ((odd B₂ᶜ).edges.filter fun e => e ∩ X = {x}).card := by
  have d1 := Finset.disjoint_left.1 h1
  have d2 := Finset.disjoint_left.1 h2
  have d3 := Finset.disjoint_left.1 h3
  have hxA : x ∉ A₂ := fun h => d2 h hx
  have hxB : x ∉ B₂ := fun h => d3 h hx
  set P : Finset (Finset V) := (univ : Finset V).powersetCard 4 with hP
  have hP4 : ∀ e ∈ P, e.card = 4 := fun e he => (mem_powersetCard.1 he).2
  have c31 := count31 h1 P hP4
  have c13 := count13 h1 P hP4
  have pt : ∀ p q r s : V, 1 - χ[({x, p, q, r, s} : Finset V).card ≠ 5] ≤ χ[({p, q, r, s} : Finset V) ∈ P] := by
    intro p q r s
    by_cases h : ({x, p, q, r, s} : Finset V).card = 5
    · have h4 : ({p, q, r, s} : Finset V) ∈ P := by
        refine mem_powersetCard.2 ⟨subset_univ _, ?_⟩
        have := Finset.card_insert_le x ({p, q, r, s} : Finset V)
        have : ({p, q, r, s} : Finset V).card ≤ 4 := Finset.card_le_four
        omega
      rw [ite_eq_left h4]
      linarith [chi_nonneg (({x, p, q, r, s} : Finset V).card ≠ 5)]
    · rw [ite_eq_left h]
      linarith [chi_nonneg (({p, q, r, s} : Finset V) ∈ P)]
  have low : ∀ S₁ S₂ S₃ S₄ : Finset V, (S₁.card * (S₂.card * (S₃.card * S₄.card)) : ℝ) -
      10 * (Fintype.card V : ℝ) ^ 3 ≤ ∑ p ∈ S₁, ∑ q ∈ S₂, ∑ r ∈ S₃, ∑ s ∈ S₄, χ[({p, q, r, s} : Finset V) ∈ P] := by
    intro S₁ S₂ S₃ S₄
    have e1 := repeats x S₁ S₂ S₃ S₄ (card_le_n _) (card_le_n _) (card_le_n _) (card_le_n _)
    have e2 := Finset.sum_le_sum fun p (_ : p ∈ S₁) => Finset.sum_le_sum fun q (_ : q ∈ S₂) =>
      Finset.sum_le_sum fun r (_ : r ∈ S₃) => Finset.sum_le_sum fun s (_ : s ∈ S₄) => pt p q r s
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at e2
    linarith
  have l31 := low B₂ A₂ A₂ A₂
  have l13 := low B₂ B₂ B₂ A₂
  rw [c31] at l31
  rw [c13] at l13
  have h4 : (typ A₂ B₂ P 3 1).card + (typ A₂ B₂ P 1 3).card ≤
      ((odd B₂ᶜ).edges.filter fun e => e ∩ X = {x}).card := by
    rw [← Finset.card_union_of_disjoint]
    · have key : ∀ T ∈ typ A₂ B₂ P 3 1 ∪ typ A₂ B₂ P 1 3, ∀ v ∈ T, v ∈ A₂ ∨ v ∈ B₂ := by
        intro T hT v hv
        have h5 : T.card = 4 ∧ (T ∩ A₂).card + (T ∩ B₂).card = 4 := by
          rcases mem_union.1 hT with h | h
          · have := mem_typ.1 h; exact ⟨hP4 T this.1, by omega⟩
          · have := mem_typ.1 h; exact ⟨hP4 T this.1, by omega⟩
        have h6 : (T ∩ A₂) ∪ (T ∩ B₂) = T := by
          refine Finset.eq_of_subset_of_card_le (union_subset inter_subset_left inter_subset_left) ?_
          rw [Finset.card_union_of_disjoint (h1.mono inter_subset_right inter_subset_right)]
          omega
        rw [← h6] at hv
        simp only [mem_inter, mem_union] at hv; tauto
      refine Finset.card_le_card_of_injOn (fun T => insert x T) ?_ ?_
      · intro T hT
        have hT := mem_coe.1 hT
        have k := key T hT
        have hxT : x ∉ T := fun h => (k x h).elim hxA hxB
        refine mem_coe.2 (mem_filter.2 ⟨?_, ?_⟩)
        · rw [mem_odd', compl_compl]
          have e1 : insert x T ∩ B₂ᶜ = insert x (T ∩ A₂) := by
            ext v
            have := @d1 v; have := k v
            simp only [mem_inter, mem_insert, mem_compl]
            constructor
            · tauto
            · rintro (rfl | h)
              · exact ⟨Or.inl rfl, hxB⟩
              · tauto
          rw [e1, card_insert_of_notMem fun h => hxT (mem_inter.1 h).1, insert_inter_of_notMem hxB]
          rcases mem_union.1 hT with h | h
          · have := mem_typ.1 h; omega
          · have := mem_typ.1 h; omega
        · ext v
          have := k v; have := @d2 v; have := @d3 v
          simp only [mem_inter, mem_insert, mem_singleton]
          constructor
          · tauto
          · rintro rfl; exact ⟨Or.inl rfl, hx⟩
      · intro T hT T' hT' he
        have h5 : x ∉ T := fun h => (key T (mem_coe.1 hT) x h).elim hxA hxB
        have h6 : x ∉ T' := fun h => (key T' (mem_coe.1 hT') x h).elim hxA hxB
        have h7 : insert x T = insert x T' := he
        rw [← Finset.erase_insert h5, h7, Finset.erase_insert h6]
    · rw [Finset.disjoint_left]
      intro T h5 h6
      have := (mem_typ.1 h5).2; have := (mem_typ.1 h6).2
      omega
  have h5 : ((typ A₂ B₂ P 3 1).card : ℝ) + (typ A₂ B₂ P 1 3).card ≤
      ((odd B₂ᶜ).edges.filter fun e => e ∩ X = {x}).card := by exact_mod_cast h4
  rw [div_le_iff₀ (by norm_num)]
  nlinarith

omit hU in
/-- The edges of `O(A', V \ A')` that meet `X`. -/
theorem le_meet {d : ℝ} (hd : d ≤ (B₂.card * (A₂.card : ℝ) ^ 3 + (B₂.card : ℝ) ^ 3 * A₂.card -
      20 * (Fintype.card V : ℝ) ^ 3) / 6) :
    X.card * d ≤ ((odd B₂ᶜ).edges.filter fun e => ¬ Disjoint e X).card := by
  have h4 : (X.biUnion fun x => (odd B₂ᶜ).edges.filter fun e => e ∩ X = {x}) ⊆
      (odd B₂ᶜ).edges.filter fun e => ¬ Disjoint e X := by
    intro e he
    obtain ⟨x, hx, h⟩ := mem_biUnion.1 he
    obtain ⟨h5, h6⟩ := mem_filter.1 h
    refine mem_filter.2 ⟨h5, Finset.not_disjoint_iff.2 ⟨x, ?_, hx⟩⟩
    have : x ∈ e ∩ X := h6 ▸ mem_singleton_self x
    exact (mem_inter.1 this).1
  have h5 := Finset.card_le_card h4
  rw [Finset.card_biUnion] at h5
  · calc X.card * d = X.card • d := (nsmul_eq_mul _ _).symm
      _ ≤ ∑ x ∈ X, (((odd B₂ᶜ).edges.filter fun e => e ∩ X = {x}).card : ℝ) :=
          Finset.card_nsmul_le_sum _ _ _ fun x hx => hd.trans (count_new h1 h2 h3 hx)
      _ ≤ _ := by exact_mod_cast h5
  · intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro e h6 h7
    have h6 := (mem_filter.1 h6).2
    have h7 := (mem_filter.1 h7).2
    rw [h6] at h7
    exact hxy (Finset.singleton_injective h7)

/-- The final count. -/
theorem final_count (G : FiveGraph V) {c₁ c₂ : ℝ}
    (H : 10 * (((del G X).edges \ oddIn A₂ B₂).card : ℝ) ≤ 9 * (oddIn A₂ B₂ \ (del G X).edges).card)
    (hX : ∀ x ∈ X, (deg G x : ℝ) ≤ c₁)
    (hd : c₁ + c₂ ≤ (B₂.card * (A₂.card : ℝ) ^ 3 + (B₂.card : ℝ) ^ 3 * A₂.card -
      20 * (Fintype.card V : ℝ) ^ 3) / 6)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 20) (hc2 : c * (2 * (Fintype.card V : ℝ) ^ 4) ≤ c₂) :
    c * dist G (odd B₂ᶜ) ≤ ((odd B₂ᶜ).edges.card : ℝ) - G.edges.card := by
  have hO := odd_del h1 h2 h3 hU
  set O := (odd B₂ᶜ).edges with hOdef
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ) with hn
  have e1 : ((G.edges.filter fun e => Disjoint e X).card : ℝ) + (G.edges.filter fun e => ¬ Disjoint e X).card =
      G.edges.card := by exact_mod_cast Finset.card_filter_add_card_filter_not (s := G.edges) fun e => Disjoint e X
  have e2 : ((O.filter fun e => Disjoint e X).card : ℝ) + (O.filter fun e => ¬ Disjoint e X).card =
      O.card := by exact_mod_cast Finset.card_filter_add_card_filter_not (s := O) fun e => Disjoint e X
  rw [hO] at e2
  have e3 : (G.edges.filter fun e => Disjoint e X) = (del G X).edges := rfl
  rw [e3] at e1
  set E := (del G X).edges with hE
  have m1 := meet_le G X hX
  have m2 := le_meet h1 h2 h3 hd
  have m3 := meet_le G X fun x _ => deg_le G x
  have m4 := meet_le (odd B₂ᶜ) X fun x _ => deg_le (odd B₂ᶜ) x
  rw [← hn] at m3 m4
  have s1 : ((E \ oddIn A₂ B₂).card : ℝ) + (E ∩ oddIn A₂ B₂).card = E.card := by
    exact_mod_cast Finset.card_sdiff_add_card_inter E (oddIn A₂ B₂)
  have s2 : ((oddIn A₂ B₂ \ E).card : ℝ) + (E ∩ oddIn A₂ B₂).card = (oddIn A₂ B₂).card := by
    rw [Finset.inter_comm]
    exact_mod_cast Finset.card_sdiff_add_card_inter (oddIn A₂ B₂) E
  have hdist : (dist G (odd B₂ᶜ) : ℝ) ≤ (E \ oddIn A₂ B₂).card + (oddIn A₂ B₂ \ E).card +
      ((G.edges.filter fun e => ¬ Disjoint e X).card + (O.filter fun e => ¬ Disjoint e X).card) := by
    have h4 : symmDiff G.edges O ⊆ ((E \ oddIn A₂ B₂) ∪ (oddIn A₂ B₂ \ E)) ∪
        ((G.edges.filter fun e => ¬ Disjoint e X) ∪ (O.filter fun e => ¬ Disjoint e X)) := by
      intro e he
      rw [← hO, ← e3]
      simp only [Finset.mem_symmDiff, mem_union, mem_sdiff, mem_filter] at he ⊢
      tauto
    have h5 := (Finset.card_le_card h4).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)))
    exact_mod_cast h5
  have hk : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
  have b1 := mul_le_mul_of_nonneg_left hc2 hk
  have b2 := mul_le_mul_of_nonneg_left hdist hc0
  have w0 : (0 : ℝ) ≤ (E \ oddIn A₂ B₂).card := Nat.cast_nonneg _
  have w1 : (0 : ℝ) ≤ (oddIn A₂ B₂ \ E).card := Nat.cast_nonneg _
  have b3 := mul_le_mul_of_nonneg_right hc1 (add_nonneg w0 w1)
  have b4 := mul_le_mul_of_nonneg_left (add_le_add m3 m4) hc0
  nlinarith

end

end Turan5.Local
