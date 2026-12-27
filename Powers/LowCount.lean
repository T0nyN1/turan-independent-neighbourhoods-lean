import Powers.Hinge

/-!
# Counting for `1 ≤ p ≤ 8/5`: sums over ordered triples

`N x y z` is the neighbourhood of `{x, y, z}`, empty if the vertices are not distinct, so there are no error terms.
-/

namespace Powers.Low

open Finset Powers.Hinges

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {N : V → V → V → Finset V} {A : Finset V}

/-- Two bounds, one of them on a subset. -/
theorem level {ι : Type*} [DecidableEq ι] {I J : Finset ι} (hJ : J ⊆ I) {f : ι → ℝ} {M M' : ℝ} (h1 : ∀ i ∈ I, f i ≤ M) (h2 : ∀ i ∈ J, f i ≤ M') :
    ∑ i ∈ I, f i ≤ ((I.card : ℝ) - J.card) * M + J.card * M' := by
  rw [← sum_sdiff hJ]
  have e1 := sum_le_card_nsmul (I \ J) f M fun i hi => h1 i (mem_sdiff.1 hi).1
  have e2 := sum_le_card_nsmul J f M' h2
  rw [nsmul_eq_mul] at e1 e2
  have e3 : ((I \ J).card : ℝ) = I.card - J.card := by rw [card_sdiff_of_subset hJ, Nat.cast_sub (card_le_card hJ)]
  rw [e3] at e1
  linarith

theorem level2 {P Q P' Q' : Finset V} (hP : P' ⊆ P) (hQ : Q' ⊆ Q) {f : V → V → ℝ} {M M' : ℝ} (h1 : ∀ y ∈ P, ∀ z ∈ Q, f y z ≤ M)
    (h2 : ∀ y ∈ P', ∀ z ∈ Q', f y z ≤ M') :
    ∑ y ∈ P, ∑ z ∈ Q, f y z ≤ ((P.card : ℝ) * Q.card - P'.card * Q'.card) * M + P'.card * Q'.card * M' := by
  have := level (I := P ×ˢ Q) (J := P' ×ˢ Q') (product_subset_product hP hQ) (f := fun x => f x.1 x.2) (M := M) (M' := M')
    (fun i hi => h1 _ (mem_product.1 hi).1 _ (mem_product.1 hi).2) (fun i hi => h2 _ (mem_product.1 hi).1 _ (mem_product.1 hi).2)
  rw [sum_product, card_product, card_product] at this
  exact_mod_cast this

theorem level3 {P Q R P' Q' R' : Finset V} (hP : P' ⊆ P) (hQ : Q' ⊆ Q) (hR : R' ⊆ R) {f : V → V → V → ℝ} {M M' : ℝ}
    (h1 : ∀ x ∈ P, ∀ y ∈ Q, ∀ z ∈ R, f x y z ≤ M) (h2 : ∀ x ∈ P', ∀ y ∈ Q', ∀ z ∈ R', f x y z ≤ M') :
    ∑ x ∈ P, ∑ y ∈ Q, ∑ z ∈ R, f x y z ≤ ((P.card : ℝ) * Q.card * R.card - P'.card * Q'.card * R'.card) * M + P'.card * Q'.card * R'.card * M' := by
  have := level (I := P ×ˢ Q ×ˢ R) (J := P' ×ˢ Q' ×ˢ R') (product_subset_product hP (product_subset_product hQ hR))
    (f := fun x => f x.1 x.2.1 x.2.2) (M := M) (M' := M')
    (fun i hi => h1 _ (mem_product.1 hi).1 _ (mem_product.1 (mem_product.1 hi).2).1 _ (mem_product.1 (mem_product.1 hi).2).2)
    (fun i hi => h2 _ (mem_product.1 hi).1 _ (mem_product.1 (mem_product.1 hi).2).1 _ (mem_product.1 (mem_product.1 hi).2).2)
  rw [sum_product, sum_congr rfl fun x _ => sum_product _ _ _, card_product, card_product, card_product, card_product] at this
  push_cast at this
  simp only [← mul_assoc] at this
  exact this

/-- The sum of a symmetric function of pairs. -/
theorem split2 (A : Finset V) (f : V → V → ℝ) (h : ∀ x y, f x y = f y x) :
    ∑ x, ∑ y, f x y = ∑ x ∈ A, ∑ y ∈ A, f x y + 2 * ∑ x ∈ A, ∑ y ∈ Aᶜ, f x y + ∑ x ∈ Aᶜ, ∑ y ∈ Aᶜ, f x y := by
  have e : ∑ x ∈ Aᶜ, ∑ y ∈ A, f x y = ∑ x ∈ A, ∑ y ∈ Aᶜ, f x y := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => h _ _
  rw [← sum_add_sum_compl A fun x => ∑ y, f x y]
  simp only [← sum_add_sum_compl A fun y => f _ y, sum_add_distrib]
  rw [e]
  ring

/-- The sum of a symmetric function of triples. -/
theorem split3 (A : Finset V) (f : V → V → V → ℝ) (h : ∀ x y z, f x y z = f y x z) (h' : ∀ x y z, f x y z = f x z y) :
    ∑ x, ∑ y, ∑ z, f x y z = ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, f x y z + 3 * ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ Aᶜ, f x y z +
      3 * ∑ x ∈ A, ∑ y ∈ Aᶜ, ∑ z ∈ Aᶜ, f x y z + ∑ x ∈ Aᶜ, ∑ y ∈ Aᶜ, ∑ z ∈ Aᶜ, f x y z := by
  have e1 : ∑ x ∈ Aᶜ, ∑ y ∈ A, ∑ z ∈ A, f x y z = ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ Aᶜ, f x y z := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [h, h']
  have e2 : ∑ x ∈ Aᶜ, ∑ y ∈ A, ∑ z ∈ Aᶜ, f x y z = ∑ x ∈ A, ∑ y ∈ Aᶜ, ∑ z ∈ Aᶜ, f x y z := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => h _ _ _
  rw [← sum_add_sum_compl A fun x => ∑ y, ∑ z, f x y z]
  simp only [split2 A (f _) (h' _), sum_add_distrib, ← mul_sum]
  rw [e1, e2]
  ring

theorem card_inter_sum (S Q : Finset V) : ((S ∩ Q).card : ℝ) = ∑ w ∈ Q, if w ∈ S then 1 else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter, inter_comm]

/-- Each edge is counted from two of its vertices. -/
theorem swap (h : Nb N A) (x y : V) (P Q : Finset V) : ∑ z ∈ P, ((N x y z ∩ Q).card : ℝ) = ∑ w ∈ Q, ((N x y w ∩ P).card : ℝ) := by
  simp only [card_inter_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun z _ => ?_
  simp only [mem_34 h x y z w]

/-- The edges with one vertex in `B`. -/
theorem edges_one (h : Nb N A) : ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, ((N x y z ∩ Aᶜ).card : ℝ) = ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ Aᶜ, ((N x y z ∩ A).card : ℝ) :=
  sum_congr rfl fun x _ => sum_congr rfl fun y _ => swap h x y A Aᶜ

/-- The edges with two vertices in `B`. -/
theorem edges_two (h : Nb N A) : ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ Aᶜ, ((N x y z ∩ Aᶜ).card : ℝ) = ∑ x ∈ A, ∑ y ∈ Aᶜ, ∑ z ∈ Aᶜ, ((N x y z ∩ A).card : ℝ) := by
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← swap h x z A Aᶜ]
  exact sum_congr rfl fun y _ => by rw [h.s23]

/-- Triples inside a neighbourhood have a small neighbourhood. -/
theorem inside (h : Nb N A) {α β γ x y z : V} (hx : x ∈ N α β γ) (hy : y ∈ N α β γ) (hz : z ∈ N α β γ) :
    ((N x y z ∩ A).card : ℝ) ≤ A.card - (N α β γ ∩ A).card ∧ ((N x y z ∩ Aᶜ).card : ℝ) ≤ Aᶜ.card - (N α β γ ∩ Aᶜ).card := by
  have hd := h.dj hx hy hz
  have aux : ∀ Q : Finset V, ((N x y z ∩ Q).card : ℝ) ≤ Q.card - (N α β γ ∩ Q).card := fun Q => by
    have h1 : Disjoint (N x y z ∩ Q) (N α β γ ∩ Q) := hd.mono inter_subset_left inter_subset_left
    have h2 := card_le_card (union_subset (inter_subset_right (s₁ := N x y z) (s₂ := Q)) (inter_subset_right (s₁ := N α β γ) (s₂ := Q)))
    rw [card_union_of_disjoint h1] at h2
    have h3 : (((N x y z ∩ Q).card : ℝ) + (N α β γ ∩ Q).card) ≤ Q.card := by exact_mod_cast h2
    linarith
  exact ⟨aux A, aux Aᶜ⟩

/-- The three kinds of edges at a vertex `w ∈ N(S) ∩ A`, as ordered triples: one, two or three further vertices in `B`. -/
theorem degree (h : Nb N A) {α β γ w : V} (hw : w ∈ N α β γ) (hwA : w ∈ A) :
    ∃ e₁ e₂ e₃ : ℝ, 0 ≤ e₁ ∧ 0 ≤ e₂ ∧ 0 ≤ e₃ ∧
      ∑ y ∈ A, ∑ z ∈ A, ((N w y z).card : ℝ) = e₁ ∧ ∑ y ∈ A, ∑ z ∈ Aᶜ, ((N w y z).card : ℝ) = e₁ + e₂ ∧
      ∑ y ∈ Aᶜ, ∑ z ∈ Aᶜ, ((N w y z).card : ℝ) = e₂ + e₃ ∧
      e₁ + e₂ ≤ (A.card : ℝ) * Aᶜ.card * A.card - (N α β γ ∩ A).card * (N α β γ ∩ Aᶜ).card * ((N α β γ ∩ A).card + (N α β γ ∩ Aᶜ).card - Aᶜ.card) ∧
      e₂ ≤ (A.card : ℝ) * Aᶜ.card * Aᶜ.card - (N α β γ ∩ A).card * (N α β γ ∩ Aᶜ).card * (N α β γ ∩ Aᶜ).card ∧
      e₃ ≤ (Aᶜ.card : ℝ) * Aᶜ.card * Aᶜ.card - (N α β γ ∩ Aᶜ).card * (N α β γ ∩ Aᶜ).card * (N α β γ ∩ Aᶜ).card := by
  have hAA : ∀ y ∈ A, ∀ z ∈ A, ((N w y z).card : ℝ) = ((N w y z ∩ Aᶜ).card : ℝ) := fun y hy z hz => by
    rw [card_split (A := A), disjoint_iff_inter_eq_empty.1 (h.inA hwA hy hz), card_empty, Nat.cast_zero, zero_add]
  have e1 : ∑ y ∈ A, ∑ z ∈ A, ((N w y z ∩ Aᶜ).card : ℝ) = ∑ y ∈ A, ∑ z ∈ Aᶜ, ((N w y z ∩ A).card : ℝ) :=
    sum_congr rfl fun y _ => swap h w y A Aᶜ
  have e2 : ∑ y ∈ A, ∑ z ∈ Aᶜ, ((N w y z ∩ Aᶜ).card : ℝ) = ∑ y ∈ Aᶜ, ∑ z ∈ Aᶜ, ((N w y z ∩ A).card : ℝ) := by
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← swap h w z A Aᶜ]
    exact sum_congr rfl fun y _ => by rw [h.s23]
  have e3 : ∑ y ∈ A, ∑ z ∈ Aᶜ, ((N w y z).card : ℝ) = ∑ y ∈ A, ∑ z ∈ A, ((N w y z ∩ Aᶜ).card : ℝ) + ∑ y ∈ A, ∑ z ∈ Aᶜ, ((N w y z ∩ Aᶜ).card : ℝ) := by
    rw [e1, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun z _ => card_split _
  have hU : N α β γ ∩ A ⊆ A := inter_subset_right
  have hW : N α β γ ∩ Aᶜ ⊆ Aᶜ := inter_subset_right
  refine ⟨_, _, ∑ y ∈ Aᶜ, ∑ z ∈ Aᶜ, ((N w y z ∩ Aᶜ).card : ℝ), ?_, ?_, ?_, sum_congr rfl fun y hy => sum_congr rfl fun z hz => hAA y hy z hz, e3, ?_, ?_, ?_, ?_⟩
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  · rw [e2, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun z _ => card_split _
  · rw [← e3]
    refine (level2 (P := A) (Q := Aᶜ) hU hW (M := A.card)
      (M' := ((A.card : ℝ) - (N α β γ ∩ A).card) + ((Aᶜ.card : ℝ) - (N α β γ ∩ Aᶜ).card)) (fun y _ z _ => by exact_mod_cast h.top w y z) fun y hy z hz => ?_).trans_eq (by ring)
    have := inside h hw (mem_inter.1 hy).1 (mem_inter.1 hz).1
    rw [card_split (A := A)]
    linarith [this.1, this.2]
  · refine (level2 (P := A) (Q := Aᶜ) hU hW (M := Aᶜ.card) (M' := (Aᶜ.card : ℝ) - (N α β γ ∩ Aᶜ).card)
      (fun y _ z _ => by exact_mod_cast card_le_card inter_subset_right) fun y hy z hz => ?_).trans_eq (by ring)
    exact (inside h hw (mem_inter.1 hy).1 (mem_inter.1 hz).1).2
  · refine (level2 (P := Aᶜ) (Q := Aᶜ) hW hW (M := Aᶜ.card) (M' := (Aᶜ.card : ℝ) - (N α β γ ∩ Aᶜ).card)
      (fun y _ z _ => by exact_mod_cast card_le_card inter_subset_right) fun y hy z hz => ?_).trans_eq (by ring)
    exact (inside h hw (mem_inter.1 hy).1 (mem_inter.1 hz).1).2

end Powers.Low
