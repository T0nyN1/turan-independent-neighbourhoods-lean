import Powers.Hinge.Count

/-!
# The inequality at one vertex of `B`, and the sum over all triples
-/

namespace Powers.Hinges

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {N : V → V → V → Finset V} {A : Finset V}

/-- Disjoint neighbourhoods: both parts, and all together. -/
theorem disj_bounds {S T : Finset V} (h : Disjoint S T) :
    ((S ∩ Aᶜ).card : ℝ) + ((T ∩ Aᶜ).card : ℝ) ≤ bb A ∧ (S.card : ℝ) + (T.card : ℝ) ≤ dd A + bb A := by
  constructor
  · have h1 : Disjoint (S ∩ Aᶜ) (T ∩ Aᶜ) := h.mono inter_subset_left inter_subset_left
    have h2 := card_le_card (union_subset (inter_subset_right (s₁ := S) (s₂ := Aᶜ)) (inter_subset_right (s₁ := T) (s₂ := Aᶜ)))
    rw [card_union_of_disjoint h1] at h2
    unfold bb
    exact_mod_cast h2
  · have h2 := card_le_univ (S ∪ T)
    rw [card_union_of_disjoint h, ← card_add_card_compl A] at h2
    unfold bb dd
    exact_mod_cast h2

/-- The claim for one vertex `v ∈ B`: what the triples through `v` receive is paid by them and by the triples in `B`. -/
theorem net_le (h : Nb N A) (hD : 722 * bb A ≤ 278 * dd A) {v : V} (hv : v ∈ Aᶜ) :
    3 * ∑ s ∈ A, ∑ t ∈ A, (rc N A s t v - max 0 (dl N A s t v - ld N A s t v)) ≤ ∑ w ∈ Aᶜ, ∑ w' ∈ Aᶜ, dl N A v w w' := by
  have hB : 0 < bb A := by unfold bb; exact_mod_cast card_pos.2 ⟨v, hv⟩
  have hBD : 2 * bb A ≤ dd A := by linarith
  have hBD' : bb A ≤ dd A := by linarith
  have hR : 0 ≤ ∑ w ∈ Aᶜ, ∑ w' ∈ Aᶜ, dl N A v w w' := sum_nonneg fun _ _ => sum_nonneg fun _ _ => dl_nonneg h hBD' _ _ _
  -- the triples that give something to a triple through `v`
  let P : Finset (V × V × V) := (A ×ˢ A ×ˢ Aᶜ).filter fun p => v ∈ N p.1 p.2.1 p.2.2 ∧ dl N A p.1 p.2.1 p.2.2 < ld N A p.1 p.2.1 p.2.2
  rcases P.eq_empty_or_nonempty with hP | hP
  · refine le_trans ?_ hR
    have : ∑ s ∈ A, ∑ t ∈ A, (rc N A s t v - max 0 (dl N A s t v - ld N A s t v)) ≤ 0 := by
      refine sum_nonpos fun s hs => sum_nonpos fun t ht => ?_
      have h0 : rc N A s t v = 0 := by
        unfold rc
        rw [sum_eq_zero, zero_div]
        intro u hu
        by_cases h1 : v ∈ N s t u
        · by_cases h2 : dl N A s t u < ld N A s t u
          · have : (s, t, u) ∈ P := mem_filter.2 ⟨mk_mem_product hs (mk_mem_product ht hu), h1, h2⟩
            rw [hP] at this
            exact absurd this (notMem_empty _)
          · unfold rh; rw [ite_eq_right h2, zero_mul]
        · unfold cc; rw [ite_eq_right h1, mul_zero]
      rw [h0]
      linarith [le_max_left 0 (dl N A s t v - ld N A s t v)]
    linarith
  -- the worst one
  obtain ⟨⟨s₀, t₀, u₀⟩, hT, hmax⟩ := exists_max_image P (fun p => rh N A p.1 p.2.1 p.2.2) hP
  obtain ⟨-, hvT, hbad⟩ := mem_filter.1 hT
  dsimp only at hvT hbad hmax
  set ρ := rh N A s₀ t₀ u₀ with hρ
  set S := N s₀ t₀ u₀ with hS
  set δ := dl N A s₀ t₀ u₀ with hδ
  set X := S ∩ A with hX
  set Z := S ∩ Aᶜ with hZ
  have hδ0 : 0 ≤ δ := dl_nonneg h hBD' _ _ _
  have hL0 : 0 < ld N A s₀ t₀ u₀ := by linarith
  have hLz : ld N A s₀ t₀ u₀ ≤ (Z.card : ℝ) := ld_le h _ _ _
  have hzB : (Z.card : ℝ) ≤ bb A := Nat.cast_le.2 (card_le_card inter_subset_right)
  have hρe : ρ = 1 - δ / ld N A s₀ t₀ u₀ := by rw [hρ]; unfold rh; rw [ite_eq_left hbad]
  have hρ0 : 0 ≤ ρ := by
    rw [hρe]
    have := (div_le_one hL0).2 hbad.le
    linarith
  have hρ1 : ρ ≤ 1 := by
    rw [hρe]
    have := div_nonneg hδ0 hL0.le
    linarith
  have hδz : δ ≤ (1 - ρ) * Z.card := by
    have : δ = (1 - ρ) * ld N A s₀ t₀ u₀ := by rw [hρe]; field_simp; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hLz (by linarith)
  have hSc : (S.card : ℝ) = X.card + Z.card := card_split S
  have hδe : δ = dd A - X.card - Z.card := by
    rcases le_total (S.card : ℝ) (bb A) with h1 | h1
    · have : δ = dd A - bb A := by rw [hδ]; unfold dl; rw [max_eq_right h1]
      linarith
    · have : δ = dd A - S.card := by rw [hδ]; unfold dl; rw [max_eq_left h1]
      linarith
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = dd A - bb A - δ := ⟨_, rfl⟩
  -- the triples inside `S`
  have hin : ∀ {p q r}, p ∈ S → q ∈ S → r ∈ S → σ ≤ dl N A p q r ∧ ex N A p q r ≤ δ ∧ ((N p q r ∩ Aᶜ).card : ℝ) ≤ bb A - Z.card := by
    intro p q r hp hq hr
    obtain ⟨h1, h2⟩ := disj_bounds (A := A) (h.dj hp hq hr)
    have h3 : σ ≤ dl N A p q r := by
      unfold dl
      have := max_le (show ((N p q r).card : ℝ) ≤ dd A - σ by linarith) (show bb A ≤ dd A - σ by linarith)
      linarith
    exact ⟨h3, by linarith [ex_add_dl (N := N) (A := A) p q r], by linarith⟩
  have hvS : v ∈ S := hvT
  have hXS : X ⊆ S := inter_subset_left
  have hZS : Z ⊆ S := inter_subset_left
  have hXA : X ⊆ A := inter_subset_right
  have hZA : Z ⊆ Aᶜ := inter_subset_right
  -- the total load
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = ∑ s ∈ A, ∑ t ∈ A, ld N A s t v := ⟨_, rfl⟩
  have hΛM : Λ ≤ dd A * bb A * (dd A - bb A) - X.card * Z.card * σ := by
    rw [hΛ, sum_ld h v]
    have h1 : ∀ t ∈ A, ∀ u ∈ Aᶜ, ex N A t u v ≤ (dd A - bb A) - (if t ∈ X then (if u ∈ Z then σ else 0) else 0) := by
      intro t _ u _
      split_ifs with h2 h3
      · have := (hin (hXS h2) (hZS h3) hvS).2.1
        linarith
      · linarith [ex_le h hBD' t u v]
      · linarith [ex_le h hBD' t u v]
    refine (sum_le_sum fun t ht => sum_le_sum fun u hu => h1 t ht u hu).trans (le_of_eq ?_)
    have h2 : ∀ t ∈ A, ∑ u ∈ Aᶜ, ((dd A - bb A) - (if t ∈ X then (if u ∈ Z then σ else 0) else 0))
        = bb A * (dd A - bb A) - if t ∈ X then Z.card * σ else 0 := by
      intro t _
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
      congr 1
      split_ifs
      · rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hZA, sum_const, nsmul_eq_mul]
      · exact sum_const_zero
    rw [sum_congr rfl h2, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hXA, sum_const,
      nsmul_eq_mul]
    unfold dd
    ring
  -- what is received
  have hr : ∀ s ∈ A, ∀ t ∈ A, rc N A s t v ≤ ρ * ld N A s t v := by
    intro s hs t ht
    unfold rc ld
    rw [← mul_div_assoc, mul_sum]
    refine div_le_div_of_nonneg_right (sum_le_sum fun u hu => ?_) zero_le_two
    by_cases h1 : v ∈ N s t u
    · refine mul_le_mul_of_nonneg_right ?_ (cc_nonneg _ _ _ _)
      by_cases h2 : dl N A s t u < ld N A s t u
      · exact hmax (s, t, u) (mem_filter.2 ⟨mk_mem_product hs (mk_mem_product ht hu), h1, h2⟩)
      · unfold rh; rw [ite_eq_right h2]; exact hρ0
    · unfold cc; rw [ite_eq_right h1, mul_zero, mul_zero]
  have hsr : ∑ s ∈ A, ∑ t ∈ A, rc N A s t v ≤ ρ * Λ := by
    rw [hΛ, mul_sum]
    refine sum_le_sum fun s hs => ?_
    rw [mul_sum]
    exact sum_le_sum fun t ht => hr s hs t ht
  -- what is paid
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ s ∈ A, ∑ t ∈ A, max 0 (dl N A s t v - ld N A s t v) := ⟨_, rfl⟩
  have hYX : ∑ s ∈ X, ∑ t ∈ X, max 0 (dl N A s t v - ld N A s t v) ≤ Y := by
    rw [hY]
    refine (sum_le_sum fun s _ => sum_le_sum_of_subset_of_nonneg hXA fun _ _ _ => le_max_left _ _).trans ?_
    exact sum_le_sum_of_subset_of_nonneg hXA fun _ _ _ => sum_nonneg fun _ _ => le_max_left _ _
  have hΛX : ∑ s ∈ X, ∑ t ∈ X, ld N A s t v ≤ Λ := by
    rw [hΛ]
    refine (sum_le_sum fun s _ => sum_le_sum_of_subset_of_nonneg hXA fun _ _ _ => ld_nonneg _ _ _).trans ?_
    exact sum_le_sum_of_subset_of_nonneg hXA fun _ _ _ => sum_nonneg fun _ _ => ld_nonneg _ _ _
  have hcc : ∀ c : ℝ, ∑ s ∈ X, ∑ t ∈ X, c = (X.card : ℝ) ^ 2 * c := fun c => by
    simp only [sum_const, nsmul_eq_mul]; ring
  have y1 : (X.card : ℝ) ^ 2 * (X.card + 2 * Z.card - 2 * bb A) ≤ Y := by
    refine le_trans ?_ hYX
    rw [← hcc]
    refine sum_le_sum fun s hs => sum_le_sum fun t ht => le_max_of_le_right ?_
    obtain ⟨h1, -, h2⟩ := hin (hXS hs) (hXS ht) hvS
    have h3 := ld_le h s t v
    linarith
  have y2 : (X.card : ℝ) ^ 2 * σ - Λ ≤ Y := by
    have : ∑ s ∈ X, ∑ t ∈ X, (σ - ld N A s t v) ≤ ∑ s ∈ X, ∑ t ∈ X, max 0 (dl N A s t v - ld N A s t v) :=
      sum_le_sum fun s hs => sum_le_sum fun t ht => le_max_of_le_right (by linarith [(hin (hXS hs) (hXS ht) hvS).1])
    simp only [sum_sub_distrib] at this
    rw [hcc] at this
    linarith
  -- the triples in `B`
  have hW : (Z.card : ℝ) ^ 2 * σ ≤ ∑ w ∈ Aᶜ, ∑ w' ∈ Aᶜ, dl N A v w w' := by
    have e : (Z.card : ℝ) ^ 2 * σ = ∑ w ∈ Z, ∑ w' ∈ Z, σ := by simp only [sum_const, nsmul_eq_mul]; ring
    rw [e]
    refine (sum_le_sum fun w hw => sum_le_sum fun w' hw' => (hin hvS (hZS hw) (hZS hw')).1).trans ?_
    refine (sum_le_sum fun s _ => sum_le_sum_of_subset_of_nonneg hZA fun _ _ _ => dl_nonneg h hBD' _ _ _).trans ?_
    exact sum_le_sum_of_subset_of_nonneg hZA fun _ _ _ => sum_nonneg fun _ _ => dl_nonneg h hBD' _ _ _
  refine le_trans ?_ hW
  simp only [sum_sub_distrib]
  rw [← hY]
  refine vertex_ineq (D := dd A) (δ := δ) (x := X.card) hB hD (Nat.cast_nonneg _) hzB hδz hρ0 hρ1 (by linarith) hσ hΛM ?_ ?_
  · linarith
  · linarith

/-- The sum over all ordered triples of a symmetric function. -/
theorem sum_all {f : V → V → V → ℝ} (h1 : ∀ x y z, f x y z = f y x z) (h2 : ∀ x y z, f x y z = f x z y) (A : Finset V) :
    ∑ x, ∑ y, ∑ z, f x y z = ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, f x y z + 3 * ∑ z ∈ Aᶜ, ∑ x ∈ A, ∑ y ∈ A, f x y z +
      3 * ∑ z ∈ Aᶜ, ∑ x ∈ A, ∑ y ∈ Aᶜ, f x y z + ∑ x ∈ Aᶜ, ∑ y ∈ Aᶜ, ∑ z ∈ Aᶜ, f x y z := by
  have split : ∀ g : V → ℝ, ∑ x, g x = ∑ x ∈ A, g x + ∑ x ∈ Aᶜ, g x := fun g => (sum_add_sum_compl A g).symm
  -- move the last variable to the front
  have mv : ∀ P Q R : Finset V, ∑ x ∈ P, ∑ y ∈ Q, ∑ z ∈ R, f x y z = ∑ z ∈ R, ∑ x ∈ P, ∑ y ∈ Q, f x y z := fun P Q R => by
    rw [sum_comm' (s := R) (t := fun _ => P) (t' := P) (s' := fun _ => R) (by simp [and_comm])]
    exact sum_congr rfl fun x _ => sum_comm
  have s1 : ∀ P Q R : Finset V, ∑ x ∈ P, ∑ y ∈ Q, ∑ z ∈ R, f x y z = ∑ y ∈ Q, ∑ x ∈ P, ∑ z ∈ R, f y x z := fun P Q R => by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => sum_congr rfl fun z _ => h1 _ _ _
  have s2 : ∀ P Q R : Finset V, ∑ x ∈ P, ∑ y ∈ Q, ∑ z ∈ R, f x y z = ∑ x ∈ P, ∑ z ∈ R, ∑ y ∈ Q, f x z y := fun P Q R => by
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => h2 _ _ _
  have e0 : ∑ x, ∑ y, ∑ z, f x y z = (∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, f x y z + ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ Aᶜ, f x y z +
      (∑ x ∈ A, ∑ y ∈ Aᶜ, ∑ z ∈ A, f x y z + ∑ x ∈ A, ∑ y ∈ Aᶜ, ∑ z ∈ Aᶜ, f x y z)) +
      (∑ x ∈ Aᶜ, ∑ y ∈ A, ∑ z ∈ A, f x y z + ∑ x ∈ Aᶜ, ∑ y ∈ A, ∑ z ∈ Aᶜ, f x y z +
      (∑ x ∈ Aᶜ, ∑ y ∈ Aᶜ, ∑ z ∈ A, f x y z + ∑ x ∈ Aᶜ, ∑ y ∈ Aᶜ, ∑ z ∈ Aᶜ, f x y z)) := by
    simp only [split, sum_add_distrib]
  rw [e0, s2 A Aᶜ A, s1 Aᶜ A A, s2 A Aᶜ A, s1 Aᶜ A Aᶜ, s2 Aᶜ Aᶜ A, s1 Aᶜ A Aᶜ, mv A A Aᶜ, mv A Aᶜ Aᶜ]
  ring

/-- The hinge inequality for ordered triples, without error term. -/
theorem sum_ex_le (h : Nb N A) (hD : 722 * bb A ≤ 278 * dd A) :
    ∑ x, ∑ y, ∑ z, ex N A x y z ≤ (3 * dd A ^ 2 * bb A + bb A ^ 3) * (dd A - bb A) := by
  have hB0 : 0 ≤ bb A := Nat.cast_nonneg _
  have hBD' : bb A ≤ dd A := by linarith
  rw [sum_all (ex_s12 h) (ex_s23 h) A]
  have hAAA : ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, ex N A x y z = 0 :=
    sum_eq_zero fun x hx => sum_eq_zero fun y hy => sum_eq_zero fun z hz => by
      refine max_eq_left (sub_nonpos.2 (Nat.cast_le.2 (card_le_card fun w hw => ?_)))
      exact mem_compl.2 fun hwA => disjoint_left.1 (h.inA hx hy hz) hw hwA
  have e : ∀ x y z, ex N A x y z = (dd A - bb A) - dl N A x y z := fun x y z => by linarith [ex_add_dl (N := N) (A := A) x y z]
  -- the triples with one vertex in `B`
  have hAAB : ∑ v ∈ Aᶜ, ∑ s ∈ A, ∑ t ∈ A, ex N A s t v
      = dd A ^ 2 * bb A * (dd A - bb A) - ∑ v ∈ Aᶜ, ∑ s ∈ A, ∑ t ∈ A, dl N A s t v := by
    simp only [e, sum_sub_distrib, sum_const, nsmul_eq_mul]
    unfold dd bb; ring
  have hBBB : ∑ v ∈ Aᶜ, ∑ s ∈ Aᶜ, ∑ t ∈ Aᶜ, ex N A v s t
      = bb A ^ 3 * (dd A - bb A) - ∑ v ∈ Aᶜ, ∑ s ∈ Aᶜ, ∑ t ∈ Aᶜ, dl N A v s t := by
    simp only [e, sum_sub_distrib, sum_const, nsmul_eq_mul]
    unfold bb; ring
  have hABB : ∑ v ∈ Aᶜ, ∑ t ∈ A, ∑ u ∈ Aᶜ, ex N A t u v - ∑ v ∈ Aᶜ, ∑ s ∈ A, ∑ t ∈ A, dl N A s t v
      = ∑ v ∈ Aᶜ, ∑ s ∈ A, ∑ t ∈ A, (rc N A s t v - max 0 (dl N A s t v - ld N A s t v)) := by
    have mv : ∀ f : V → V → V → ℝ, ∑ v ∈ Aᶜ, ∑ s ∈ A, ∑ t ∈ A, f s t v = ∑ s ∈ A, ∑ t ∈ A, ∑ v ∈ Aᶜ, f s t v := fun f => by
      rw [sum_comm]; exact sum_congr rfl fun s _ => sum_comm
    simp only [← sum_ld h, sum_sub_distrib]
    rw [mv (rc N A), sum_congr rfl fun s _ => sum_congr rfl fun t _ => sum_rc h hBD' s t, ← mv]
    simp only [← sum_sub_distrib]
    refine sum_congr rfl fun v _ => sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    rcases le_total (ld N A s t v) (dl N A s t v) with h1 | h1
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have key := sum_le_sum fun v hv => net_le h hD (v := v) hv
  rw [← mul_sum, ← hABB] at key
  rw [hAAA, hAAB, hBBB]
  linarith

end Powers.Hinges
