import Powers.Main
import Powers.Stab.Links

/-!
# The comparison with the odd `k`-graph of the better partition (Step 5 of Theorem 4.5)
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Powers.Stab

open Finset

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Consequences of small differences at every vertex -/

/-- For an edge `E` and sets `T` with `T + x` in the odd `k`-graph for all `x ∈ E`, some `T + x` is missing in `G`. -/
theorem card_family_le {G : KGraph k V} (hG : G.IndepNbhds) {V₁ E : Finset V} (hE : E ∈ G.edges) (Q : Finset (Finset V))
    (hQ : ∀ T ∈ Q, T.card + 1 = k ∧ Disjoint T E ∧ ∀ x ∈ E, insert x T ∈ (odd k V₁).edges) :
    Q.card ≤ ∑ x ∈ E, dz G (odd k V₁) x := by
  calc Q.card ≤ (E.biUnion fun x => Q.filter fun T => insert x T ∉ G.edges).card := by
        refine card_le_card fun T hT => ?_
        obtain ⟨h1, -, -⟩ := hQ T hT
        obtain ⟨x, hx, hxT⟩ := not_subset.1 (hG T h1 E hE)
        exact mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨hT, fun h => hxT (mem_nbhd.2 h)⟩⟩
    _ ≤ ∑ x ∈ E, (Q.filter fun T => insert x T ∉ G.edges).card := card_biUnion_le
    _ ≤ _ := by
        refine sum_le_sum fun x hx => card_le_card_of_injOn (insert x) (fun T hT => ?_) fun T hT T' hT' h => ?_
        · obtain ⟨h1, h2⟩ := mem_filter.1 hT
          exact mem_filter.2 ⟨mem_symmDiff.2 (Or.inr ⟨(hQ T h1).2.2 x hx, h2⟩), mem_insert_self _ _⟩
        · have hn : ∀ T ∈ Q, x ∉ T := fun T hT h => disjoint_left.1 (hQ T hT).2.1 h hx
          rw [← erase_insert (hn T (mem_filter.1 hT).1), ← erase_insert (hn T' (mem_filter.1 hT').1)]
          exact congrArg (fun S => S.erase x) h

/-- An edge inside the first part gives many missing edges. -/
theorem edge_inside_one (hk : 3 ≤ k) {G : KGraph k V} (hG : G.IndepNbhds) {V₁ E : Finset V} (hE : E ∈ G.edges) (hE1 : E ⊆ V₁) :
    (univ \ V₁).card * V₁.card.choose (k - 2) ≤ ∑ x ∈ E, dz G (odd k V₁) x + k * Fintype.card V ^ (k - 2) := by
  set R := ((univ : Finset V).powersetCard (k - 1)).filter fun T => typ V₁ T = 1 with hR
  have h1 : (univ \ V₁).card * V₁.card.choose (k - 2) = R.card := by
    rw [hR, card_typ V₁ (k - 1) 1 (by omega), Nat.choose_one_right]; congr 2
  have h2 := card_filter_add_card_filter_not (s := R) fun T => Disjoint T E
  have h3 : (R.filter fun T => ¬ Disjoint T E).card ≤ k * Fintype.card V ^ (k - 2) := by
    refine le_trans (card_le_card fun T hT => ?_) ((card_meet (k - 2) E).trans_eq (by rw [G.card_eq E hE]))
    obtain ⟨h1, h2⟩ := mem_filter.1 hT
    refine mem_filter.2 ⟨?_, not_disjoint_iff_nonempty_inter.1 h2⟩
    have : k - 2 + 1 = k - 1 := by omega
    rw [this]; exact (mem_filter.1 h1).1
  have h4 := card_family_le hG hE (V₁ := V₁) (R.filter fun T => Disjoint T E) fun T hT => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hT
    obtain ⟨h1, h3⟩ := mem_filter.1 h1
    have h1 := card_pred (by omega) h1
    refine ⟨h1, h2, fun x hx => mem_odd.2 ⟨?_, ?_, ?_⟩⟩
    · rw [card_insert_of_notMem fun h => disjoint_left.1 h2 h hx, h1]
    · rw [typ_insert_mem (hE1 hx), h3]; decide
    · rw [typ_insert_mem (hE1 hx), h3]; omega
  omega

/-- An edge inside the second part gives many missing edges. -/
theorem edge_inside_two (hk : 3 ≤ k) {G : KGraph k V} (hG : G.IndepNbhds) {V₁ E : Finset V} (hE : E ∈ G.edges) (hE2 : E ⊆ univ \ V₁) :
    V₁.card.choose (k - 1) ≤ ∑ x ∈ E, dz G (odd k V₁) x := by
  rw [← card_powersetCard]
  refine card_family_le hG hE _ fun T hT => ?_
  obtain ⟨h1, h2⟩ := mem_powersetCard.1 hT
  have h3 : ∀ x ∈ E, x ∉ V₁ := fun x hx => (mem_sdiff.1 (hE2 hx)).2
  have h4 : typ V₁ T = 0 := typ_eq_zero.2 h1
  refine ⟨by omega, disjoint_left.2 fun x hx hxE => h3 x hxE (h1 hx), fun x hx => mem_odd.2 ⟨?_, ?_, ?_⟩⟩
  · rw [card_insert_of_notMem fun h => h3 x hx (h1 h)]; omega
  · rw [typ_insert_notMem (h3 x hx) fun h => h3 x hx (h1 h), h4]; decide
  · rw [typ_insert_notMem (h3 x hx) fun h => h3 x hx (h1 h), h4]; omega

/-- If `v` is a neighbour of `T` in the second part, then `T` has few neighbours in the first part. -/
theorem few_first (hk : 3 ≤ k) {G : KGraph k V} (hG : G.IndepNbhds) {V₁ T : Finset V} (hT : T.card + 1 = k) {v : V} (hv : v ∈ G.nbhd T)
    (hv2 : v ∉ V₁) : (G.nbhd T ∩ V₁).card.choose (k - 1) ≤ dz G (odd k V₁) v := by
  rw [← card_powersetCard]
  have hn : ∀ S ∈ (G.nbhd T ∩ V₁).powersetCard (k - 1), v ∉ S := fun S hS h =>
    hv2 (mem_inter.1 ((mem_powersetCard.1 hS).1 h)).2
  refine card_le_card_of_injOn (insert v) (fun S hS => ?_) fun S hS S' hS' h => ?_
  · obtain ⟨h1, h2⟩ := mem_powersetCard.1 hS
    have h3 : typ V₁ S = 0 := typ_eq_zero.2 (h1.trans inter_subset_right)
    refine mem_filter.2 ⟨mem_symmDiff.2 (Or.inr ⟨mem_odd.2 ⟨?_, ?_, ?_⟩, fun h => ?_⟩), mem_insert_self _ _⟩
    · rw [card_insert_of_notMem (hn S hS)]; omega
    · rw [typ_insert_notMem hv2 (hn S hS), h3]; decide
    · rw [typ_insert_notMem hv2 (hn S hS), h3]; omega
    · exact hG T hT _ h (insert_subset hv (h1.trans inter_subset_left))
  · rw [← erase_insert (hn S hS), ← erase_insert (hn S' hS')]
    exact congrArg (fun T => T.erase v) h

/-! ## The comparison -/

theorem S_lt {G H : KGraph k V} (hk : 1 ≤ k) {p : ℝ} (hp : 0 < p) (h : G.edges ⊂ H.edges) : G.S p < H.S p := by
  obtain ⟨h1, h2⟩ := Finset.ssubset_iff_subset_ne.1 h
  obtain ⟨e, he, heG⟩ := exists_of_ssubset h
  have hsub : ∀ T, G.nbhd T ⊆ H.nbhd T := fun T v hv => mem_nbhd.2 (h1 (mem_nbhd.1 hv))
  have hc := H.card_eq e he
  obtain ⟨v, hv⟩ : e.Nonempty := card_pos.1 (by omega)
  unfold KGraph.S
  refine sum_lt_sum (fun T _ => rpow_mono (Nat.cast_nonneg _) (by exact_mod_cast card_le_card (hsub T)) hp.le)
    ⟨e.erase v, mem_powersetCard.2 ⟨subset_univ _, by rw [card_erase_of_mem hv, hc]⟩, ?_⟩
  refine Real.rpow_lt_rpow (Nat.cast_nonneg _) ?_ hp
  have hlt : G.nbhd (e.erase v) ⊂ H.nbhd (e.erase v) := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨hsub _, fun h => ?_⟩
    have h2 : v ∈ H.nbhd (e.erase v) := mem_nbhd.2 (by rw [insert_erase hv]; exact he)
    rw [← h, mem_nbhd, insert_erase hv] at h2
    exact heG h2
  exact_mod_cast card_lt_card hlt

/-- The counting. `P` is the price of a neighbour in `V₁` of a set of even type, `Q` the loss per neighbour outside `V₁` of a set of odd type. -/
theorem compare (hk : 3 ≤ k) {p P Q : ℝ} (hp : 0 < p) (hP : 0 ≤ P) (hPQ : ((k : ℝ) - 2) * P < 2 * Q) {G : KGraph k V} {V₁ : Finset V}
    (h0 : ∀ e ∈ G.edges, ¬ e ⊆ V₁) (h1 : ∀ e ∈ G.edges, ¬ e ⊆ univ \ V₁)
    (hodd : ∀ T : Finset V, T.card + 1 = k → Odd (typ V₁ T) → (G.nbhd T \ V₁).Nonempty →
      ((G.nbhd T).card : ℝ) ^ p + (G.nbhd T \ V₁).card * Q ≤ (((odd k V₁).nbhd T).card : ℝ) ^ p)
    (hev : ∀ T : Finset V, T.card + 1 = k → Even (typ V₁ T) →
      ((G.nbhd T).card : ℝ) ^ p ≤ (((odd k V₁).nbhd T).card : ℝ) ^ p + (G.nbhd T ∩ V₁).card * P)
    (hbest : (odd k V₁).S p ≤ G.S p) : G = odd k V₁ := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  set h : Finset V → V → ℝ := fun T v => if Odd (typ V₁ T) then (if v ∈ V₁ then 0 else Q) else (if v ∈ V₁ then -P else 0) with hh
  have key := sum_nbhd G (by omega) h
  -- each set
  have hT : ∀ T ∈ (univ : Finset V).powersetCard (k - 1), ((G.nbhd T).card : ℝ) ^ p + ∑ v ∈ G.nbhd T, h T v ≤
      (((odd k V₁).nbhd T).card : ℝ) ^ p := by
    intro T hT
    have hTc := card_pred (by omega) hT
    by_cases ho : Odd (typ V₁ T)
    · have e1 : ∑ v ∈ G.nbhd T, h T v = (G.nbhd T \ V₁).card * Q := by
        simp only [hh, if_pos ho]
        rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, filter_notMem_eq_sdiff]
      rw [e1]
      rcases (G.nbhd T \ V₁).eq_empty_or_nonempty with he | he
      · rw [he, card_empty, Nat.cast_zero, zero_mul, add_zero, nbhd_odd V₁ hTc, if_pos ho]
        refine rpow_mono (Nat.cast_nonneg _) ?_ hp.le
        exact_mod_cast card_le_card fun v hv => mem_sdiff.2 ⟨(sdiff_eq_empty_iff_subset.1 he) hv, notMem_of_mem_nbhd hTc hv⟩
      · exact hodd T hTc ho he
    · have e1 : ∑ v ∈ G.nbhd T, h T v = - ((G.nbhd T ∩ V₁).card * P) := by
        simp only [hh, if_neg ho]
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, filter_mem_eq_inter]; ring
      rw [e1]
      have := hev T hTc (Nat.not_odd_iff_even.1 ho)
      linarith
  have hsum : G.S p + ∑ e ∈ G.edges, ∑ v ∈ e, h (e.erase v) v ≤ (odd k V₁).S p := by
    rw [← key]
    unfold KGraph.S
    rw [← sum_add_distrib]
    exact sum_le_sum hT
  -- each edge
  have he : ∀ e ∈ G.edges, 0 ≤ ∑ v ∈ e, h (e.erase v) v ∧ (Even (typ V₁ e) → 0 < ∑ v ∈ e, h (e.erase v) v) := by
    intro e he
    have hsplit : ∑ v ∈ e, h (e.erase v) v = if Even (typ V₁ e) then (typ V₁ e : ℝ) * Q - (e ∩ V₁).card * P else 0 := by
      have e1 : ∀ v ∈ e, h (e.erase v) v = if v ∈ V₁ then (if Even (typ V₁ e) then -P else 0) else (if Even (typ V₁ e) then Q else 0) := by
        intro v hve
        simp only [hh]
        by_cases hv : v ∈ V₁
        · rw [typ_erase_mem hv]
          by_cases ho : Even (typ V₁ e)
          · rw [if_neg (Nat.not_odd_iff_even.2 ho), if_pos hv, if_pos hv, if_pos ho]
          · rw [if_pos (Nat.not_even_iff_odd.1 ho), if_pos hv, if_pos hv, if_neg ho]
        · have ht := typ_erase_notMem hv hve
          by_cases ho : Even (typ V₁ e)
          · have : Odd (typ V₁ (e.erase v)) := by
              rw [← ht] at ho; exact Nat.not_even_iff_odd.1 fun h => (Nat.not_even_iff_odd.2 h.add_one) ho
            rw [if_pos this, if_neg hv, if_neg hv, if_pos ho]
          · have : ¬ Odd (typ V₁ (e.erase v)) := fun h => ho (ht ▸ h.add_one)
            rw [if_neg this, if_neg hv, if_neg hv, if_neg ho]
      rw [sum_congr rfl e1, sum_ite, sum_const, sum_const, filter_mem_eq_inter, filter_notMem_eq_sdiff]
      split_ifs
      · rw [nsmul_eq_mul, nsmul_eq_mul]; unfold typ; ring
      · simp
    have hpos : Even (typ V₁ e) → 0 < (typ V₁ e : ℝ) * Q - (e ∩ V₁).card * P := by
      intro hev
      have h2 : 2 ≤ typ V₁ e := by
        have : typ V₁ e ≠ 0 := fun h => h0 e he (typ_eq_zero.1 h)
        obtain ⟨r, hr⟩ := hev; omega
      have h3 : (e ∩ V₁).card + typ V₁ e = k := by
        have := card_sdiff_add_card_inter e V₁
        rw [G.card_eq e he] at this
        unfold typ; omega
      have h2' : (2 : ℝ) ≤ typ V₁ e := by exact_mod_cast h2
      have h3' : ((e ∩ V₁).card : ℝ) = k - typ V₁ e := by
        have : ((e ∩ V₁).card : ℝ) + typ V₁ e = k := by exact_mod_cast h3
        linarith
      rw [h3']
      have e1 : (typ V₁ e : ℝ) * (((k : ℝ) - 2) * P) < typ V₁ e * (2 * Q) := mul_lt_mul_of_pos_left hPQ (by linarith)
      have e2 : 0 ≤ (k : ℝ) * (typ V₁ e - 2) * P := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hP
      nlinarith
    rw [hsplit]
    by_cases hev : Even (typ V₁ e)
    · rw [if_pos hev]; exact ⟨(hpos hev).le, fun _ => hpos hev⟩
    · rw [if_neg hev]; exact ⟨le_rfl, fun h => absurd h hev⟩
  have hnone : ∀ e ∈ G.edges, ¬ Even (typ V₁ e) := by
    intro e heG hev
    have := sum_pos' (fun e h => (he e h).1) ⟨e, heG, (he e heG).2 hev⟩
    linarith
  have hsub : G.edges ⊆ (odd k V₁).edges := by
    intro e heG
    have hc := G.card_eq e heG
    refine mem_odd.2 ⟨hc, Nat.not_even_iff_odd.1 (hnone e heG), ?_⟩
    have hle := typ_le V₁ e
    refine lt_of_le_of_ne (hc ▸ hle) fun heq => h1 e heG (typ_eq_card.1 (by rw [heq, hc]))
  by_contra hne
  have := S_lt (by omega) hp (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h => hne (KGraph.ext h)⟩)
  linarith

end Powers.Stab
