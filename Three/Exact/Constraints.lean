import Three.Exact.LinkCount

/-! # Step 2, first part: the link of a vertex in a free `3`-graph that is close to `odd A`

`N x` is the neighbourhood of `x` in the link of `v`, that is `G.nbhd v x`. -/

set_option linter.unusedSectionVars false

namespace Three.Exact

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : ThreeGraph V) (A : Finset V) (v : V)

local notation "n" => (Fintype.card V : ℝ)

theorem nbr_symm (x y : V) : y ∈ G.nbhd v x ↔ x ∈ G.nbhd v y := by
  simp only [mem_nbhd]; exact adj_swap23 G

theorem nbr_irrefl (x : V) : x ∉ G.nbhd v x := by
  simp only [mem_nbhd]; exact fun h => h.ne.2.2 rfl

/-- The codegrees of `odd A`. -/
theorem odd_d_le (x y : V) :
    ((odd A).codeg x y : ℝ) ≤ if x ∈ A then (if y ∈ A then n - A.card else A.card)
      else (if y ∈ A then (A.card : ℝ) else 0) := by
  unfold ThreeGraph.codeg
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp only [hx, hy, ite_true, ite_false]
  · rw [← card_compl_real]
    refine Nat.cast_le.2 (Finset.card_le_card fun z hz => ?_)
    rw [mem_nbhd, odd_adj] at hz
    rw [mem_compl]
    tauto
  · refine Nat.cast_le.2 (Finset.card_le_card fun z hz => ?_)
    rw [mem_nbhd, odd_adj] at hz
    tauto
  · refine Nat.cast_le.2 (Finset.card_le_card fun z hz => ?_)
    rw [mem_nbhd, odd_adj] at hz
    tauto
  · have : (odd A).nbhd x y = ∅ := by
      ext z
      rw [mem_nbhd, odd_adj]
      simp [hx, hy]
    simp [this]

theorem d_le_odd_add_mis (x y : V) :
    G.codeg x y ≤ (odd A).codeg x y + (mis G (odd A) x y).card := by
  unfold ThreeGraph.codeg
  refine (Finset.card_le_card fun z hz => ?_).trans (Finset.card_union_le _ _)
  rw [mem_union, mem_nbhd, mem_mis]
  rw [mem_nbhd] at hz
  by_cases h : Adj (odd A) x y z
  · exact Or.inl h
  · exact Or.inr (fun h' => h (h'.1 hz))

theorem sum_link (F : V × V → ℝ) :
    ∑ p ∈ link G v, F p = ∑ x, ∑ y ∈ G.nbhd v x, F (x, y) := by
  unfold link ThreeGraph.nbhd
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_filter]
  rfl

theorem sum_mis_le (S : Finset (V × V)) (H : ThreeGraph V) :
    ∑ p ∈ S, ((mis G H p.1 p.2).card : ℝ) ≤ (diff G H).card := by
  rw [card_diff_eq_sum_mis, Nat.cast_sum]
  calc _ ≤ ∑ p : V × V, ((mis G H p.1 p.2).card : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [Nat.cast_sum]



/-- Constraint (i): a neighbourhood with many vertices on both sides spans many triples of
`odd A`, none of which is an edge of `G`. -/
theorem constraint_i (hG : G.Free) (x : V) :
    ((dg (G.nbhd v) A x : ℝ) ^ 2 - dg (G.nbhd v) A x) * dg (G.nbhd v) Aᶜ x
      ≤ (diff G (odd A)).card := by
  have h : (((G.nbhd v x).filter (· ∈ A)).offDiag ×ˢ ((G.nbhd v x).filter (· ∈ Aᶜ))).card
      ≤ (diff G (odd A)).card := by
    refine Finset.card_le_card_of_injOn (fun t => (t.1.1, t.1.2, t.2)) ?_ ?_
    · rintro ⟨⟨p, q⟩, r⟩ ht
      simp only [coe_product, Set.mem_prod, mem_coe, mem_offDiag, mem_filter, mem_nbhd,
        mem_compl] at ht
      obtain ⟨⟨⟨hp, hpA⟩, ⟨hq, hqA⟩, hpq⟩, hr, hrA⟩ := ht
      have hC : Adj (odd A) p q r := (odd_adj A p q r).2
        ⟨⟨hpq, fun h => hrA (h ▸ hpA), fun h => hrA (h ▸ hqA)⟩, Or.inl ⟨hpA, hqA, hrA⟩⟩
      have hGn : ¬ Adj G p q r := indep hG hp hq hr
      simp only [diff, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact fun h => hGn (h.2 hC)
    · rintro ⟨⟨p, q⟩, r⟩ _ ⟨⟨p', q'⟩, r'⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      tauto
  rw [Finset.card_product, Finset.offDiag_card] at h
  have h' : (((dg (G.nbhd v) A x * dg (G.nbhd v) A x - dg (G.nbhd v) A x : ℕ) : ℝ))
      * dg (G.nbhd v) Aᶜ x ≤ (diff G (odd A)).card := by exact_mod_cast h
  rw [Nat.cast_sub (Nat.le_mul_self _)] at h'
  push_cast at h'
  nlinarith

/-- The pairs whose neighbourhoods in `G` and `H` differ in more than `g` vertices. -/
noncomputable def nontyp (G H : ThreeGraph V) (g : ℝ) : Finset (V × V) :=
  univ.filter fun p => g < ((mis G H p.1 p.2).card : ℝ)

theorem card_nontyp_mul_le (H : ThreeGraph V) (g : ℝ) :
    ((nontyp G H g).card : ℝ) * g ≤ (diff G H).card := by
  calc ((nontyp G H g).card : ℝ) * g = ∑ _p ∈ nontyp G H g, g := by simp
    _ ≤ ∑ p ∈ nontyp G H g, ((mis G H p.1 p.2).card : ℝ) :=
        sum_le_sum fun p hp => (mem_filter.1 hp).2.le
    _ ≤ _ := sum_mis_le G _ H

/-- Constraint (ii): a typical pair inside `A` in the link of `v` leaves few pairs of the link
outside `A`. -/
theorem constraint_ii (hG : G.Free) (g : ℝ)
    (h : (nontyp G (odd A) g).card < cnt (G.nbhd v) A A) :
    (cnt (G.nbhd v) Aᶜ Aᶜ : ℝ) ≤ 2 * g * (Aᶜ).card := by
  rw [← card_pairs_eq_cnt] at h
  obtain ⟨⟨x, y⟩, hp, hnt⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [mem_filter, mem_product, mem_nbhd] at hp
  obtain ⟨⟨hx, hy⟩, hxy⟩ := hp
  have hm : ((mis G (odd A) x y).card : ℝ) ≤ g := by
    by_contra hc
    exact hnt (mem_filter.2 ⟨mem_univ _, not_le.1 hc⟩)
  have hne := hxy.ne
  have hcov := cnt_le_of_cover (G.nbhd v) Aᶜ (mis G (odd A) x y) (by
    intro z hz w hw hzw
    by_contra hcon
    rw [not_or] at hcon
    have key : ∀ u, u ∉ A → u ∉ mis G (odd A) x y → Adj G x y u := by
      intro u hu hum
      rw [mem_mis, not_not] at hum
      refine hum.2 ((odd_adj A x y u).2 ⟨⟨hne.2.2, ?_, ?_⟩, Or.inl ⟨hx, hy, hu⟩⟩)
      · rintro rfl; exact hu hx
      · rintro rfl; exact hu hy
    have hz' := key z (mem_compl.1 hz) hcon.1
    have hw' := key w (mem_compl.1 hw) hcon.2
    have hv' : Adj G x y v := (adj_rot G).1 hxy
    rw [mem_nbhd] at hzw
    exact indep hG hz' hw' hv' ((adj_rot G).1 hzw))
  have h1 : (cnt (G.nbhd v) Aᶜ Aᶜ : ℝ) ≤ 2 * (mis G (odd A) x y).card * (Aᶜ).card := by
    exact_mod_cast hcov
  have hn0 : (0 : ℝ) ≤ (Aᶜ).card := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hm hn0]

/-- Constraint (iii): a typical pair between `A` and its complement in the link of `v` leaves
few pairs of the link inside `A`. -/
theorem constraint_iii (hG : G.Free) (g : ℝ)
    (h : (nontyp G (odd A) g).card < cnt (G.nbhd v) A Aᶜ) :
    (cnt (G.nbhd v) A A : ℝ) ≤ 2 * (g + 1) * A.card := by
  rw [← card_pairs_eq_cnt] at h
  obtain ⟨⟨x, y⟩, hp, hnt⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [mem_filter, mem_product, mem_nbhd, mem_compl] at hp
  obtain ⟨⟨hx, hy⟩, hxy⟩ := hp
  have hm : ((mis G (odd A) x y).card : ℝ) ≤ g := by
    by_contra hc
    exact hnt (mem_filter.2 ⟨mem_univ _, not_le.1 hc⟩)
  have hne := hxy.ne
  have hcov := cnt_le_of_cover (G.nbhd v) A (insert x (mis G (odd A) x y)) (by
    intro z hz w hw hzw
    by_contra hcon
    rw [not_or] at hcon
    have key : ∀ u, u ∈ A → u ∉ insert x (mis G (odd A) x y) → Adj G x y u := by
      intro u hu hum
      rw [mem_insert, not_or, mem_mis, not_not] at hum
      refine hum.2.2 ((odd_adj A x y u).2 ⟨⟨hne.2.2, fun h => hum.1 h.symm, ?_⟩,
        Or.inr (Or.inl ⟨hx, hy, hu⟩)⟩)
      rintro rfl; exact hy hu
    have hz' := key z hz hcon.1
    have hw' := key w hw hcon.2
    have hv' : Adj G x y v := (adj_rot G).1 hxy
    rw [mem_nbhd] at hzw
    exact indep hG hz' hw' hv' ((adj_rot G).1 hzw))
  have h1 : (cnt (G.nbhd v) A A : ℝ) ≤ 2 * (insert x (mis G (odd A) x y)).card * A.card := by
    exact_mod_cast hcov
  have h2 : ((insert x (mis G (odd A) x y)).card : ℝ) ≤ (mis G (odd A) x y).card + 1 := by
    exact_mod_cast Finset.card_insert_le _ _
  have hn0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right
    (by linarith : ((insert x (mis G (odd A) x y)).card : ℝ) ≤ g + 1) hn0]
end Three.Exact
