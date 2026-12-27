import Turan5.Local.Link

/-!
# Vertices whose link does not fit

`F` is the set of 5-sets in which `G` and `O(A, V \ A)` differ. A vertex whose link is far from the prescribed one
lies in many members of `F`, so there are few such vertices.
-/

namespace Turan5.Local

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The 5-sets in which `G` and `O(A, V \ A)` differ. -/
def diffs (G : FiveGraph V) (A : Finset V) : Finset (Finset V) := symmDiff G.edges (odd A).edges

theorem mem_diffs {G : FiveGraph V} {A e : Finset V} : e ∈ diffs G A ↔
    (e ∈ G.edges ∧ e ∉ (odd A).edges) ∨ (e ∈ (odd A).edges ∧ e ∉ G.edges) := by
  rw [diffs, Finset.mem_symmDiff]

theorem mem_odd' {A e : Finset V} : e ∈ (odd A).edges ↔
    ((e ∩ A).card = 4 ∧ (e ∩ Aᶜ).card = 1) ∨ ((e ∩ A).card = 2 ∧ (e ∩ Aᶜ).card = 3) := by
  rw [mem_odd, ← Finset.sdiff_eq_inter_compl]

theorem diffs_card {G : FiveGraph V} {A e : Finset V} (he : e ∈ diffs G A) : e.card = 5 := by
  rcases mem_diffs.1 he with h | h
  · exact G.card_eq_five e h.1
  · exact (odd A).card_eq_five e h.1

/-- The number of members of `F` that contain `v`. -/
def degD (G : FiveGraph V) (A : Finset V) (v : V) : ℕ := ((diffs G A).filter fun e => v ∈ e).card

theorem sum_degD (G : FiveGraph V) (A : Finset V) : ∑ v, degD G A v = 5 * dist G (odd A) := by
  have h1 : ∑ v, degD G A v = ∑ e ∈ diffs G A, e.card := by
    simp only [degD, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.card_filter]
    congr 1
    ext v; simp
  rw [h1, Finset.sum_congr rfl fun e he => diffs_card he, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

theorem typ_lk_le (H : Finset (Finset V)) {G : FiveGraph V} {A B : Finset V} {v : V} {i j : ℕ}
    (h : ∀ T, v ∉ T → insert v T ∈ H → (T ∩ A).card = i → (T ∩ B).card = j → insert v T ∈ diffs G A) :
    (typ A B (lk H v) i j).card ≤ degD G A v := by
  refine Finset.card_le_card_of_injOn (fun T => insert v T) ?_ ?_
  · intro T hT
    obtain ⟨h1, h2, h3⟩ := mem_typ.1 (mem_coe.1 hT)
    obtain ⟨-, h4, h5⟩ := mem_lk.1 h1
    exact mem_coe.2 (mem_filter.2 ⟨h T h4 h5 h2 h3, mem_insert_self _ _⟩)
  · intro T hT T' hT' he
    have h1 := (mem_lk.1 (mem_typ.1 (mem_coe.1 hT)).1).2.1
    have h2 := (mem_lk.1 (mem_typ.1 (mem_coe.1 hT')).1).2.1
    have h3 : insert v T = insert v T' := he
    rw [← Finset.erase_insert h1, h3, Finset.erase_insert h2]

theorem nonEdges_card {G : FiveGraph V} : ∀ e ∈ nonEdges G, e.card = 5 := fun _ he => (mem_nonEdges.1 he).1

/-- A set of five entries that is not an edge is a missing 5-set, or an entry is repeated. -/
theorem chi_notMem (G : FiveGraph V) (e : Finset V) :
    χ[e ∉ G.edges] ≤ χ[e ∈ nonEdges G] + χ[e.card ≠ 5] := by
  have h1 := chi_nonneg (e ∈ nonEdges G)
  have h2 := chi_nonneg (e.card ≠ 5)
  by_cases h : e ∉ G.edges
  · by_cases h5 : e.card = 5
    · rw [ite_eq_left h, ite_eq_left (mem_nonEdges.2 ⟨h5, h⟩)]; linarith
    · rw [ite_eq_left h, ite_eq_left h5]; linarith
  · rw [ite_eq_right h]; linarith

variable (G : FiveGraph V) (A : Finset V)

/-- The number of quadruples in `(V \ A) × A ^ 3` outside of the link of `v`. -/
def miss₁ (v : V) : ℝ := ∑ z ∈ Aᶜ, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, χ[({v, z, p, q, r} : Finset V) ∉ G.edges]

/-- The number of quadruples in `A ^ 4` outside of the link of `v`. -/
def miss₀ (v : V) : ℝ := ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[({v, p, q, r, s} : Finset V) ∉ G.edges]

variable {G A}

omit [DecidableEq V] in
theorem card_le_n (S : Finset V) : (S.card : ℝ) ≤ Fintype.card V := by
  exact_mod_cast Finset.card_le_univ S

/-- `v ∈ A`: missing quadruples of type 1. -/
theorem miss₁_le {v : V} (hv : v ∈ A) : miss₁ G A v ≤ 6 * degD G A v + 10 * (Fintype.card V : ℝ) ^ 3 := by
  have h1 := count31 (disjoint_compl_right (a := A)) (lk (nonEdges G) v) lk_card4
  simp only [mem_lk_iff nonEdges_card] at h1
  have h2 := repeats v Aᶜ A A A (card_le_n _) (card_le_n _) (card_le_n _) (card_le_n _)
  have h3 : ((typ A Aᶜ (lk (nonEdges G) v) 3 1).card : ℝ) ≤ degD G A v := by
    refine Nat.cast_le.2 (typ_lk_le _ fun T hT hn h3 h1 => mem_diffs.2 (Or.inr ⟨?_, (mem_nonEdges.1 hn).2⟩))
    rw [mem_odd', insert_inter_of_mem hv, insert_inter_of_notMem (by simpa using hv),
      card_insert_of_notMem fun h => hT (mem_inter.1 h).1]
    omega
  calc miss₁ G A v ≤ ∑ z ∈ Aᶜ, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A,
        (χ[({v, z, p, q, r} : Finset V) ∈ nonEdges G] + χ[({v, z, p, q, r} : Finset V).card ≠ 5]) :=
        Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
          Finset.sum_le_sum fun r _ => chi_notMem G _
    _ ≤ _ := by simp only [Finset.sum_add_distrib]; linarith

/-- `v ∉ A`: missing quadruples of type 0. -/
theorem miss₀_le {v : V} (hv : v ∉ A) : miss₀ G A v ≤ 24 * degD G A v + 10 * (Fintype.card V : ℝ) ^ 3 := by
  have h1 := count40 (disjoint_compl_right (a := A)) (lk (nonEdges G) v) lk_card4
  simp only [mem_lk_iff nonEdges_card] at h1
  have h2 := repeats v A A A A (card_le_n _) (card_le_n _) (card_le_n _) (card_le_n _)
  have h3 : ((typ A Aᶜ (lk (nonEdges G) v) 4 0).card : ℝ) ≤ degD G A v := by
    refine Nat.cast_le.2 (typ_lk_le _ fun T hT hn h3 h1 => mem_diffs.2 (Or.inr ⟨?_, (mem_nonEdges.1 hn).2⟩))
    rw [mem_odd', insert_inter_of_notMem hv, insert_inter_of_mem (by simpa using hv),
      card_insert_of_notMem fun h => hT (mem_inter.1 h).1]
    omega
  calc miss₀ G A v ≤ ∑ z ∈ A, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A,
        (χ[({v, z, p, q, r} : Finset V) ∈ nonEdges G] + χ[({v, z, p, q, r} : Finset V).card ≠ 5]) :=
        Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
          Finset.sum_le_sum fun r _ => chi_notMem G _
    _ ≤ _ := by simp only [Finset.sum_add_distrib]; linarith

/-- `v ∉ A`: quadruples of type 1 in the link give edges outside of `O(A, V \ A)`. -/
theorem le_miss₁ {v : V} (hv : v ∉ A) :
    (Aᶜ.card : ℝ) * (A.card : ℝ) ^ 3 ≤ miss₁ G A v + 6 * degD G A v := by
  have h1 := count31 (disjoint_compl_right (a := A)) (lk G.edges v) lk_card4
  simp only [mem_lk_iff G.card_eq_five] at h1
  have h3 : ((typ A Aᶜ (lk G.edges v) 3 1).card : ℝ) ≤ degD G A v := by
    refine Nat.cast_le.2 (typ_lk_le _ fun T hT hn h3 h1 => mem_diffs.2 (Or.inl ⟨hn, ?_⟩))
    rw [mem_odd', insert_inter_of_notMem hv, insert_inter_of_mem (by simpa using hv),
      card_insert_of_notMem fun h => hT (mem_inter.1 h).1]
    omega
  have h4 : miss₁ G A v = Aᶜ.card * (A.card * (A.card * A.card)) -
      ∑ z ∈ Aᶜ, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, χ[({v, z, p, q, r} : Finset V) ∈ G.edges] := by
    have cc : ∀ (P : Prop) [Decidable P], χ[¬ P] = 1 - χ[P] := by
      intro P _; by_cases h : P <;> simp [h]
    simp only [miss₁, cc, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Aᶜ.card : ℝ) * (A.card : ℝ) ^ 3 = Aᶜ.card * (A.card * (A.card * A.card)) := by ring
  linarith

/-- The missing quintuples with one entry outside of `A`. -/
theorem total₁ : ∑ z ∈ Aᶜ, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[({z, p, q, r, s} : Finset V) ∉ G.edges] ≤
    24 * (dist G (odd A) : ℝ) + 10 * (Fintype.card V : ℝ) ^ 4 := by
  have h1 := count41 (disjoint_compl_right (a := A)) (nonEdges G) nonEdges_card
  have h2 : ∑ z ∈ Aᶜ, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[({z, p, q, r, s} : Finset V).card ≠ 5] ≤
      Aᶜ.card * (10 * (Fintype.card V : ℝ) ^ 3) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun z _ =>
      repeats z A A A A (card_le_n _) (card_le_n _) (card_le_n _) (card_le_n _)
  have h3 : ((typ A Aᶜ (nonEdges G) 4 1).card : ℝ) ≤ dist G (odd A) := by
    refine Nat.cast_le.2 (Finset.card_le_card fun e he => mem_diffs.2 (Or.inr ⟨?_, ?_⟩))
    · rw [mem_odd']; have := (mem_typ.1 he).2; omega
    · exact (mem_nonEdges.1 (mem_typ.1 he).1).2
  have h4 := mul_le_mul_of_nonneg_right (card_le_n Aᶜ) (show 0 ≤ 10 * (Fintype.card V : ℝ) ^ 3 by positivity)
  calc _ ≤ ∑ z ∈ Aᶜ, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A,
        (χ[({z, p, q, r, s} : Finset V) ∈ nonEdges G] + χ[({z, p, q, r, s} : Finset V).card ≠ 5]) :=
        Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => chi_notMem G _
    _ ≤ _ := by simp only [Finset.sum_add_distrib]; linarith

/-- The missing quintuples with three entries outside of `A`. -/
theorem total₃ : ∑ x ∈ Aᶜ, ∑ y ∈ Aᶜ, ∑ z ∈ Aᶜ, ∑ p ∈ A, ∑ q ∈ A, χ[({x, y, z, p, q} : Finset V) ∉ G.edges] ≤
    24 * (dist G (odd A) : ℝ) + 10 * (Fintype.card V : ℝ) ^ 4 := by
  have h1 := count23 (disjoint_compl_right (a := A)) (nonEdges G) nonEdges_card
  have h2 : ∑ x ∈ Aᶜ, ∑ y ∈ Aᶜ, ∑ z ∈ Aᶜ, ∑ p ∈ A, ∑ q ∈ A, χ[({x, y, z, p, q} : Finset V).card ≠ 5] ≤
      Aᶜ.card * (10 * (Fintype.card V : ℝ) ^ 3) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun z _ =>
      repeats z Aᶜ Aᶜ A A (card_le_n _) (card_le_n _) (card_le_n _) (card_le_n _)
  have h3 : ((typ A Aᶜ (nonEdges G) 2 3).card : ℝ) ≤ dist G (odd A) := by
    refine Nat.cast_le.2 (Finset.card_le_card fun e he => mem_diffs.2 (Or.inr ⟨?_, ?_⟩))
    · rw [mem_odd']; have := (mem_typ.1 he).2; omega
    · exact (mem_nonEdges.1 (mem_typ.1 he).1).2
  have h4 := mul_le_mul_of_nonneg_right (card_le_n Aᶜ) (show 0 ≤ 10 * (Fintype.card V : ℝ) ^ 3 by positivity)
  have h5 : (0 : ℝ) ≤ dist G (odd A) := Nat.cast_nonneg _
  calc _ ≤ ∑ x ∈ Aᶜ, ∑ y ∈ Aᶜ, ∑ z ∈ Aᶜ, ∑ p ∈ A, ∑ q ∈ A,
        (χ[({x, y, z, p, q} : Finset V) ∈ nonEdges G] + χ[({x, y, z, p, q} : Finset V).card ≠ 5]) :=
        Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => chi_notMem G _
    _ ≤ _ := by simp only [Finset.sum_add_distrib]; linarith

/-- The vertices whose link does not fit to their part. -/
noncomputable def wrong (G : FiveGraph V) (A : Finset V) (t : ℝ) : Finset V := by
  classical
  exact univ.filter fun v => (v ∈ A ∧ t < miss₁ G A v) ∨ (v ∉ A ∧ (t < miss₀ G A v ∨ miss₁ G A v ≤ t))

theorem mem_wrong {t : ℝ} {v : V} : v ∈ wrong G A t ↔
    (v ∈ A ∧ t < miss₁ G A v) ∨ (v ∉ A ∧ (t < miss₀ G A v ∨ miss₁ G A v ≤ t)) := by
  simp [wrong]

/-- There are few such vertices. -/
theorem card_wrong {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 100) (hn : 20 / τ ≤ Fintype.card V)
    (hA : 65 / 100 * (Fintype.card V : ℝ) ≤ A.card) (hB : 3 / 10 * (Fintype.card V : ℝ) ≤ Aᶜ.card) :
    ((wrong G A (τ * (Fintype.card V : ℝ) ^ 4)).card : ℝ) ≤
      240 / τ * (dist G (odd A) / (Fintype.card V : ℝ) ^ 4) := by
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ) with hndef
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hn4 : 0 < n ^ 4 := by positivity
  have h10 : 10 * n ^ 3 ≤ τ / 2 * n ^ 4 := by
    have : 20 ≤ τ * n := by rwa [div_le_iff₀' hτ] at hn
    nlinarith [show 0 < n ^ 3 by positivity]
  have hd : ∀ v ∈ wrong G A (τ * n ^ 4), τ / 48 * n ^ 4 ≤ degD G A v := by
    intro v hv
    rcases mem_wrong.1 hv with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
    · have := miss₁_le (G := G) h1
      have h0 : (0 : ℝ) ≤ degD G A v := Nat.cast_nonneg _
      linarith
    · have := miss₀_le (G := G) h1
      linarith
    · have h3 := le_miss₁ (G := G) h1
      have h4 : 3 / 10 * n * (65 / 100 * n) ^ 3 ≤ Aᶜ.card * (A.card : ℝ) ^ 3 :=
        mul_le_mul hB (pow_le_pow_left₀ (by positivity) hA 3) (by positivity) (by positivity)
      nlinarith
  have h1 : (wrong G A (τ * n ^ 4)).card * (τ / 48 * n ^ 4) ≤ 5 * (dist G (odd A) : ℝ) := by
    calc _ ≤ ∑ v ∈ wrong G A (τ * n ^ 4), (degD G A v : ℝ) := by
          rw [← nsmul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ hd
      _ ≤ ∑ v, (degD G A v : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => Nat.cast_nonneg _
      _ = _ := by exact_mod_cast sum_degD G A
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  linarith

end Turan5.Local
