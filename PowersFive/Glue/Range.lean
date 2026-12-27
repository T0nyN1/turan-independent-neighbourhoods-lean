import PowersFive.Steps
import Powers.Stable.Near

/-!
# Gluing of the bounds on sets of pairs `(p, a)`, and of stability on sets of exponents
-/

namespace PowersFive

open Finset Powers

variable {n : ℕ} {G : KGraph 5 (Fin n)} {A : Finset (Fin n)}

theorem nbhd_subset_compl (h : Setup G A) {T : Finset (Fin n)} (hT : T ⊆ A) (hc : T.card = 4) : G.nbhd T ⊆ univ \ A := by
  obtain ⟨T₀, hT₀, rfl⟩ := h.nbhd
  have h3 := nbhd_disjoint h.indep hT₀ (by rw [hc]) hT
  exact fun v hv => mem_sdiff.2 ⟨mem_univ v, disjoint_left.1 h3 hv⟩

theorem missing_nonneg (h : Setup G A) : 0 ≤ missing G A := by
  refine sum_nonneg fun T hT => sub_nonneg.2 ?_
  obtain ⟨h1, h2⟩ := mem_powersetCard.1 hT
  exact_mod_cast card_le_card (nbhd_subset_compl h h1 h2)

theorem card_le_n (A : Finset (Fin n)) : (A.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ A).trans (Fintype.card_fin n).le

theorem missing_le (n : ℕ) (G : KGraph 5 (Fin n)) (A : Finset (Fin n)) : missing G A ≤ (n : ℝ) ^ 5 / 24 := by
  have hA := card_le_n A
  have hB := card_le_n (univ \ A)
  have h1 : missing G A ≤ (A.card.choose 4 : ℝ) * n := by
    refine (sum_le_card_nsmul _ _ (n : ℝ) fun T _ => ?_).trans (by rw [card_powersetCard, nsmul_eq_mul])
    have : (0 : ℝ) ≤ (G.nbhd T).card := Nat.cast_nonneg _
    linarith
  have h2 := choose_le A.card 4
  norm_num [Nat.factorial] at h2
  have h3 : (A.card : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 := by gcongr
  have h4 := mul_le_mul_of_nonneg_right (h2.trans (div_le_div_of_nonneg_right h3 (by norm_num))) (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)
  refine h1.trans (h4.trans (le_of_eq ?_))
  ring

/-! ## `RangeOn` -/

theorem RangeOn.mono {Q Q' : Set (ℝ × ℝ)} (h : RangeOn Q) (hQ : Q' ⊆ Q) : RangeOn Q' := by
  obtain ⟨c, C, hc, hC, n₀, h⟩ := h
  exact ⟨c, C, hc, hC, n₀, fun p n hn G A hs hp => h p n hn G A hs (hQ hp)⟩

theorem RangeOn.empty : RangeOn ∅ := ⟨1, 1, one_pos, one_pos, 0, fun _ _ _ _ _ _ h => absurd h (Set.notMem_empty _)⟩

theorem RangeOn.union {Q Q' : Set (ℝ × ℝ)} (h : RangeOn Q) (h' : RangeOn Q') : RangeOn (Q ∪ Q') := by
  obtain ⟨c, C, hc, hC, n₀, h⟩ := h
  obtain ⟨c', C', hc', hC', n₀', h'⟩ := h'
  have aux : ∀ {c₁ C₁ : ℝ} {n : ℕ} {G : KGraph 5 (Fin n)} {A : Finset (Fin n)} {p e : ℝ}, Setup G A → 0 ≤ e → min c c' ≤ c₁ → C₁ ≤ max C C' →
      24 * G.S p / (n : ℝ) ^ (4 + p) + c₁ * (missing G A / (n : ℝ) ^ 5) ≤ 24 * lam 5 p + C₁ * (e + 1 / n) →
      24 * G.S p / (n : ℝ) ^ (4 + p) + min c c' * (missing G A / (n : ℝ) ^ 5) ≤ 24 * lam 5 p + max C C' * (e + 1 / n) := by
    intro c₁ C₁ n G A p e hs he h1 h2 h3
    have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ missing G A / (n : ℝ) ^ 5 from div_nonneg (missing_nonneg hs) (by positivity))
    have h5 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ e + 1 / (n : ℝ) by positivity)
    linarith
  refine ⟨min c c', max C C', lt_min hc hc', lt_max_of_lt_left hC, max n₀ n₀', fun p n hn G A hs hp e he hX => ?_⟩
  rcases hp with hp | hp
  · exact aux hs he (min_le_left _ _) (le_max_left _ _) (h p n ((le_max_left _ _).trans hn) G A hs hp e he hX)
  · exact aux hs he (min_le_right _ _) (le_max_right _ _) (h' p n ((le_max_right _ _).trans hn) G A hs hp e he hX)

/-- Finitely many regions. -/
theorem RangeOn.biUnion {ι : Type*} (s : Finset ι) (Q : ι → Set (ℝ × ℝ)) (h : ∀ i ∈ s, RangeOn (Q i)) : RangeOn (⋃ i ∈ s, Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RangeOn.empty
  | insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h i (mem_insert_self _ _)).union (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Where the bound holds with a margin `m`, the gain is automatic, because `missing ≤ n ^ 5 / 24`. -/
theorem rangeOn_of_margin {Q : Set (ℝ × ℝ)} {m C : ℝ} (hm : 0 < m) (hC : 0 < C) (n₀ : ℕ)
    (h : ∀ p : ℝ, ∀ n ≥ n₀, ∀ (G : KGraph 5 (Fin n)) (A : Finset (Fin n)), Setup G A → (p, ratio A) ∈ Q →
      ∀ e : ℝ, 0 ≤ e → (∀ X : Finset (Fin n), |equalErr G p X| ≤ e * (n : ℝ) ^ 4) →
        24 * G.S p / (n : ℝ) ^ (4 + p) ≤ 24 * lam 5 p - m + C * (e + 1 / n)) : RangeOn Q := by
  refine ⟨24 * m, C, by positivity, hC, n₀, fun p n hn G A hs hp e he hX => ?_⟩
  have h1 := h p n hn G A hs hp e he hX
  have hnR : (0 : ℝ) < n := by
    obtain ⟨v, -⟩ := hs.pos
    exact_mod_cast v.pos
  have h2 : missing G A / (n : ℝ) ^ 5 ≤ 1 / 24 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [missing_le n G A]
  have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 24 * m by positivity)
  linarith

/-! ## `StableOn` -/

theorem StableOn.mono {I I' : Set ℝ} (h : StableOn I) (hI : I' ⊆ I) : StableOn I' := by
  intro ε hε
  obtain ⟨δ₀, n₀, hδ₀, h⟩ := h ε hε
  exact ⟨δ₀, n₀, hδ₀, fun p hp => h p (hI hp)⟩

theorem StableOn.empty : StableOn ∅ := fun _ _ => ⟨1, 0, one_pos, fun _ hp => absurd hp (Set.notMem_empty _)⟩

theorem StableOn.union {I I' : Set ℝ} (h : StableOn I) (h' : StableOn I') : StableOn (I ∪ I') := by
  intro ε hε
  obtain ⟨δ₀, n₀, hδ₀, h⟩ := h ε hε
  obtain ⟨δ₀', n₀', hδ₀', h'⟩ := h' ε hε
  have aux : ∀ {δ : ℝ} {p : ℝ} {n : ℕ} {G : KGraph 5 (Fin n)}, min δ₀ δ₀' ≤ δ →
      (24 * lam 5 p - min δ₀ δ₀') * (n : ℝ) ^ (4 + p) ≤ 24 * G.S p → (24 * lam 5 p - δ) * (n : ℝ) ^ (4 + p) ≤ 24 * G.S p := by
    intro δ p n G h1 h2
    exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans h2
  refine ⟨min δ₀ δ₀', max n₀ n₀', lt_min hδ₀ hδ₀', fun p hp n hn G hG hS => ?_⟩
  rcases hp with hp | hp
  · exact h p hp n ((le_max_left _ _).trans hn) G hG (aux (min_le_left _ _) hS)
  · exact h' p hp n ((le_max_right _ _).trans hn) G hG (aux (min_le_right _ _) hS)

theorem StableOn.biUnion {ι : Type*} (s : Finset ι) (I : ι → Set ℝ) (h : ∀ i ∈ s, StableOn (I i)) : StableOn (⋃ i ∈ s, I i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using StableOn.empty
  | insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h i (mem_insert_self _ _)).union (ih fun j hj => h j (mem_insert_of_mem hj))

end PowersFive
