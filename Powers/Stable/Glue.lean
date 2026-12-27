import Powers.Steps

/-!
# The bound of the certificates on a set of pairs `(p, a)`, and how to glue such bounds
-/

namespace Powers

open Finset

/-- `RangeBound` for a set `Q` of pairs `(p, a)`. -/
def RangeOn (Q : Set (ℝ × ℝ)) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ p : ℝ, ∀ n ≥ n₀, ∀ (G : KGraph 4 (Fin n)) (A : Finset (Fin n)), Setup G A → (p, ratio A) ∈ Q →
    ∀ e : ℝ, 0 ≤ e → (∀ X : Finset (Fin n), |equalErr G p X| ≤ e * (n : ℝ) ^ 3) →
      6 * G.S p / (n : ℝ) ^ (3 + p) + c * (missing G A / (n : ℝ) ^ 4) ≤ 6 * lam 4 p + C * (e + 1 / n)

theorem rangeBound_iff (I J : Set ℝ) : RangeBound I J ↔ RangeOn (I ×ˢ J) := by
  constructor
  · rintro ⟨c, C, hc, hC, n₀, h⟩
    exact ⟨c, C, hc, hC, n₀, fun p n hn G A hs hQ => h p hQ.1 n hn G A hs hQ.2⟩
  · rintro ⟨c, C, hc, hC, n₀, h⟩
    exact ⟨c, C, hc, hC, n₀, fun p hp n hn G A hs ha => h p n hn G A hs ⟨hp, ha⟩⟩

theorem missing_nonneg {n : ℕ} {G : KGraph 4 (Fin n)} {A : Finset (Fin n)} (h : Setup G A) : 0 ≤ missing G A := by
  refine sum_nonneg fun T hT => sub_nonneg.2 ?_
  obtain ⟨h1, h2⟩ := mem_powersetCard.1 hT
  obtain ⟨T₀, hT₀, rfl⟩ := h.nbhd
  have h3 := nbhd_disjoint h.indep hT₀ (by rw [h2]) h1
  exact_mod_cast card_le_card fun v hv => mem_sdiff.2 ⟨mem_univ v, disjoint_left.1 h3 hv⟩

theorem missing_le (n : ℕ) (G : KGraph 4 (Fin n)) (A : Finset (Fin n)) : missing G A ≤ (n : ℝ) ^ 4 / 6 := by
  have hA : (A.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ A).trans (Fintype.card_fin n).le
  have hB : ((univ \ A).card : ℝ) ≤ n := by exact_mod_cast (card_le_univ _).trans (Fintype.card_fin n).le
  have h1 : missing G A ≤ (A.card.choose 3 : ℝ) * n := by
    refine (sum_le_card_nsmul _ _ (n : ℝ) fun T _ => ?_).trans (by rw [card_powersetCard, nsmul_eq_mul])
    have : (0 : ℝ) ≤ (G.nbhd T).card := Nat.cast_nonneg _
    linarith
  have h2 := choose_le A.card 3
  norm_num [Nat.factorial] at h2
  have h3 : (A.card : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := by gcongr
  have h4 := mul_le_mul_of_nonneg_right (h2.trans (div_le_div_of_nonneg_right h3 (by norm_num))) (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)
  refine h1.trans (h4.trans (le_of_eq ?_))
  ring

theorem RangeOn.mono {Q Q' : Set (ℝ × ℝ)} (h : RangeOn Q) (hQ : Q' ⊆ Q) : RangeOn Q' := by
  obtain ⟨c, C, hc, hC, n₀, h⟩ := h
  exact ⟨c, C, hc, hC, n₀, fun p n hn G A hs hp => h p n hn G A hs (hQ hp)⟩

theorem RangeOn.empty : RangeOn ∅ := ⟨1, 1, one_pos, one_pos, 0, fun _ _ _ _ _ _ h => absurd h (Set.notMem_empty _)⟩

theorem RangeOn.union {Q Q' : Set (ℝ × ℝ)} (h : RangeOn Q) (h' : RangeOn Q') : RangeOn (Q ∪ Q') := by
  obtain ⟨c, C, hc, hC, n₀, h⟩ := h
  obtain ⟨c', C', hc', hC', n₀', h'⟩ := h'
  have aux : ∀ {c₁ C₁ : ℝ} {n : ℕ} {G : KGraph 4 (Fin n)} {A : Finset (Fin n)} {p e : ℝ}, Setup G A → 0 ≤ e → min c c' ≤ c₁ → C₁ ≤ max C C' →
      6 * G.S p / (n : ℝ) ^ (3 + p) + c₁ * (missing G A / (n : ℝ) ^ 4) ≤ 6 * lam 4 p + C₁ * (e + 1 / n) →
      6 * G.S p / (n : ℝ) ^ (3 + p) + min c c' * (missing G A / (n : ℝ) ^ 4) ≤ 6 * lam 4 p + max C C' * (e + 1 / n) := by
    intro c₁ C₁ n G A p e hs he h1 h2 h3
    have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ missing G A / (n : ℝ) ^ 4 from div_nonneg (missing_nonneg hs) (by positivity))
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

/-- Where the bound holds with a margin `m`, the gain is automatic, because `missing ≤ n ^ 4 / 6`. -/
theorem rangeOn_of_margin {Q : Set (ℝ × ℝ)} {m C : ℝ} (hm : 0 < m) (hC : 0 < C) (n₀ : ℕ)
    (h : ∀ p : ℝ, ∀ n ≥ n₀, ∀ (G : KGraph 4 (Fin n)) (A : Finset (Fin n)), Setup G A → (p, ratio A) ∈ Q →
      ∀ e : ℝ, 0 ≤ e → (∀ X : Finset (Fin n), |equalErr G p X| ≤ e * (n : ℝ) ^ 3) →
        6 * G.S p / (n : ℝ) ^ (3 + p) ≤ 6 * lam 4 p - m + C * (e + 1 / n)) : RangeOn Q := by
  refine ⟨6 * m, C, by positivity, hC, n₀, fun p n hn G A hs hp e he hX => ?_⟩
  have h1 := h p n hn G A hs hp e he hX
  have hnR : (0 : ℝ) < n := by
    obtain ⟨v, -⟩ := hs.pos
    exact_mod_cast v.pos
  have h2 : missing G A / (n : ℝ) ^ 4 ≤ 1 / 6 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [missing_le n G A]
  have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 6 * m by positivity)
  linarith

/-- `RangeFour` from a region that contains the whole rectangle. -/
theorem rangeFour_of {Q : Set (ℝ × ℝ)} (h : RangeOn Q)
    (hQ : ∀ p a : ℝ, 1 ≤ p → p ≤ 389 / 100 → 1 / 2 ≤ a → a ≤ 722 / 1000 → (p, a) ∈ Q) : RangeFour :=
  (rangeBound_iff _ _).2 (h.mono fun x hx => hQ x.1 x.2 hx.1.1 hx.1.2 hx.2.1 hx.2.2)

end Powers
