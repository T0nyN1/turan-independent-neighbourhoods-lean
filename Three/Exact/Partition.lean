import Three.Exact.LinkShape

/-! # Step 3: a better partition -/

set_option linter.unusedSectionVars false

namespace Three.Exact

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

local notation "n" => (Fintype.card V : ℝ)

theorem card_KA (A : Finset V) : ((KA A).card : ℝ) = (A.card : ℝ) ^ 2 - A.card := by
  have : KA A = A.offDiag := by
    ext ⟨x, y⟩
    simp [KA, mem_offDiag]
  rw [this, Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
  push_cast
  ring

theorem card_KAB (A : Finset V) : ((KAB A).card : ℝ) = 2 * A.card * (n - A.card) := by
  have : KAB A = (A ×ˢ Aᶜ) ∪ (Aᶜ ×ˢ A) := by
    ext ⟨x, y⟩
    simp [KAB]
  have hd : Disjoint (A ×ˢ Aᶜ) (Aᶜ ×ˢ A) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [mem_product, mem_compl] at h1 h2
    exact h2.1 h1.1
  rw [this, Finset.card_union_of_disjoint hd, Finset.card_product, Finset.card_product,
    Finset.card_compl, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub (Finset.card_le_univ A)]
  ring

theorem disjoint_KA_KAB (A : Finset V) : Disjoint (KA A) (KAB A) := by
  rw [Finset.disjoint_left]
  rintro ⟨x, y⟩ h1 h2
  simp only [KA, KAB, mem_filter, mem_univ, true_and] at h1 h2
  tauto

theorem card_symmDiff_KA_KAB (A : Finset V) :
    ((symmDiff (KA A) (KAB A)).card : ℝ) = (KA A).card + (KAB A).card := by
  rw [(disjoint_KA_KAB A).symmDiff_eq_sup,
    Finset.card_union_of_disjoint (disjoint_KA_KAB A), Nat.cast_add]

/-- The link of a vertex outside `A` in `odd A`. -/
theorem link_odd_of_notMem (A : Finset V) {v : V} (hv : v ∉ A) :
    link (odd A) v = KA A := by
  ext ⟨x, y⟩
  simp only [mem_link, odd_adj, KA, mem_filter, mem_univ, true_and, hv, false_and,
    false_or, not_false_eq_true, true_and]
  constructor
  · rintro ⟨⟨-, -, hxy⟩, hx, hy⟩
    exact ⟨hx, hy, hxy⟩
  · rintro ⟨hx, hy, hxy⟩
    exact ⟨⟨fun h => hv (h ▸ hx), fun h => hv (h ▸ hy), hxy⟩, hx, hy⟩

/-- The link of a vertex of `A` in `odd A` is `K(A, B)` without the pairs that contain the
vertex. -/
theorem card_symmDiff_link_odd_KAB (A : Finset V) {v : V} (hv : v ∈ A) :
    ((symmDiff (link (odd A) v) (KAB A)).card : ℝ) ≤ 2 * n := by
  have hsub : symmDiff (link (odd A) v) (KAB A)
      ⊆ (({v} : Finset V) ×ˢ (univ : Finset V)) ∪ ((univ : Finset V) ×ˢ ({v} : Finset V)) := by
    rintro ⟨x, y⟩ h
    simp only [Finset.mem_symmDiff, mem_link, odd_adj, KAB, mem_filter, mem_univ,
      true_and, hv, not_true_eq_false, false_and, or_false] at h
    simp only [mem_union, mem_product, mem_singleton, mem_univ, and_true, true_and]
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hx, hy⟩ := hcon
    have hx' : v ≠ x := fun h => hx h.symm
    have hy' : v ≠ y := fun h => hy h.symm
    have hxy : (x ∈ A ∧ y ∉ A ∨ x ∉ A ∧ y ∈ A) → x ≠ y := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) rfl
      · exact h2 h1
      · exact h1 h2
    tauto
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  simp only [Finset.card_product, Finset.card_singleton, Finset.card_univ, one_mul, mul_one]
    at h1
  have h2 : ((symmDiff (link (odd A) v) (KAB A)).card : ℝ)
      ≤ ((Fintype.card V + Fintype.card V : ℕ) : ℝ) := Nat.cast_le.2 h1
  push_cast at h2
  linarith

/-- Pairs with a coordinate in `M`. -/
theorem card_cross_le (M : Finset V) :
    (((M ×ˢ (univ : Finset V)) ∪ ((univ : Finset V) ×ˢ M)).card : ℝ) ≤ 2 * M.card * n := by
  have h1 := Finset.card_union_le (M ×ˢ (univ : Finset V)) ((univ : Finset V) ×ˢ M)
  simp only [Finset.card_product, Finset.card_univ] at h1
  have h2 : (((M ×ˢ (univ : Finset V)) ∪ ((univ : Finset V) ×ˢ M)).card : ℝ)
      ≤ ((M.card * Fintype.card V + Fintype.card V * M.card : ℕ) : ℝ) := Nat.cast_le.2 h1
  push_cast at h2
  linarith

/-- Changing the class of a few vertices changes `K(A, B)` in few pairs. -/
theorem card_symmDiff_KAB_le (A W : Finset V) :
    ((symmDiff (KAB A) (KAB W)).card : ℝ) ≤ 2 * (symmDiff W A).card * n := by
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) (card_cross_le (symmDiff W A))
  rintro ⟨x, y⟩ h
  simp only [Finset.mem_symmDiff, KAB, mem_filter, mem_univ, true_and] at h
  simp only [mem_union, mem_product, mem_univ, and_true, true_and, Finset.mem_symmDiff]
  tauto

/-- Changing the class of a few vertices changes `K(A)` in few pairs. -/
theorem card_symmDiff_KA_le (A W : Finset V) :
    ((symmDiff (KA A) (KA W)).card : ℝ) ≤ 2 * (symmDiff W A).card * n := by
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) (card_cross_le (symmDiff W A))
  rintro ⟨x, y⟩ h
  simp only [Finset.mem_symmDiff, KA, mem_filter, mem_univ, true_and] at h
  simp only [mem_union, mem_product, mem_univ, and_true, true_and, Finset.mem_symmDiff]
  tauto

/-- The sizes of two sets differ by at most the size of their symmetric difference. -/
theorem abs_card_sub_le (A W : Finset V) :
    |(W.card : ℝ) - A.card| ≤ (symmDiff W A).card := by
  have h1 : W.card ≤ A.card + (symmDiff W A).card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro x hx
    simp only [mem_union, Finset.mem_symmDiff]
    tauto
  have h2 : A.card ≤ W.card + (symmDiff W A).card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro x hx
    simp only [mem_union, Finset.mem_symmDiff]
    tauto
  have h1' : (W.card : ℝ) ≤ A.card + (symmDiff W A).card := by exact_mod_cast h1
  have h2' : (A.card : ℝ) ≤ W.card + (symmDiff W A).card := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-- A vertex whose link has the shape of the other class differs from `odd A` in many triples. -/
theorem large_diff (G : ThreeGraph V) (A : Finset V) (hn : 0 < n) {α ηA ηB m : ℝ}
    (hα : (A.card : ℝ) = α * n) (hm1 : m + ηA ≤ α ^ 2 - α / n + 2 * α * (1 - α))
    (hm2 : m + ηB + 2 / n ≤ α ^ 2 - α / n + 2 * α * (1 - α)) (v : V)
    (h : (v ∉ A ∧ ((symmDiff (link G v) (KAB A)).card : ℝ) ≤ ηA * n ^ 2) ∨
      (v ∈ A ∧ ((symmDiff (link G v) (KA A)).card : ℝ) ≤ ηB * n ^ 2)) :
    m * n ^ 2 ≤ ((symmDiff (link G v) (link (odd A) v)).card : ℝ) := by
  have hn2 : 0 ≤ n ^ 2 := by positivity
  have hK : ((symmDiff (KA A) (KAB A)).card : ℝ) = (α ^ 2 - α / n + 2 * α * (1 - α)) * n ^ 2 := by
    rw [card_symmDiff_KA_KAB, card_KA, card_KAB, hα]; field_simp
  have k1 := mul_le_mul_of_nonneg_right hm1 hn2
  have k2 := mul_le_mul_of_nonneg_right hm2 hn2
  have k3 : (m + ηB + 2 / n) * n ^ 2 = m * n ^ 2 + ηB * n ^ 2 + 2 * n := by field_simp
  have t1 : ((symmDiff (KA A) (KAB A)).card : ℝ)
      ≤ (symmDiff (link G v) (KA A)).card + (symmDiff (link G v) (KAB A)).card := by
    have := card_symmDiff_triangle (KA A) (link G v) (KAB A)
    rw [symmDiff_comm (KA A) (link G v)] at this
    exact_mod_cast this
  rcases h with ⟨hv, h⟩ | ⟨hv, h⟩
  · rw [link_odd_of_notMem A hv]
    linarith
  · have t2 : ((symmDiff (link G v) (KAB A)).card : ℝ)
        ≤ (symmDiff (link G v) (link (odd A) v)).card
          + (symmDiff (link (odd A) v) (KAB A)).card := by
      exact_mod_cast card_symmDiff_triangle (link G v) (link (odd A) v) (KAB A)
    have t3 := card_symmDiff_link_odd_KAB A hv
    linarith

/-- If every vertex of `M` differs from `odd A` in many triples, `M` is small. -/
theorem card_moved_le (G : ThreeGraph V) (A : Finset V) (hn : 0 < n) (M : Finset V) {D m μ : ℝ}
    (hdiff : ((diff G (odd A)).card : ℝ) ≤ D * n ^ 3) (hm : 0 < m) (hμ : D ≤ μ * m)
    (hM : ∀ v ∈ M, m * n ^ 2 ≤ ((symmDiff (link G v) (link (odd A) v)).card : ℝ)) :
    (M.card : ℝ) ≤ μ * n := by
  have h1 : (M.card : ℝ) * (m * n ^ 2) ≤ (diff G (odd A)).card := by
    rw [card_diff_eq_sum_link, Nat.cast_sum]
    calc (M.card : ℝ) * (m * n ^ 2) = ∑ _v ∈ M, (m * n ^ 2) := by simp
      _ ≤ ∑ v ∈ M, ((symmDiff (link G v) (link (odd A) v)).card : ℝ) := sum_le_sum hM
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
  have h2 := mul_le_mul_of_nonneg_right hμ (by positivity : 0 ≤ n ^ 3)
  have h3 : (M.card : ℝ) * (m * n ^ 2) ≤ μ * n * (m * n ^ 2) := by
    calc _ ≤ D * n ^ 3 := h1.trans hdiff
      _ ≤ μ * m * n ^ 3 := h2
      _ = _ := by ring
  exact le_of_mul_le_mul_right h3 (by positivity)

/-- Step 3. -/
theorem better_partition (G : ThreeGraph V) (A : Finset V) (hn : 0 < n) {α ηA ηB D m μ : ℝ}
    (hα : (A.card : ℝ) = α * n) (hdiff : ((diff G (odd A)).card : ℝ) ≤ D * n ^ 3)
    (hm1 : m + ηA ≤ α ^ 2 - α / n + 2 * α * (1 - α))
    (hm2 : m + ηB + 2 / n ≤ α ^ 2 - α / n + 2 * α * (1 - α)) (hm : 0 < m) (hμ : D ≤ μ * m)
    (hlink : ∀ v, ((symmDiff (link G v) (KAB A)).card : ℝ) ≤ ηA * n ^ 2 ∨
      ((symmDiff (link G v) (KA A)).card : ℝ) ≤ ηB * n ^ 2) :
    ∃ W : Finset V, |(W.card : ℝ) - α * n| ≤ μ * n ∧
      (∀ v ∈ W, ((symmDiff (link G v) (KAB W)).card : ℝ) ≤ (ηA + 2 * μ) * n ^ 2) ∧
      (∀ v ∉ W, ((symmDiff (link G v) (KA W)).card : ℝ) ≤ (ηB + 2 * μ) * n ^ 2) := by
  classical
  -- `W` is the set of vertices of type `A`
  obtain ⟨W, hW⟩ : ∃ W : Finset V, ∀ v, v ∈ W ↔
      ((symmDiff (link G v) (KAB A)).card : ℝ) ≤ ηA * n ^ 2 :=
    ⟨univ.filter fun v => ((symmDiff (link G v) (KAB A)).card : ℝ) ≤ ηA * n ^ 2, fun v => by simp⟩
  have hW' : ∀ v, v ∉ W → ((symmDiff (link G v) (KA A)).card : ℝ) ≤ ηB * n ^ 2 := fun v hv =>
    (hlink v).resolve_left fun h => hv ((hW v).2 h)
  -- few vertices change sides
  have hM : ((symmDiff W A).card : ℝ) ≤ μ * n :=
    card_moved_le G A hn (symmDiff W A) hdiff hm hμ fun v hv => by
      apply large_diff G A hn hα hm1 hm2 v
      rcases Finset.mem_symmDiff.1 hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h2, (hW v).1 h1⟩
      · exact Or.inr ⟨h1, hW' v h2⟩
  have hMn := mul_le_mul_of_nonneg_right hM hn.le
  refine ⟨W, ?_, ?_, ?_⟩
  · rw [← hα]; exact (abs_card_sub_le A W).trans hM
  · intro v hv
    have t : ((symmDiff (link G v) (KAB W)).card : ℝ)
        ≤ (symmDiff (link G v) (KAB A)).card + (symmDiff (KAB A) (KAB W)).card := by
      exact_mod_cast card_symmDiff_triangle (link G v) (KAB A) (KAB W)
    have k := card_symmDiff_KAB_le A W
    have := (hW v).1 hv
    linarith
  · intro v hv
    have t : ((symmDiff (link G v) (KA W)).card : ℝ)
        ≤ (symmDiff (link G v) (KA A)).card + (symmDiff (KA A) (KA W)).card := by
      exact_mod_cast card_symmDiff_triangle (link G v) (KA A) (KA W)
    have k := card_symmDiff_KA_le A W
    have := hW' v hv
    linarith

end Three.Exact
