import PowersFive.Dual.Types
import PowersFive.Dual.Weak
import PowersFive.Glue

/-!
# The four atoms of a selected 4-set
-/

namespace PowersFive.Dual

open Finset Powers

variable {n : ℕ} {G : KGraph 5 (Fin n)} {A : Finset (Fin n)}

/-- `|N(T) ∩ A| / n` -/
noncomputable def xx (G : KGraph 5 (Fin n)) (A T : Finset (Fin n)) : ℝ := ((G.nbhd T ∩ A).card : ℝ) / n

/-- `|N(T) \ A| / n` -/
noncomputable def yy (G : KGraph 5 (Fin n)) (A T : Finset (Fin n)) : ℝ := ((G.nbhd T \ A).card : ℝ) / n

theorem xx_nonneg (T : Finset (Fin n)) : 0 ≤ xx G A T := by unfold xx; positivity
theorem yy_nonneg (T : Finset (Fin n)) : 0 ≤ yy G A T := by unfold yy; positivity

theorem xx_add_yy (T : Finset (Fin n)) : xx G A T + yy G A T = ((G.nbhd T).card : ℝ) / n := by
  unfold xx yy
  rw [← add_div, ← Nat.cast_add, card_inter_add_card_sdiff]

theorem ratio_eq (A : Finset (Fin n)) : ratio A = (A.card : ℝ) / n := by unfold ratio; rw [Fintype.card_fin]

theorem compl_div (hn : 1 ≤ n) (A : Finset (Fin n)) : ((univ \ A).card : ℝ) / n = 1 - ratio A := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := card_add_card_compl A
  rw [Fintype.card_fin, compl_eq_univ_sdiff] at h
  have h' : (A.card : ℝ) + ((univ \ A).card : ℝ) = n := by exact_mod_cast h
  rw [ratio_eq, eq_sub_iff_add_eq, ← add_div, add_comm, h', div_self hn0.ne']

theorem yy_le (hn : 1 ≤ n) (T : Finset (Fin n)) : yy G A T ≤ 1 - ratio A := by
  rw [← compl_div hn]
  unfold yy
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card (sdiff_subset_sdiff (subset_univ _) le_rfl))) (Nat.cast_nonneg _)

theorem one_le_n (h : Setup G A) : 1 ≤ n := by
  obtain ⟨v, -⟩ := h.pos
  exact v.pos

/-- `A` itself is the neighbourhood of a 4-set. -/
theorem exists_base (h : Setup G A) : ∃ T : Finset (Fin n), T.card = 4 ∧ xx G A T = ratio A ∧ yy G A T = 0 := by
  obtain ⟨T, hT, hA⟩ := h.nbhd
  refine ⟨T, by omega, ?_, ?_⟩
  · unfold xx; rw [hA, inter_self, ratio_eq]
  · unfold yy; rw [hA, sdiff_self]; simp

/-- A 4-set with the largest `k x + y`. -/
theorem exists_select (h : Setup G A) (k : ℝ) : ∃ S : Finset (Fin n), S.card = 4 ∧
    ∀ T : Finset (Fin n), T.card = 4 → k * xx G A T + yy G A T ≤ k * xx G A S + yy G A S := by
  obtain ⟨T, hT, -⟩ := exists_base h
  obtain ⟨S, hS, hmax⟩ := exists_max_image ((univ : Finset (Fin n)).powersetCard 4) (fun T => k * xx G A T + yy G A T)
    ⟨T, mem_powersetCard.2 ⟨subset_univ _, hT⟩⟩
  exact ⟨S, (mem_powersetCard.1 hS).2, fun T hT => hmax T (mem_powersetCard.2 ⟨subset_univ _, hT⟩)⟩

/-! ## The atoms -/

/-- The atom of a vertex: `0` for `A ∩ N`, `1` for `A \ N`, `2` for `N \ A`, `3` for the others. -/
def atom (A N : Finset (Fin n)) (v : Fin n) : Fin 4 := if v ∈ A then (if v ∈ N then 0 else 1) else (if v ∈ N then 2 else 3)

theorem atom_zero {N : Finset (Fin n)} {v : Fin n} : atom A N v = 0 ↔ v ∈ A ∧ v ∈ N := by unfold atom; split_ifs <;> simp_all
theorem atom_one {N : Finset (Fin n)} {v : Fin n} : atom A N v = 1 ↔ v ∈ A ∧ v ∉ N := by unfold atom; split_ifs <;> simp_all
theorem atom_two {N : Finset (Fin n)} {v : Fin n} : atom A N v = 2 ↔ v ∉ A ∧ v ∈ N := by unfold atom; split_ifs <;> simp_all
theorem atom_three {N : Finset (Fin n)} {v : Fin n} : atom A N v = 3 ↔ v ∉ A ∧ v ∉ N := by unfold atom; split_ifs <;> simp_all

theorem atom_A {N : Finset (Fin n)} {v : Fin n} : (atom A N v = 0 ∨ atom A N v = 1) ↔ v ∈ A := by rw [atom_zero, atom_one]; tauto
theorem atom_N {N : Finset (Fin n)} {v : Fin n} : (atom A N v = 0 ∨ atom A N v = 2) ↔ v ∈ N := by rw [atom_zero, atom_two]; tauto

/-- Counting a set by the atoms, inside and outside `A`. -/
theorem card_atoms (A N W : Finset (Fin n)) :
    (W.filter fun v => atom A N v = 0).card + (W.filter fun v => atom A N v = 1).card = (W ∩ A).card ∧
      (W.filter fun v => atom A N v = 2).card + (W.filter fun v => atom A N v = 3).card = (W \ A).card := by
  constructor
  · rw [← card_union_of_disjoint (disjoint_filter.2 fun v _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))]
    congr 1
    ext v
    simp only [mem_union, mem_filter, mem_inter, atom_zero, atom_one]; tauto
  · rw [← card_union_of_disjoint (disjoint_filter.2 fun v _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))]
    congr 1
    ext v
    simp only [mem_union, mem_filter, mem_sdiff, atom_two, atom_three]; tauto

theorem sz_atom (hn : 1 ≤ n) (S : Finset (Fin n)) : sz (atom A (G.nbhd S)) = atoms (ratio A) (xx G A S) (yy G A S) := by
  have hc := compl_div hn A
  have h0 : cell (atom A (G.nbhd S)) 0 = G.nbhd S ∩ A := by ext v; simp only [cell, mem_filter, mem_univ, true_and, atom_zero, mem_inter]; tauto
  have h2 : cell (atom A (G.nbhd S)) 2 = G.nbhd S \ A := by ext v; simp only [cell, mem_filter, mem_univ, true_and, atom_two, mem_sdiff]; tauto
  obtain ⟨h3, h4⟩ := card_atoms A (G.nbhd S) (univ : Finset (Fin n))
  rw [univ_inter] at h3
  have h3' : sz (atom A (G.nbhd S)) 0 + sz (atom A (G.nbhd S)) 1 = ratio A := by
    unfold sz cell; rw [← add_div, ← Nat.cast_add, h3, ratio_eq]
  have h4' : sz (atom A (G.nbhd S)) 2 + sz (atom A (G.nbhd S)) 3 = 1 - ratio A := by
    unfold sz cell; rw [← add_div, ← Nat.cast_add, h4, hc]
  have e0 : sz (atom A (G.nbhd S)) 0 = xx G A S := by unfold sz xx; rw [h0]
  have e2 : sz (atom A (G.nbhd S)) 2 = yy G A S := by unfold sz yy; rw [h2]
  funext i
  fin_cases i
  · exact e0
  · change sz (atom A (G.nbhd S)) 1 = ratio A - xx G A S; linarith
  · exact e2
  · change sz (atom A (G.nbhd S)) 3 = 1 - ratio A - yy G A S; linarith

theorem part_A (N : Finset (Fin n)) (t : Fin 4 → Fin n) :
    part G (atom A N) t 0 + part G (atom A N) t 1 = xx G A (univ.image t) ∧ part G (atom A N) t 2 + part G (atom A N) t 3 = yy G A (univ.image t) := by
  obtain ⟨h1, h2⟩ := card_atoms A N (G.nbhd (univ.image t))
  unfold part xx yy
  constructor
  · rw [← add_div, ← Nat.cast_add, h1]
  · rw [← add_div, ← Nat.cast_add, h2]

theorem cnt_eq_zero {w : Fin 4 → Fin 4} {i : Fin 4} : cnt w i = 0 ↔ ∀ j, w j ≠ i := by
  unfold cnt
  rw [card_eq_zero, filter_eq_empty_iff]
  simp

/-- All tuples of the type lie in the set `W` if two atoms are avoided. -/
theorem part_eq_zero {N W : Finset (Fin n)} (hG : G.IndepNbhds) {T₀ : Finset (Fin n)} (hT₀ : T₀.card = 4) (hW : G.nbhd T₀ = W) {t : Fin 4 → Fin n}
    (ht : ∀ j, t j ∈ W) {i : Fin 4} (hi : ∀ v, atom A N v = i → v ∈ W) : part G (atom A N) t i = 0 := by
  unfold part
  have : (G.nbhd (univ.image t)).filter (fun v => atom A N v = i) = ∅ := by
    rw [filter_eq_empty_iff]
    intro v hv h1
    by_cases hinj : Function.Injective t
    · have hc : (univ.image t).card = 4 := by rw [card_image_of_injective _ hinj]; simp
      have hs : univ.image t ⊆ G.nbhd T₀ := by
        intro u hu
        obtain ⟨j, -, rfl⟩ := mem_image.1 hu
        rw [hW]; exact ht j
      have hd := nbhd_disjoint hG (by rw [hT₀]) (by rw [hc]) hs
      exact disjoint_left.1 hd hv (by rw [hW]; exact hi v h1)
    · rw [nbhd_image_of_not_inj G hinj] at hv
      exact absurd hv (notMem_empty v)
  rw [this]; simp

/-- The point of a tuple lies in the polytope of its type. -/
theorem point_mem (h : Setup G A) {S : Finset (Fin n)} (hS : S.card = 4) {kap : ℝ} (hkap : 0 ≤ kap)
    (hmax : ∀ T : Finset (Fin n), T.card = 4 → kap * xx G A T + yy G A T ≤ kap * xx G A S + yy G A S) {H : List (ℝ × ℝ)}
    (hH : ∀ h ∈ H, 0 ≤ h.1 ∧ ∀ T : Finset (Fin n), T.card = 4 → h.1 * xx G A T + yy G A T ≤ h.2) (t : Fin 4 → Fin n) :
    Point (ratio A) kap (xx G A S) (yy G A S) H (cnt fun j => atom A (G.nbhd S) (t j)) (part G (atom A (G.nbhd S)) t) := by
  have hn := one_le_n h
  obtain ⟨T₀, hT₀, hA⟩ := h.nbhd
  have hT₀' : T₀.card = 4 := by omega
  obtain ⟨e1, e2⟩ := part_A (G := G) (A := A) (G.nbhd S) t
  have hsz := sz_atom (G := G) (A := A) hn S
  have hzero : ¬ Function.Injective t → xx G A (univ.image t) = 0 ∧ yy G A (univ.image t) = 0 := fun ht => by
    unfold xx yy; rw [nbhd_image_of_not_inj G ht]; simp
  have hcard : Function.Injective t → (univ.image t).card = 4 := fun ht => by rw [card_image_of_injective _ ht]; simp
  refine ⟨fun i => part_nonneg _ _ _ _, fun i => by rw [← hsz]; exact part_le _ _ _ _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sum_part]
    by_cases ht : Function.Injective t
    · exact codeg_le_a h (hcard ht)
    · unfold cod; rw [nbhd_image_of_not_inj G ht, ratio_eq]; simp; positivity
  · rw [e1, add_assoc, e2]
    by_cases ht : Function.Injective t
    · exact hmax _ (hcard ht)
    · obtain ⟨h1, h2⟩ := hzero ht
      rw [h1, h2]
      have := mul_nonneg hkap (xx_nonneg (G := G) (A := A) S)
      have := yy_nonneg (G := G) (A := A) S
      linarith
  · intro q hq
    rw [e1, add_assoc, e2]
    by_cases ht : Function.Injective t
    · exact (hH q hq).2 _ (hcard ht)
    · obtain ⟨h1, h2⟩ := hzero ht
      -- a tuple without neighbours: compare with `A` itself
      obtain ⟨T, hT, h3, h4⟩ := exists_base h
      have h5 := (hH q hq).2 T hT
      rw [h3, h4] at h5
      rw [h1, h2]
      have : 0 ≤ q.1 * ratio A := mul_nonneg (hH q hq).1 (by rw [ratio_eq]; positivity)
      linarith
  · rintro ⟨h2, h3⟩
    rw [cnt_eq_zero] at h2 h3
    have ht : ∀ j, t j ∈ A := fun j => by
      have h2 := h2 j; have h3 := h3 j
      by_contra hc
      by_cases hv : t j ∈ G.nbhd S
      · exact h2 (atom_two.2 ⟨hc, hv⟩)
      · exact h3 (atom_three.2 ⟨hc, hv⟩)
    exact ⟨part_eq_zero h.indep hT₀' hA ht fun v hv => (atom_zero.1 hv).1, part_eq_zero h.indep hT₀' hA ht fun v hv => (atom_one.1 hv).1⟩
  · rintro ⟨h1, h3⟩
    rw [cnt_eq_zero] at h1 h3
    have ht : ∀ j, t j ∈ G.nbhd S := fun j => by
      have h1 := h1 j; have h3 := h3 j
      by_contra hc
      by_cases hv : t j ∈ A
      · exact h1 (atom_one.2 ⟨hv, hc⟩)
      · exact h3 (atom_three.2 ⟨hv, hc⟩)
    exact ⟨part_eq_zero h.indep hS rfl ht fun v hv => (atom_zero.1 hv).2, part_eq_zero h.indep hS rfl ht fun v hv => (atom_two.1 hv).2⟩

end PowersFive.Dual
