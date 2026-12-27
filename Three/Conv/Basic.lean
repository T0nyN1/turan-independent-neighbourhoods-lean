import Three.Exact.Basic

/-! # Convex functions: linearity and monotonicity of `S`, codegree weights -/

set_option linter.unusedSectionVars false

namespace Three.Conv

open Finset Three.Exact

variable {V : Type*} [Fintype V] [DecidableEq V] {G : ThreeGraph V} {x : V → ℝ} {φ ψ : ℝ → ℝ}

/-! ## The sum `S` -/

theorem S_le (hx : ∀ i, 0 ≤ x i) (h : ∀ i j, i ≠ j → φ (G.w x i j) ≤ ψ (G.w x i j)) : G.S x φ ≤ G.S x ψ := by
  unfold ThreeGraph.S
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split_ifs with hij
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left (h i j hij) (mul_nonneg (hx i) (hx j))

theorem S_congr (h : ∀ i j, i ≠ j → φ (G.w x i j) = ψ (G.w x i j)) : G.S x φ = G.S x ψ := by
  unfold ThreeGraph.S
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · rfl
  · rw [h i j hij]

theorem S_comb (p q : ℝ) (φ ψ : ℝ → ℝ) :
    G.S x (fun t => p * φ t + q * ψ t) = p * G.S x φ + q * G.S x ψ := by
  unfold ThreeGraph.S
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem S_zero : G.S x (fun _ => 0) = 0 := by simp [ThreeGraph.S]

/-! ## Codegree weights -/

theorem w_nonneg (hx : ∀ i, 0 ≤ x i) (i j : V) : 0 ≤ G.w x i j := sum_nonneg fun v _ => hx v

theorem sum_le_one (hx : IsWeight x) (A : Finset V) : ∑ i ∈ A, x i ≤ 1 := by
  rw [← hx.sum_one]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ A) fun i _ _ => hx.nonneg i

theorem w_le_one (hx : IsWeight x) (i j : V) : G.w x i j ≤ 1 := sum_le_one hx _

theorem w_comm (i j : V) : G.w x i j = G.w x j i := by unfold ThreeGraph.w; rw [nbhd_comm]

theorem w_self (i : V) : G.w x i i = 0 := by unfold ThreeGraph.w; rw [nbhd_self, sum_empty]

theorem S_eq (h0 : φ 0 = 0) : G.S x φ = ∑ i, ∑ j, x i * x j * φ (G.w x i j) := by
  unfold ThreeGraph.S
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs with h
  · subst h; rw [w_self, h0, mul_zero]
  · rfl

theorem S_nonneg (hx : ∀ i, 0 ≤ x i) (h : ∀ i j, i ≠ j → 0 ≤ φ (G.w x i j)) : 0 ≤ G.S x φ := by
  rw [← S_zero (G := G) (x := x)]; exact S_le hx h

/-- Lemma 2.2: disjoint neighbourhoods. -/
theorem disjoint (hG : G.Free) (hx : IsWeight x) {i j k t : V} (hk : k ∈ G.nbhd i j) (ht : t ∈ G.nbhd i j) :
    G.w x k t ≤ 1 - G.w x i j := by
  rw [mem_nbhd] at hk ht
  have hd : Disjoint (G.nbhd k t) (G.nbhd i j) := by
    rw [disjoint_left]
    intro m h1 h2
    rw [mem_nbhd] at h1 h2
    exact indep hG hk ht h2 h1
  have := sum_le_one hx (G.nbhd k t ∪ G.nbhd i j)
  rw [sum_union hd] at this
  unfold ThreeGraph.w
  linarith

/-- `S_(0)` is the sum over the ordered edges. -/
theorem hinge_zero (hx : ∀ i, 0 ≤ x i) : (G.S x fun t => max (t - 0) 0) = 6 * ∑ e ∈ G.edges, ∏ i ∈ e, x i := by
  rw [← sum_triples, S_eq (by simp)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sub_zero, max_eq_left (w_nonneg hx i j), ThreeGraph.w, ThreeGraph.nbhd, sum_filter, mul_sum]
  exact sum_congr rfl fun k _ => by split_ifs <;> simp

/-! ## Admissible functions -/

theorem adm_mono (h : Admissible φ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) : φ s ≤ φ t :=
  h.mono ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst

theorem adm_nonneg (h : Admissible φ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ φ t := by
  rw [← h.zero]; exact adm_mono h le_rfl h0 h1

theorem F_le (h : Admissible φ) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : F φ a ≤ 3 * φ 1 := by
  unfold F
  have e1 : φ (1 - a) ≤ φ 1 := adm_mono h (by linarith) (by linarith) le_rfl
  have e2 : φ a ≤ φ 1 := adm_mono h h0 h1 le_rfl
  have e3 : 0 ≤ φ 1 := adm_nonneg h zero_le_one le_rfl
  have e4 : a ^ 2 * φ (1 - a) ≤ 1 * φ 1 := by
    refine mul_le_mul (by nlinarith) e1 (adm_nonneg h (by linarith) (by linarith)) zero_le_one
  have e5 : 2 * a * (1 - a) * φ a ≤ 2 * φ 1 := by
    refine mul_le_mul (by nlinarith) e2 (adm_nonneg h h0 h1) (by norm_num)
  linarith

theorem F_le_M (h : Admissible φ) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : F φ a ≤ M φ := by
  refine le_csSup ⟨3 * φ 1, ?_⟩ ⟨a, ⟨h0, h1⟩, rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  exact F_le h ht.1 ht.2

end Three.Conv
