import Turan5.Projection

/-!
# Weak duality for one projection (Lemma 3.9 of the paper, with ordered patterns)

`e x` is the scaled probability of an edge with the ordered pattern `x`. The theorem `weak_duality` uses only
(E1), the regularity (3.20) with an error `δ` and the rows (E2) for `e`; no graph occurs.
-/

namespace Turan5

open Finset

/-- Split off the entry `k` of a tuple. -/
theorem sum_insertNth {α : Type*} [Fintype α] {n : ℕ} (k : Fin (n + 1)) (F : (Fin (n + 1) → α) → ℝ) :
    ∑ x : Fin (n + 1) → α, F x = ∑ γ : Fin n → α, ∑ i, F (k.insertNth i γ) := by
  classical
  rw [Finset.sum_comm, ← Fintype.sum_prod_type' fun i γ => F (k.insertNth i γ)]
  exact (Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => α) k) _ _ fun p => rfl).symm

/-- The product over a tuple with the entry `k` split off. -/
theorem prod_insertNth {α : Type*} {n : ℕ} (k : Fin (n + 1)) (i : α) (γ : Fin n → α) (u : α → ℝ) :
    ∏ j, u ((k.insertNth i γ : Fin (n + 1) → α) j) = u i * ∏ j, u (γ j) := by
  rw [Fin.prod_univ_succAbove _ k]
  simp

/-- The assumptions on the numbers `e x`: (E1), (3.20) for the vector `ω` with the error `δ`, and (E2), for ordered
patterns. -/
structure CellData {ι : Type} (α β : ι → Fin 4 → ℝ) (u ω : Fin 4 → ℝ) (δ : ℝ) (e : (Fin 5 → Fin 4) → ℝ) : Prop where
  sum_one : ∑ i, u i = 1
  nonneg : ∀ x, 0 ≤ e x
  le_prod : ∀ x, e x ≤ ∏ i, u (x i)
  eq_zero : ∀ x, ¬ Allowed x → e x = 0
  reg : ∀ k : Fin 5, ∑ x, e x * ω (x k) ≤ 40 / 81 * ∑ i, u i * ω i + δ
  row : ∀ (k : Fin 5) (ρ : ι) (γ : Fin 4 → Fin 4),
    ∑ i, α ρ i * e (k.insertNth i γ) ≤ (∏ j, u (γ j)) * ∑ i, β ρ i * u i

variable {ι : Type} [Fintype ι] {α β : ι → Fin 4 → ℝ} {u ω : Fin 4 → ℝ} {δ : ℝ} {e : (Fin 5 → Fin 4) → ℝ}

/-- The part of the multipliers that belongs to the entry `k`. -/
theorem CellData.position_le (h : CellData α β u ω δ e) {ξ : ι → (Fin 4 → Fin 4) → ℝ}
    (hξ : ∀ ρ γ, 0 ≤ ξ ρ γ) (k : Fin 5) :
    ∑ x : Fin 5 → Fin 4, e x * (ω (x k) + ∑ ρ, α ρ (x k) * ξ ρ (k.removeNth x)) ≤
      ∑ x : Fin 5 → Fin 4, (∏ i, u (x i)) * (40 / 81 * ω (x k) + ∑ ρ, β ρ (x k) * ξ ρ (k.removeNth x)) + δ := by
  have hω : ∑ x : Fin 5 → Fin 4, (∏ i, u (x i)) * (40 / 81 * ω (x k)) = 40 / 81 * ∑ i, u i * ω i := by
    rw [sum_insertNth k]
    simp only [prod_insertNth, Fin.insertNth_apply_same]
    have : ∀ γ : Fin 4 → Fin 4, ∑ i, u i * (∏ j, u (γ j)) * (40 / 81 * ω i) =
        (∏ j, u (γ j)) * (40 / 81 * ∑ i, u i * ω i) := by
      intro γ
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_congr rfl fun γ _ => this γ, ← Finset.sum_mul, sum_prod_weights h.sum_one, one_mul]
  have hρ : ∀ ρ, ∑ x : Fin 5 → Fin 4, e x * (α ρ (x k) * ξ ρ (k.removeNth x)) ≤
      ∑ x : Fin 5 → Fin 4, (∏ i, u (x i)) * (β ρ (x k) * ξ ρ (k.removeNth x)) := by
    intro ρ
    rw [sum_insertNth k, sum_insertNth k]
    refine Finset.sum_le_sum fun γ _ => ?_
    simp only [prod_insertNth, Fin.insertNth_apply_same, Fin.removeNth_insertNth]
    calc ∑ i, e (k.insertNth i γ) * (α ρ i * ξ ρ γ)
        = ξ ρ γ * ∑ i, α ρ i * e (k.insertNth i γ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ξ ρ γ * ((∏ j, u (γ j)) * ∑ i, β ρ i * u i) :=
          mul_le_mul_of_nonneg_left (h.row k ρ γ) (hξ ρ γ)
      _ = ∑ i, u i * (∏ j, u (γ j)) * (β ρ i * ξ ρ γ) := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum (s := (univ : Finset ι))]
  rw [add_right_comm]
  refine add_le_add ?_ ?_
  · rw [hω]
    exact h.reg k
  · rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset (Fin 5 → Fin 4)))]
    exact Finset.sum_le_sum fun ρ _ => hρ ρ

/-- Weak duality (Lemma 3.9), with the regularity (3.20) and the prices included; the error `δ` of the
regularity is added to the bound. -/
theorem CellData.weak_duality (h : CellData α β u ω δ e) {ξ : ι → (Fin 4 → Fin 4) → ℝ}
    (hξ : ∀ ρ γ, 0 ≤ ξ ρ γ) (π : ℕ → ℝ) (ε : ℝ) :
    ∑ x, e x * (1 + ε * π (numB x)) ≤ formVal (dualCoef α β ω ξ π ε) u + δ := by
  set a : Fin 5 → (Fin 5 → Fin 4) → ℝ := fun k x => ω (x k) + ∑ ρ, α ρ (x k) * ξ ρ (k.removeNth x)
    with ha
  set b : Fin 5 → (Fin 5 → Fin 4) → ℝ :=
    fun k x => 40 / 81 * ω (x k) + ∑ ρ, β ρ (x k) * ξ ρ (k.removeNth x) with hb
  have h1 : ∑ x, e x * (1 / 5 * ∑ k, a k x) ≤ ∑ x, (∏ i, u (x i)) * (1 / 5 * ∑ k, b k x) + δ := by
    have e1 : ∀ (g : (Fin 5 → Fin 4) → ℝ) (c : Fin 5 → (Fin 5 → Fin 4) → ℝ),
        ∑ x, g x * (1 / 5 * ∑ k, c k x) = 1 / 5 * ∑ k, ∑ x, g x * c k x := by
      intro g c
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum]; ring
    rw [e1, e1]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => h.position_le hξ k) (by norm_num)).trans
      (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
    push_cast
    ring
  have h2 : ∀ x, e x * (1 + ε * π (numB x) - 1 / 5 * ∑ k, a k x) ≤
      (∏ i, u (x i)) * if Allowed x then max 0 (1 + ε * π (numB x) - 1 / 5 * ∑ k, a k x) else 0 := by
    intro x
    split_ifs with hx
    · exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (h.nonneg x)).trans
        (mul_le_mul_of_nonneg_right (h.le_prod x) (le_max_left _ _))
    · rw [h.eq_zero x hx]; simp
  have h3 := Finset.sum_le_sum fun x (_ : x ∈ (univ : Finset (Fin 5 → Fin 4))) => h2 x
  have h4 : ∑ x, e x * (1 + ε * π (numB x)) = ∑ x, e x * (1 / 5 * ∑ k, a k x) +
      ∑ x, e x * (1 + ε * π (numB x) - 1 / 5 * ∑ k, a k x) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
  have h5 : formVal (dualCoef α β ω ξ π ε) u = ∑ x, (∏ i, u (x i)) * (1 / 5 * ∑ k, b k x) +
      ∑ x, (∏ i, u (x i)) * if Allowed x then max 0 (1 + ε * π (numB x) - 1 / 5 * ∑ k, a k x) else 0 := by
    unfold formVal dualCoef
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [← mul_add]
  rw [h4, h5, add_right_comm]
  exact add_le_add h1 h3

end Turan5
