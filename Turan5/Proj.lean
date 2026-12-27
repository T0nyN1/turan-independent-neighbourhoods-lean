import Turan5.Proj.Cells
import Turan5.Proj.Convex

/-!
# The projection bound, two projections with shared prices, and the convex hull lemma

(Sections 3.4 and 3.6 of the paper.)
-/

namespace Turan5

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A quadruple with a repeated entry has an empty neighbourhood. -/
theorem nbhd_image_eq_empty (G : FiveGraph V) (t : Fin 4 → V) (h : (univ.image t).card ≠ 4) :
    G.nbhd (univ.image t) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun v hv => h ?_
  have h5 := G.card_eq_five _ (mem_filter.1 hv).2
  have h1 := Finset.card_insert_le v (univ.image t)
  have h2 : (univ.image t).card ≤ 4 := by simpa using Finset.card_image_le (s := univ) (f := t)
  omega

/-- A row for all `4`-sets holds for all quadruples, because its right side is nonnegative. -/
theorem row_of_card (G : FiveGraph V) (μ : V → ℝ) (A I : Finset V) (α : Fin 4 → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ T, T.card = 4 → ∑ i, α i * atomWt μ A I (G.nbhd T) i ≤ R) (t : Fin 4 → V) :
    ∑ i, α i * atomWt μ A I (G.nbhd (univ.image t)) i ≤ R := by
  by_cases hc : (univ.image t).card = 4
  · exact h _ hc
  · rw [nbhd_image_eq_empty G t hc]
    simpa [atomWt, wt] using hR

omit [Fintype V] in
/-- The number of entries of the pattern in `B` is the number of entries outside of `A`. -/
theorem numB_atom (A I : Finset V) (y : Fin 5 → V) :
    numB (fun i => atom A I (y i)) = (univ.filter fun i => y i ∉ A).card := by
  unfold numB
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  unfold atom
  by_cases h : y i ∈ A <;> by_cases h' : y i ∈ I <;> simp [h, h']

/-- The sum over the numbers of entries outside of `A`; property (E3) of the paper. -/
theorem sum_edgeShare (G : FiveGraph V) (μ : V → ℝ) (A : Finset V) (g : ℕ → ℝ) :
    ∑ j ∈ range 6, g j * edgeShare G μ A j =
      (∑ y : Fin 5 → V, (∏ i, μ (y i)) * G.ind y * g (univ.filter fun i => y i ∉ A).card) / G.J μ := by
  unfold edgeShare
  simp only [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  have hc : (univ.filter fun i => y i ∉ A).card ∈ range 6 := by
    have := Finset.card_le_univ (univ.filter fun i => y i ∉ A)
    rw [Fintype.card_fin] at this
    exact mem_range.2 (by omega)
  rw [Finset.sum_eq_single _ (fun j _ hj => by rw [ite_eq_right hj.symm, mul_zero])
    (fun h => absurd hc h), ite_eq_left rfl, mul_comm]

/-- The shares have sum `1`. -/
theorem sum_edgeShare_eq_one (G : FiveGraph V) (μ : V → ℝ) (A : Finset V) (hJ : G.J μ ≠ 0) :
    ∑ j ∈ range 6, edgeShare G μ A j = 1 := by
  have h := sum_edgeShare G μ A fun _ => 1
  simp only [one_mul, mul_one] at h
  rw [h]
  exact div_self hJ

omit [DecidableEq V] in
/-- Weights with sum `1` live on a nonempty set. -/
theorem IsWeight.nonempty {μ : V → ℝ} (h : IsWeight μ) : Nonempty V := by
  by_contra hV
  rw [not_nonempty_iff] at hV
  have := h.sum_one
  simp at this

/-- The error is nonnegative. -/
theorem Near.nonneg {G : FiveGraph V} {μ : V → ℝ} {η : ℝ} (h : Near G μ η) : 0 ≤ η :=
  (abs_nonneg _).trans (h.link h.weight.nonempty.some)

/-- The factor for the cells: `c J = min (40 / 81) J`, also for `J = 0`. -/
theorem scale_mul {J : ℝ} (hJ : 0 ≤ J) : min 1 (40 / 81 / J) * J = min (40 / 81) J := by
  rcases hJ.eq_or_lt with rfl | h
  · norm_num
  · rw [min_mul_of_nonneg _ _ hJ, one_mul, div_mul_cancel₀ _ h.ne', min_comm]

/-- One projection with an error (Proposition 3.11 without the convex hulls). -/
theorem projectionBound : ProjectionBound := by
  intro V _ _ G μ A I ι _ α β ω ξ π ε Ω η hG hA hI hω hξ _ hrow hR
  have hμ : ∀ v, 0 ≤ μ v := fun v => (hG.weight.pos v).le
  have hJ : 0 ≤ G.J μ := G.J_nonneg hμ
  have hη := hG.nonneg
  have hcJ := scale_mul hJ
  have hc0 : 0 ≤ min 1 (40 / 81 / G.J μ) := le_min zero_le_one (by positivity)
  have hc1 : min 1 (40 / 81 / G.J μ) ≤ 1 := min_le_left _ _
  have hcη : |min 1 (40 / 81 / G.J μ) * G.J μ - 40 / 81| ≤ η := by
    rw [hcJ, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (min_le_left _ _))]
    have : 40 / 81 - η ≤ min (40 / 81) (G.J μ) := le_min (by linarith) hG.large
    linarith
  have hcell : CellData α β (atomVec μ A I) ω (2 * Ω * η) (cell (min 1 (40 / 81 / G.J μ)) G μ A I) :=
    { sum_one := by rw [sum_atomVec, hG.weight.sum_one]
      nonneg := cell_nonneg hc0 G hμ A I
      le_prod := cell_le hc0 hc1 G hμ A I
      eq_zero := fun x hx => cell_eq_zero _ G μ hA hI hx
      reg := cell_reg hc0 hc1 G hμ hG.weight.sum_one hG.link hcη A I hω
      row := fun k ρ γ => cell_row hc0 hc1 G hμ A I (α ρ) (hR ρ)
        (row_of_card G μ A I (α ρ) (hR ρ) (hrow ρ)) k γ }
  refine le_trans (le_of_eq ?_) (hcell.weak_duality hξ π ε)
  rw [sum_cell_mul _ G μ A I fun x => 1 + ε * π (numB x), sum_edgeShare G μ A fun j => 1 + ε * π j, ← hcJ]
  simp only [numB_atom]
  rcases hJ.eq_or_lt with h | h
  · rw [← h]; simp
  · field_simp

/-- The factor of the objective is at least `40 / 81 - η`. -/
theorem Near.le_min_mul {G : FiveGraph V} {μ : V → ℝ} {η : ℝ} (h : Near G μ η) (A : Finset V) :
    40 / 81 - η ≤ min (40 / 81) (G.J μ) * ∑ j ∈ range 6, edgeShare G μ A j := by
  rcases (G.J_nonneg fun v => (h.weight.pos v).le).eq_or_lt with hJ | hJ
  · have := h.large
    rw [← hJ] at this ⊢
    rw [min_eq_right (by norm_num), zero_mul]
    exact this
  · rw [sum_edgeShare_eq_one G μ A hJ.ne', mul_one]
    exact le_min (by linarith [h.nonneg]) h.large

/-- Two projections with shared prices and an error (Proposition 3.11 without the convex hulls). -/
theorem twoProjections : TwoProjections := by
  intro V _ _ G μ A I ι _ α β ω ξ π η hG hA hI hω hξ hsymm hrow hR
  have h0 := projectionBound V G μ A (I 0) ι α β (ω 0) (ξ 0) π 1 100 η hG hA (hI 0) (hω 0) (hξ 0) (hsymm 0)
    (hrow 0) (hR 0)
  have h1 := projectionBound V G μ A (I 1) ι α β (ω 1) (ξ 1) π (-1) 100 η hG hA (hI 1) (hω 1) (hξ 1) (hsymm 1)
    (hrow 1) (hR 1)
  have h2 := hG.le_min_mul A
  have h3 : min (40 / 81) (G.J μ) * ∑ j ∈ range 6, (1 + 1 * π j) * edgeShare G μ A j +
      min (40 / 81) (G.J μ) * ∑ j ∈ range 6, (1 + -1 * π j) * edgeShare G μ A j =
      2 * (min (40 / 81) (G.J μ) * ∑ j ∈ range 6, edgeShare G μ A j) := by
    rw [← mul_add, ← Finset.sum_add_distrib, mul_left_comm 2, Finset.mul_sum (a := (2 : ℝ))]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hη := hG.nonneg
  linarith

/-- Lemma 3.10: a form that is at most `B` at all quintuples of vectors of `𝒱` is at most `B` on the convex hull. -/
theorem convexBound : ConvexBound := convexBound'

end Turan5
