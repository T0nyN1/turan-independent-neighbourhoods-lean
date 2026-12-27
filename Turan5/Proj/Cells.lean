import Turan5.Proj.Dual

/-!
# The numbers `e x` of a weighted graph and an independent set (Section 3.4 of the paper)

`cell c G μ A I x` is `c` times the probability that five random vertices form an edge and have the ordered pattern
`x`. The lemmas are (E1), (3.20) and (E2) for ordered patterns. The rows are used only for the neighbourhoods of
quadruples `t : Fin 4 → V`.
-/

namespace Turan5

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `c` times the probability of an edge with the ordered pattern `x`. -/
noncomputable def cell (c : ℝ) (G : FiveGraph V) (μ : V → ℝ) (A I : Finset V) (x : Fin 5 → Fin 4) : ℝ :=
  c * ∑ y : Fin 5 → V, if (fun i => atom A I (y i)) = x then (∏ i, μ (y i)) * G.ind y else 0

omit [Fintype V] in
/-- A sum over the atoms. -/
theorem sum_atomWt (μ : V → ℝ) (A I N : Finset V) (f : Fin 4 → ℝ) :
    ∑ i, f i * atomWt μ A I N i = ∑ v ∈ N, μ v * f (atom A I v) := by
  unfold atomWt wt
  rw [← Finset.sum_fiberwise N (atom A I)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [(mem_filter.1 hv).2, mul_comm]

theorem atomVec_nonneg {μ : V → ℝ} (h : ∀ v, 0 ≤ μ v) (A I : Finset V) (i : Fin 4) :
    0 ≤ atomVec μ A I i := Finset.sum_nonneg fun v _ => h v

theorem sum_atomVec (μ : V → ℝ) (A I : Finset V) : ∑ i, atomVec μ A I i = ∑ v, μ v := by
  have := sum_atomWt μ A I univ fun _ => 1
  simpa [atomVec] using this

/-- The probability of an ordered pattern. -/
theorem sum_pattern (μ : V → ℝ) (A I : Finset V) {k : ℕ} (x : Fin k → Fin 4) :
    ∑ y : Fin k → V, (if (fun i => atom A I (y i)) = x then ∏ i, μ (y i) else 0) =
      ∏ i, atomVec μ A I (x i) := by
  have h := Finset.prod_univ_sum (fun _ : Fin k => (univ : Finset V))
    (fun i v => if atom A I v = x i then μ v else 0)
  rw [Fintype.piFinset_univ] at h
  have h' : ∀ i, atomVec μ A I (x i) = ∑ v, if atom A I v = x i then μ v else 0 := by
    intro i; unfold atomVec atomWt wt; rw [Finset.sum_filter]
  rw [Finset.prod_congr rfl fun i _ => h' i, h]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hy
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [congrFun hy i, ite_true]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    exact (Finset.prod_eq_zero (mem_univ i) (by simp only [hi, ite_false])).symm

/-- A sum over all patterns is a sum over all tuples of vertices. -/
theorem sum_cell_mul (c : ℝ) (G : FiveGraph V) (μ : V → ℝ) (A I : Finset V) (g : (Fin 5 → Fin 4) → ℝ) :
    ∑ x, cell c G μ A I x * g x =
      c * ∑ y : Fin 5 → V, (∏ i, μ (y i)) * G.ind y * g fun i => atom A I (y i) := by
  have h0 : ∀ x, cell c G μ A I x * g x = c * ∑ y : Fin 5 → V,
      (if (fun i => atom A I (y i)) = x then (∏ i, μ (y i)) * G.ind y else 0) * g x := by
    intro x
    unfold cell
    rw [mul_assoc, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun x _ => h0 x, ← Finset.mul_sum, Finset.sum_comm]
  refine congrArg (c * ·) (Finset.sum_congr rfl fun y _ => ?_)
  rw [Finset.sum_eq_single (fun i => atom A I (y i))]
  · rw [ite_eq_left rfl]
  · intro x _ hx
    rw [ite_eq_right hx.symm, zero_mul]
  · exact fun h => absurd (mem_univ _) h

theorem cell_nonneg {c : ℝ} (hc : 0 ≤ c) (G : FiveGraph V) {μ : V → ℝ} (h : ∀ v, 0 ≤ μ v)
    (A I : Finset V) (x : Fin 5 → Fin 4) : 0 ≤ cell c G μ A I x := by
  refine mul_nonneg hc (Finset.sum_nonneg fun y _ => ?_)
  split_ifs
  · exact mul_nonneg (Finset.prod_nonneg fun _ _ => h _) (G.ind_nonneg y)
  · exact le_rfl

/-- (E1), upper bound. -/
theorem cell_le {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1) (G : FiveGraph V) {μ : V → ℝ} (h : ∀ v, 0 ≤ μ v)
    (A I : Finset V) (x : Fin 5 → Fin 4) : cell c G μ A I x ≤ ∏ i, atomVec μ A I (x i) := by
  rw [← sum_pattern μ A I x]
  have hp : ∀ y : Fin 5 → V, 0 ≤ ∏ i, μ (y i) := fun y => Finset.prod_nonneg fun _ _ => h _
  have h0 : 0 ≤ ∑ y : Fin 5 → V, if (fun i => atom A I (y i)) = x then (∏ i, μ (y i)) else 0 :=
    Finset.sum_nonneg fun y _ => by split_ifs; exacts [hp y, le_rfl]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) hc0).trans
    (mul_le_of_le_one_left h0 hc)
  split_ifs
  · exact mul_le_of_le_one_right (hp y) (G.ind_le_one y)
  · exact le_rfl

/-- (E1): the patterns that are not allowed. -/
theorem cell_eq_zero (c : ℝ) (G : FiveGraph V) (μ : V → ℝ) {A I : Finset V} (hA : G.Indep A)
    (hI : G.Indep I) {x : Fin 5 → Fin 4} (hx : ¬ Allowed x) : cell c G μ A I x = 0 := by
  unfold cell
  rw [Finset.sum_eq_zero, mul_zero]
  intro y _
  split_ifs with hy
  · rw [FiveGraph.ind_of_notMem, mul_zero]
    intro he
    refine hx ⟨?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      refine hA _ he fun v hv => ?_
      obtain ⟨i, _, rfl⟩ := mem_image.1 hv
      have := hcon i
      rw [← congrFun hy i] at this
      by_contra hvA
      revert this
      simp only [atom, hvA, ite_false]
      split_ifs <;> decide
    · by_contra hcon
      push Not at hcon
      refine hI _ he fun v hv => ?_
      obtain ⟨i, _, rfl⟩ := mem_image.1 hv
      have := hcon i
      rw [← congrFun hy i] at this
      by_contra hvI
      revert this
      simp only [atom, hvI, ite_false]
      split_ifs <;> decide
  · rfl

/-- The marginals of the cells, for arbitrary weights. -/
theorem sum_cell_marginal (c : ℝ) (G : FiveGraph V) (μ : V → ℝ) (A I : Finset V) (k : Fin 5) (f : Fin 4 → ℝ) :
    ∑ x, cell c G μ A I x * f (x k) = c * ∑ v, μ v * f (atom A I v) * G.link μ v := by
  rw [sum_cell_mul c G μ A I fun x => f (x k)]
  have h1 : ∑ y : Fin 5 → V, (∏ i, μ (y i)) * G.ind y * f (atom A I (y k)) =
      ∑ y : Fin 5 → V, ((∏ j ∈ univ.erase k, μ (y j)) * (μ (y k) * f (atom A I (y k)))) * G.ind y := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_prod_erase univ (fun i => μ (y i)) (mem_univ k)]
    ring
  rw [h1, G.sum_erase_mul μ (fun v => μ v * f (atom A I v)) k]

/-- (3.20) with an error: almost stationary weights almost fix the marginals. -/
theorem cell_reg {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1) (G : FiveGraph V) {μ : V → ℝ} (h : ∀ v, 0 ≤ μ v)
    (h1 : ∑ v, μ v = 1) {η Ω : ℝ} (hs : ∀ v, |G.link μ v - G.J μ| ≤ η) (hJ : |c * G.J μ - 40 / 81| ≤ η)
    (A I : Finset V) {f : Fin 4 → ℝ} (hf : ∀ i, |f i| ≤ Ω) (k : Fin 5) :
    ∑ x, cell c G μ A I x * f (x k) ≤ 40 / 81 * ∑ i, atomVec μ A I i * f i + 2 * Ω * η := by
  have h2 : ∑ i, atomVec μ A I i * f i = ∑ v, μ v * f (atom A I v) := by
    rw [← sum_atomWt μ A I univ f]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h3 : ∀ v, c * (μ v * f (atom A I v) * G.link μ v) ≤
      40 / 81 * (μ v * f (atom A I v)) + μ v * (2 * Ω * η) := by
    intro v
    have e : c * (μ v * f (atom A I v) * G.link μ v) - 40 / 81 * (μ v * f (atom A I v)) =
        μ v * (f (atom A I v) * (c * (G.link μ v - G.J μ) + (c * G.J μ - 40 / 81))) := by ring
    have h4 : |c * (G.link μ v - G.J μ) + (c * G.J μ - 40 / 81)| ≤ 2 * η := by
      refine (abs_add_le _ _).trans ?_
      have : |c * (G.link μ v - G.J μ)| ≤ η := by
        rw [abs_mul, abs_of_nonneg hc0]
        exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (hs v)
      linarith
    have h5 : f (atom A I v) * (c * (G.link μ v - G.J μ) + (c * G.J μ - 40 / 81)) ≤ Ω * (2 * η) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (hf _) h4 (abs_nonneg _) ((abs_nonneg _).trans (hf 0))
    have h6 := mul_le_mul_of_nonneg_left h5 (h v)
    linarith
  rw [sum_cell_marginal, h2, Finset.mul_sum, Finset.mul_sum]
  calc _ ≤ ∑ v, (40 / 81 * (μ v * f (atom A I v)) + μ v * (2 * Ω * η)) := Finset.sum_le_sum fun v _ => h3 v
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul]

/-- `ind` with the entry `v` at the position `k`. -/
theorem ind_insertNth (G : FiveGraph V) (k : Fin 5) (v : V) (t : Fin 4 → V) :
    G.ind (k.insertNth v t) = if v ∈ G.nbhd (univ.image t) then 1 else 0 := by
  rw [← G.ind_cons]
  apply G.ind_congr
  rw [image_cons]
  ext w
  simp only [mem_image, mem_univ, true_and, mem_insert]
  rw [Fin.exists_iff_succAbove k]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, eq_comm]

/-- (E2) for ordered patterns; the row is used only for the neighbourhoods of quadruples. -/
theorem cell_row {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1) (G : FiveGraph V) {μ : V → ℝ} (h : ∀ v, 0 ≤ μ v)
    (A I : Finset V) (α : Fin 4 → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hrow : ∀ t : Fin 4 → V, ∑ i, α i * atomWt μ A I (G.nbhd (univ.image t)) i ≤ R)
    (k : Fin 5) (γ : Fin 4 → Fin 4) :
    ∑ i, α i * cell c G μ A I (k.insertNth i γ) ≤ (∏ j, atomVec μ A I (γ j)) * R := by
  have h1 : ∑ i, α i * cell c G μ A I (k.insertNth i γ) =
      c * ∑ t : Fin 4 → V, if (fun j => atom A I (t j)) = γ then
        (∏ j, μ (t j)) * ∑ i, α i * atomWt μ A I (G.nbhd (univ.image t)) i else 0 := by
    unfold cell
    have : ∀ i, α i * (c * ∑ y : Fin 5 → V, if (fun j => atom A I (y j)) = k.insertNth i γ then
        (∏ j, μ (y j)) * G.ind y else 0) = c * ∑ t : Fin 4 → V, ∑ v,
        if atom A I v = i ∧ (fun j => atom A I (t j)) = γ then
          α i * ((μ v * ∏ j, μ (t j)) * if v ∈ G.nbhd (univ.image t) then 1 else 0) else 0 := by
      intro i
      rw [mul_left_comm, sum_insertNth k, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hiff : ((fun j => atom A I ((k.insertNth v t : Fin 5 → V) j)) = k.insertNth i γ) ↔
          (atom A I v = i ∧ (fun j => atom A I (t j)) = γ) := by
        rw [Fin.eq_insertNth_iff]
        simp [Fin.removeNth, funext_iff]
      simp only [hiff, prod_insertNth, ind_insertNth, mul_ite, mul_zero]
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    split_ifs with ht
    · rw [sum_atomWt, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not univ
        (fun v => v ∈ G.nbhd (univ.image t)), Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_eq_zero (s := univ.filter fun v => ¬ v ∈ G.nbhd (univ.image t)), add_zero]
      · refine Finset.sum_congr rfl fun v hv => ?_
        simp only [ht, and_true, hv, ite_true, mul_one, Finset.sum_ite_eq, mem_univ]
        ring
      · intro v hv
        simp [(mem_filter.1 hv).2]
    · simp [ht]
  rw [h1, ← sum_pattern μ A I γ, Finset.sum_mul]
  have hp : ∀ t : Fin 4 → V, 0 ≤ ∏ i, μ (t i) := fun t => Finset.prod_nonneg fun _ _ => h _
  have h2 : ∑ t : Fin 4 → V, (if (fun j => atom A I (t j)) = γ then
        (∏ j, μ (t j)) * ∑ i, α i * atomWt μ A I (G.nbhd (univ.image t)) i else 0) ≤
      ∑ t : Fin 4 → V, (if (fun j => atom A I (t j)) = γ then ∏ j, μ (t j) else 0) * R := by
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hrow t) (hp t)
    · simp
  have h3 : 0 ≤ ∑ t : Fin 4 → V, (if (fun j => atom A I (t j)) = γ then ∏ j, μ (t j) else 0) * R :=
    Finset.sum_nonneg fun t _ => mul_nonneg (by split_ifs; exacts [hp t, le_rfl]) hR
  exact (mul_le_mul_of_nonneg_left h2 hc0).trans (mul_le_of_le_one_left h3 hc)

end Turan5
