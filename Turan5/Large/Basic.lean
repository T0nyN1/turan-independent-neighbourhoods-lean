import Turan5.Weighted
import Turan5.Large.Mean

/-!
# Section 3.12: the vocabulary

`α` and `β` are the conditional distributions of a random vertex given that it lies in `A` or in `B`.
`l i v` is `ℓ_i(v)`; `S α I`, `S β I` are the relative weights `X`, `Y` of a set `I`.
-/

set_option linter.unusedSectionVars false

namespace Turan5.Large

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `1` if the five vertices form an edge. -/
def e (G : FiveGraph V) (v w x y z : V) : ℝ := if ({v, w, x, y, z} : Finset V) ∈ G.edges then 1 else 0

variable (G : FiveGraph V)

theorem e_swap12 (v w x y z : V) : e G v w x y z = e G w v x y z := by
  unfold e; rw [Finset.insert_comm]
theorem e_swap23 (v w x y z : V) : e G v w x y z = e G v x w y z := by
  unfold e; rw [Finset.insert_comm w x]
theorem e_swap34 (v w x y z : V) : e G v w x y z = e G v w y x z := by
  unfold e; rw [Finset.insert_comm x y]
theorem e_swap45 (v w x y z : V) : e G v w x y z = e G v w x z y := by
  unfold e; rw [Finset.pair_comm y z]

theorem e_nonneg (v w x y z : V) : 0 ≤ e G v w x y z := by unfold e; split_ifs <;> norm_num
theorem e_le_one (v w x y z : V) : e G v w x y z ≤ 1 := by unfold e; split_ifs <;> norm_num
theorem e_bar_nonneg (v w x y z : V) : 0 ≤ 1 - e G v w x y z := by linarith [e_le_one G v w x y z]

/-- The neighbourhood of a quadruple; it is empty if two of the four vertices coincide. -/
def nb (v w x y : V) : Finset V := univ.filter fun z => ({v, w, x, y, z} : Finset V) ∈ G.edges

theorem S_nb (ρ : V → ℝ) (v w x y : V) : S ρ (nb G v w x y) = M ρ (e G v w x y) := by
  unfold S nb e; simp only [mem_filter, mem_univ, true_and]

variable {G}

theorem indep_empty : G.Indep ∅ := by
  intro f hf h
  have := G.card_eq_five f hf
  rw [Finset.subset_empty.1 h] at this
  simp at this

theorem nb_indep (h : G.IndepNbhds) (v w x y : V) : G.Indep (nb G v w x y) := by
  have hins : ∀ z, ({v, w, x, y, z} : Finset V) = insert z {v, w, x, y} := by
    intro z; ext u; simp only [mem_insert, mem_singleton]; tauto
  by_cases hc : ({v, w, x, y} : Finset V).card = 4
  · have : nb G v w x y = G.nbhd {v, w, x, y} := by
      ext z; simp only [nb, FiveGraph.nbhd, mem_filter, mem_univ, true_and, hins]
    rw [this]
    exact h _ hc
  · have hle : ({v, w, x, y} : Finset V).card ≤ 4 := Finset.card_le_four
    have : nb G v w x y = ∅ := by
      ext z
      simp only [nb, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro hz
      have h5 := G.card_eq_five _ hz
      rw [hins] at h5
      have := Finset.card_insert_le z ({v, w, x, y} : Finset V)
      omega
    rw [this]; exact indep_empty

/-- A set that contains all five vertices of an edge is not independent. -/
theorem e_eq_zero {I : Finset V} (hI : G.Indep I) {v w x y z : V} (hv : v ∈ I) (hw : w ∈ I) (hx : x ∈ I)
    (hy : y ∈ I) (hz : z ∈ I) : e G v w x y z = 0 := by
  unfold e
  rw [ite_eq_right]
  intro h
  refine hI _ h ?_
  intro u hu
  simp only [mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption

/-! ### Link probabilities of a given type -/

variable (G)

/-- `v` and four random vertices with the distributions `ρ₁, …, ρ₄` form an edge. -/
def L (ρ₁ ρ₂ ρ₃ ρ₄ : V → ℝ) (v : V) : ℝ :=
  M ρ₁ fun w => M ρ₂ fun x => M ρ₃ fun y => M ρ₄ fun z => e G v w x y z

theorem L_swap12 (ρ₁ ρ₂ ρ₃ ρ₄ : V → ℝ) (v : V) : L G ρ₁ ρ₂ ρ₃ ρ₄ v = L G ρ₂ ρ₁ ρ₃ ρ₄ v := by
  unfold L; rw [M_comm]; simp only [e_swap23 G v]
theorem L_swap23 (ρ₁ ρ₂ ρ₃ ρ₄ : V → ℝ) (v : V) : L G ρ₁ ρ₂ ρ₃ ρ₄ v = L G ρ₁ ρ₃ ρ₂ ρ₄ v := by
  unfold L; congr 1; funext w; rw [M_comm]; simp only [e_swap34 G v w]
theorem L_swap34 (ρ₁ ρ₂ ρ₃ ρ₄ : V → ℝ) (v : V) : L G ρ₁ ρ₂ ρ₃ ρ₄ v = L G ρ₁ ρ₂ ρ₄ ρ₃ v := by
  unfold L; congr 1; funext w; congr 1; funext x; rw [M_comm]; simp only [e_swap45 G v w x]

/-- The mean over `v` may be exchanged with the last mean. -/
theorem M_L (ρ ρ₁ ρ₂ ρ₃ ρ₄ : V → ℝ) : M ρ (L G ρ₁ ρ₂ ρ₃ ρ₄) = M ρ₁ (L G ρ ρ₂ ρ₃ ρ₄) := by
  unfold L; rw [M_comm]; simp only [e_swap12 G]

theorem L_eq_S (ρ₁ ρ₂ ρ₃ ρ₄ : V → ℝ) (v : V) :
    L G ρ₁ ρ₂ ρ₃ ρ₄ v = M ρ₁ fun w => M ρ₂ fun x => M ρ₃ fun y => S ρ₄ (nb G v w x y) := by
  simp only [L, S_nb]

variable {G}

theorem L_nonneg {ρ₁ ρ₂ ρ₃ ρ₄ : V → ℝ} (h₁ : Prob ρ₁) (h₂ : Prob ρ₂) (h₃ : Prob ρ₃) (h₄ : Prob ρ₄) (v : V) :
    0 ≤ L G ρ₁ ρ₂ ρ₃ ρ₄ v :=
  M_nonneg h₁ fun _ => M_nonneg h₂ fun _ => M_nonneg h₃ fun _ => M_nonneg h₄ fun _ => e_nonneg ..

theorem one_sub_L {ρ₁ ρ₂ ρ₃ ρ₄ : V → ℝ} (h₁ : Prob ρ₁) (h₂ : Prob ρ₂) (h₃ : Prob ρ₃) (h₄ : Prob ρ₄) (v : V) :
    1 - L G ρ₁ ρ₂ ρ₃ ρ₄ v =
      M ρ₁ fun w => M ρ₂ fun x => M ρ₃ fun y => M ρ₄ fun z => (1 - e G v w x y z) := by
  simp only [M_sub, M_const h₁, M_const h₂, M_const h₃, M_const h₄, L]

theorem L_le_one {ρ₁ ρ₂ ρ₃ ρ₄ : V → ℝ} (h₁ : Prob ρ₁) (h₂ : Prob ρ₂) (h₃ : Prob ρ₃) (h₄ : Prob ρ₄) (v : V) :
    L G ρ₁ ρ₂ ρ₃ ρ₄ v ≤ 1 := by
  have : 0 ≤ 1 - L G ρ₁ ρ₂ ρ₃ ρ₄ v := by
    rw [one_sub_L h₁ h₂ h₃ h₄]
    exact M_nonneg h₁ fun _ => M_nonneg h₂ fun _ => M_nonneg h₃ fun _ => M_nonneg h₄ fun _ => e_bar_nonneg ..
  linarith

/-- (3.38): a vertex of an independent set `I` and a quadruple in `I` do not form an edge. -/
theorem one_sub_L_ge {ρ₁ ρ₂ ρ₃ ρ₄ : V → ℝ} (h₁ : Prob ρ₁) (h₂ : Prob ρ₂) (h₃ : Prob ρ₃) (h₄ : Prob ρ₄)
    {I : Finset V} (hI : G.Indep I) {v : V} (hv : v ∈ I) :
    S ρ₁ I * S ρ₂ I * S ρ₃ I * S ρ₄ I ≤ 1 - L G ρ₁ ρ₂ ρ₃ ρ₄ v := by
  rw [one_sub_L h₁ h₂ h₃ h₄]
  have : S ρ₁ I * S ρ₂ I * S ρ₃ I * S ρ₄ I = M ρ₁ fun w => M ρ₂ fun x => M ρ₃ fun y => M ρ₄ fun z =>
      (if w ∈ I then 1 else 0) * ((if x ∈ I then 1 else 0) * ((if y ∈ I then 1 else 0) *
        (if z ∈ I then 1 else 0))) := by
    simp only [M_mul, M_mul_right, S]; ring
  rw [this]
  refine M_mono h₁ fun w => M_mono h₂ fun x => M_mono h₃ fun y => M_mono h₄ fun z => ?_
  have hb := e_bar_nonneg G v w x y z
  by_cases hw : w ∈ I <;> by_cases hx : x ∈ I <;> by_cases hy : y ∈ I <;> by_cases hz : z ∈ I <;>
    simp only [hw, hx, hy, hz, ite_true, ite_false, mul_zero, mul_one] <;> try exact hb
  rw [e_eq_zero hI hv hw hx hy hz, sub_zero]

/-- Lemma 3.4: a linear inequality for all independent sets gives one for the link probabilities. -/
theorem adj (hG : G.IndepNbhds) {ρ₁ ρ₂ ρ₃ : V → ℝ} (h₁ : Prob ρ₁) (h₂ : Prob ρ₂) (h₃ : Prob ρ₃)
    (α β : V → ℝ) {p q s : ℝ} (H : ∀ I, G.Indep I → p * S α I + q * S β I ≤ s) (v : V) :
    p * L G ρ₁ ρ₂ ρ₃ α v + q * L G ρ₁ ρ₂ ρ₃ β v ≤ s := by
  have : p * L G ρ₁ ρ₂ ρ₃ α v + q * L G ρ₁ ρ₂ ρ₃ β v =
      M ρ₁ fun w => M ρ₂ fun x => M ρ₃ fun y => (p * S α (nb G v w x y) + q * S β (nb G v w x y)) := by
    simp only [L_eq_S, M_add, M_mul]
  rw [this]
  exact M_le_const h₁ fun w _ => M_le_const h₂ fun x _ => M_le_const h₃ fun y _ => H _ (nb_indep hG _ _ _ _)

/-- No neighbourhood contains an edge: the union bound. -/
theorem union_bound (hG : G.IndepNbhds) {ρ₁ ρ₂ ρ₃ ρ₄ : V → ℝ} (h₁ : Prob ρ₁) (h₂ : Prob ρ₂) (h₃ : Prob ρ₃)
    (h₄ : Prob ρ₄) {z v₁ v₂ v₃ v₄ : V} (he : ({z, v₁, v₂, v₃, v₄} : Finset V) ∈ G.edges) :
    1 ≤ (1 - L G ρ₁ ρ₂ ρ₃ ρ₄ z) + (1 - L G ρ₁ ρ₂ ρ₃ ρ₄ v₁) + (1 - L G ρ₁ ρ₂ ρ₃ ρ₄ v₂)
      + (1 - L G ρ₁ ρ₂ ρ₃ ρ₄ v₃) + (1 - L G ρ₁ ρ₂ ρ₃ ρ₄ v₄) := by
  have hz : ∀ u w x y t : V, e G u w x y t = if u ∈ nb G w x y t then 1 else 0 := by
    intro u w x y t
    rw [e_swap12, e_swap23, e_swap34, e_swap45]
    simp only [nb, e, mem_filter, mem_univ, true_and]
  simp only [one_sub_L h₁ h₂ h₃ h₄, ← M_add]
  refine const_le_M h₁ fun w => const_le_M h₂ fun x => const_le_M h₃ fun y => const_le_M h₄ fun t => ?_
  have hn := nb_indep hG w x y t _ he
  have b1 := e_bar_nonneg G z w x y t
  have b2 := e_bar_nonneg G v₁ w x y t
  have b3 := e_bar_nonneg G v₂ w x y t
  have b4 := e_bar_nonneg G v₃ w x y t
  have b5 := e_bar_nonneg G v₄ w x y t
  by_contra hlt
  have key : ∀ u, 0 < e G u w x y t → u ∈ nb G w x y t := by
    intro u hu; by_contra h; rw [hz, ite_eq_right h] at hu; exact lt_irrefl _ hu
  apply hn
  intro u hu
  simp only [mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl <;> exact key _ (by linarith)

/-! ### Connection with the definitions of `Weighted.lean` -/

theorem sum_fin_succ {n : ℕ} (f : (Fin (n + 1) → V) → ℝ) :
    ∑ t, f t = ∑ v, ∑ t : Fin n → V, f (Fin.cons v t) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => V)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem ind_cons (v : V) (t : Fin 4 → V) : G.ind (Fin.cons v t) = e G v (t 0) (t 1) (t 2) (t 3) := by
  have : univ.image (Fin.cons v t : Fin 5 → V) = {v, t 0, t 1, t 2, t 3} := by
    ext u
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton, Fin.exists_fin_succ, Fin.cons_zero,
      Fin.cons_succ, IsEmpty.exists_iff, or_false]
    simp only [eq_comm (a := u)]
    rfl
  simp only [FiveGraph.ind, e, this]

theorem link_eq (μ : V → ℝ) (v : V) : G.link μ v = L G μ μ μ μ v := by
  unfold FiveGraph.link L M
  simp only [Fin.prod_univ_four, ind_cons]
  simp only [sum_fin_succ, mul_sum]
  refine sum_congr rfl fun w _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_unique]
  change μ w * μ x * μ y * μ z * e G v w x y z = _
  ring

end Turan5.Large
