import Turan5.Weighted

/-!
# General lemmas on weighted 5-graphs

* `ind`: symmetry (`ind_comp_perm`, `ind_comp_equiv`), `ind_eq_zero` for tuples with a repetition,
  bounds `ind_nonneg`, `ind_le_one`.
* sums over tuples: `sum_prod_weights` (total mass `1`), `sum_cons` (split off the first entry),
  `sum_restrict` (restriction to a subtype that carries all the weight).
* `J`, `link`: bounds, and `sum_mul_link`: `∑ v, μ v * link v = J`.
* `sum_erase_mul`: the five partial derivatives of `J` are equal.
-/

namespace Turan5

open Finset

variable {V : Type} [DecidableEq V]

namespace FiveGraph

/-! ### The indicator of an edge -/

theorem ind_nonneg (G : FiveGraph V) (x : Fin 5 → V) : 0 ≤ G.ind x := by
  unfold ind; split_ifs <;> norm_num

theorem ind_le_one (G : FiveGraph V) (x : Fin 5 → V) : G.ind x ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

/-- `ind x = 1` if the entries form an edge. -/
theorem ind_of_mem {G : FiveGraph V} {x : Fin 5 → V} (h : univ.image x ∈ G.edges) :
    G.ind x = 1 := ite_eq_left h

/-- `ind x = 0` if the entries do not form an edge. -/
theorem ind_of_notMem {G : FiveGraph V} {x : Fin 5 → V} (h : univ.image x ∉ G.edges) :
    G.ind x = 0 := ite_eq_right h

/-- The entries of a tuple that forms an edge are distinct. -/
theorem injective_of_mem {G : FiveGraph V} {x : Fin 5 → V} (h : univ.image x ∈ G.edges) :
    Function.Injective x := by
  have h5 : (univ.image x).card = (univ : Finset (Fin 5)).card := by
    rw [G.card_eq_five _ h]; simp
  have := Finset.card_image_iff.1 h5
  rwa [Finset.coe_univ, Set.injOn_univ] at this

/-- `ind x = 0` if two entries are equal. -/
theorem ind_eq_zero (G : FiveGraph V) {x : Fin 5 → V} {i j : Fin 5} (hij : i ≠ j)
    (h : x i = x j) : G.ind x = 0 :=
  ind_of_notMem fun hm => hij (injective_of_mem hm h)

/-- `ind x` depends only on the set of the entries. -/
theorem ind_congr (G : FiveGraph V) {x y : Fin 5 → V} (h : univ.image x = univ.image y) :
    G.ind x = G.ind y := by unfold ind; rw [h]

/-- `ind` is symmetric: a permutation of the five entries does not change it. -/
theorem ind_comp_perm (G : FiveGraph V) (x : Fin 5 → V) (σ : Equiv.Perm (Fin 5)) :
    G.ind (x ∘ σ) = G.ind x := by
  apply ind_congr
  ext v
  simp only [mem_image, mem_univ, true_and, Function.comp]
  exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩⟩

/-- The set of the entries of `(v, t)`. -/
theorem _root_.Turan5.image_cons {k : ℕ} (v : V) (t : Fin k → V) :
    univ.image (Fin.cons v t : Fin (k + 1) → V) = insert v (univ.image t) := by
  ext w
  simp only [mem_image, mem_univ, true_and, mem_insert]
  rw [Fin.exists_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, eq_comm]

/-- `ind (v, t)` is symmetric in the four entries of `t`. -/
theorem ind_cons_comp_perm (G : FiveGraph V) (v : V) (t : Fin 4 → V) (σ : Equiv.Perm (Fin 4)) :
    G.ind (Fin.cons v (t ∘ σ)) = G.ind (Fin.cons v t) := by
  apply ind_congr
  rw [image_cons, image_cons]
  congr 1
  ext w
  simp only [mem_image, mem_univ, true_and, Function.comp]
  exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩⟩

variable [Fintype V]

/-- `(v, t)` is an edge if and only if `v` lies in the neighbourhood of the set of entries of `t`. -/
theorem ind_cons (G : FiveGraph V) (v : V) (t : Fin 4 → V) :
    G.ind (Fin.cons v t) = if v ∈ G.nbhd (univ.image t) then 1 else 0 := by
  unfold ind nbhd
  simp only [image_cons, mem_filter, mem_univ, true_and]

/-! ### Sums over tuples -/

omit [DecidableEq V] in
/-- Random tuples have total mass `1`. -/
theorem _root_.Turan5.sum_prod_weights {μ : V → ℝ} (h : ∑ v, μ v = 1) (k : ℕ) :
    ∑ t : Fin k → V, ∏ i, μ (t i) = 1 := by
  classical
  have := (Finset.prod_univ_sum (fun _ : Fin k => (univ : Finset V)) (fun _ v => μ v)).symm
  rw [Fintype.piFinset_univ] at this
  rw [this]
  simp [h]

omit [DecidableEq V] in
/-- Split off the first entry of a tuple. -/
theorem _root_.Turan5.sum_cons {k : ℕ} (F : (Fin (k + 1) → V) → ℝ) :
    ∑ x : Fin (k + 1) → V, F x = ∑ v, ∑ t : Fin k → V, F (Fin.cons v t) := by
  classical
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => V) _ _ fun p => rfl).symm

omit [DecidableEq V] in
/-- If `μ` vanishes outside `P`, a sum over tuples can be restricted to tuples in `P`. -/
theorem _root_.Turan5.sum_restrict {k : ℕ} (P : V → Prop) [DecidablePred P] {μ : V → ℝ}
    (h : ∀ v, ¬ P v → μ v = 0) (F : (Fin k → V) → ℝ) :
    ∑ t : Fin k → {v // P v}, (∏ i, μ (t i)) * F (fun i => t i) =
      ∑ t : Fin k → V, (∏ i, μ (t i)) * F t := by
  classical
  refine Fintype.sum_of_injective (fun (t : Fin k → {v // P v}) i => (t i : V)) ?_ _ _ ?_
    fun _ => rfl
  · intro s t hst
    funext i
    exact Subtype.ext (congrFun hst i)
  · intro t ht
    have : ∃ i, ¬ P (t i) := by
      by_contra hcon
      push Not at hcon
      exact ht ⟨fun i => ⟨t i, hcon i⟩, rfl⟩
    obtain ⟨i, hi⟩ := this
    rw [Finset.prod_eq_zero (mem_univ i) (h _ hi), zero_mul]

/-! ### `J` and `link` -/

theorem J_nonneg (G : FiveGraph V) {μ : V → ℝ} (h : ∀ v, 0 ≤ μ v) : 0 ≤ G.J μ :=
  Finset.sum_nonneg fun x _ => mul_nonneg (Finset.prod_nonneg fun _ _ => h _) (G.ind_nonneg x)

theorem J_le_one (G : FiveGraph V) {μ : V → ℝ} (h : ∀ v, 0 ≤ μ v) (h1 : ∑ v, μ v = 1) :
    G.J μ ≤ 1 := by
  rw [← sum_prod_weights h1 5]
  exact Finset.sum_le_sum fun x _ =>
    mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => h _) (G.ind_le_one x)

theorem link_nonneg (G : FiveGraph V) {μ : V → ℝ} (h : ∀ v, 0 ≤ μ v) (v : V) : 0 ≤ G.link μ v :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => h _) (G.ind_nonneg _)

theorem link_le_one (G : FiveGraph V) {μ : V → ℝ} (h : ∀ v, 0 ≤ μ v) (h1 : ∑ v, μ v = 1) (v : V) :
    G.link μ v ≤ 1 := by
  rw [← sum_prod_weights h1 4]
  exact Finset.sum_le_sum fun x _ =>
    mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => h _) (G.ind_le_one _)

/-- The sum over tuples with an arbitrary weight `δ` for the first entry. -/
theorem sum_mul_link' (G : FiveGraph V) (μ δ : V → ℝ) :
    ∑ x : Fin 5 → V, (δ (x 0) * ∏ i : Fin 4, μ (x i.succ)) * G.ind x =
      ∑ v, δ v * G.link μ v := by
  rw [sum_cons]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold link
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

/-- The mean of the link probability is `J`. -/
theorem sum_mul_link (G : FiveGraph V) (μ : V → ℝ) : ∑ v, μ v * G.link μ v = G.J μ := by
  rw [← sum_mul_link']
  unfold J
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.prod_univ_succ (fun i => μ (x i))]

/-- `J` is the mean of the weight of the neighbourhood of a random quadruple. -/
theorem J_eq_sum_nbhd (G : FiveGraph V) (μ : V → ℝ) :
    G.J μ = ∑ t : Fin 4 → V, (∏ i, μ (t i)) * wt μ (G.nbhd (univ.image t)) := by
  rw [← sum_mul_link]
  unfold link wt
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun v => v ∈ G.nbhd (univ.image t))]
  rw [Finset.sum_eq_zero (s := univ.filter fun v => ¬ v ∈ G.nbhd (univ.image t)), add_zero]
  · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [ind_cons, ite_eq_left hv]; ring
  · intro v hv
    rw [ind_cons, ite_eq_right (mem_filter.1 hv).2]; ring

/-- All five entries play the same role: the sum with weight `δ` for the entry `i` and `μ` for the
others does not depend on `i`. -/
theorem sum_erase_mul (G : FiveGraph V) (μ δ : V → ℝ) (i : Fin 5) :
    ∑ x : Fin 5 → V, ((∏ j ∈ univ.erase i, μ (x j)) * δ (x i)) * G.ind x =
      ∑ v, δ v * G.link μ v := by
  rw [← sum_mul_link']
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.swap 0 i) (Equiv.refl V)) _ _ fun x => ?_
  have hx : (Equiv.arrowCongr (Equiv.swap 0 i) (Equiv.refl V)) x = x ∘ Equiv.swap 0 i := by
    funext j; simp [Equiv.arrowCongr]
  rw [hx, ind_comp_perm]
  congr 1
  have h1 : ∏ j ∈ univ.erase i, μ (x j) =
      ∏ j ∈ univ.erase (0 : Fin 5), μ ((x ∘ Equiv.swap 0 i) j) := by
    refine Finset.prod_equiv (Equiv.swap 0 i) (fun j => ?_) (fun j _ => by simp)
    simp only [mem_erase, mem_univ, and_true, ne_eq]
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  have h2 : ∏ j ∈ univ.erase (0 : Fin 5), μ ((x ∘ Equiv.swap 0 i) j) =
      ∏ j : Fin 4, μ ((x ∘ Equiv.swap 0 i) j.succ) := by
    rw [← Finset.compl_singleton, ← Fin.image_succ_univ,
      Finset.prod_image fun a _ b _ h => Fin.succ_injective _ h]
  rw [h1, h2]
  simp [mul_comm]

end FiveGraph

end Turan5
