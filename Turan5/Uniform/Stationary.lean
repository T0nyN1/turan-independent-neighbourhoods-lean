import Turan5.Uniform.Basic

/-!
# Lemma 3.2 for `p = 1`: stationary weights

`μ` maximises `J` over the standard simplex. For two vertices `v`, `w` of positive weight, `0` is a
local maximum of `t ↦ J (μ + t (1_v - 1_w))`, so `link v = link w`. The mean of `link` is `J`, so the
common value is `J`. Then the vertices of weight `0` are deleted.
-/

namespace Turan5

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

namespace FiveGraph

/-- `J` is continuous. -/
theorem continuous_J (G : FiveGraph V) : Continuous G.J := by
  unfold J
  fun_prop

/-- The derivative of `J` in the direction `δ` is `5 ∑ v, δ v * link v`. -/
theorem hasDerivAt_J (G : FiveGraph V) (μ δ : V → ℝ) :
    HasDerivAt (fun t : ℝ => G.J fun v => μ v + t * δ v) (5 * ∑ v, δ v * G.link μ v) 0 := by
  have h1 : ∀ x : Fin 5 → V, HasDerivAt (fun t : ℝ => (∏ i, (μ (x i) + t * δ (x i))) * G.ind x)
      ((∑ i, (∏ j ∈ univ.erase i, μ (x j)) * δ (x i)) * G.ind x) 0 := by
    intro x
    have h := HasDerivAt.fun_finsetProd (u := (univ : Finset (Fin 5))) (x := (0 : ℝ))
      (f := fun i t => μ (x i) + t * δ (x i)) (f' := fun i => δ (x i))
      (fun i _ => by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δ (x i))).const_add (μ (x i)))
    simpa using h.mul_const (G.ind x)
  have h2 := HasDerivAt.fun_sum (u := (univ : Finset (Fin 5 → V))) fun x _ => h1 x
  have h3 : ∑ x : Fin 5 → V, (∑ i, (∏ j ∈ univ.erase i, μ (x j)) * δ (x i)) * G.ind x =
      5 * ∑ v, δ v * G.link μ v := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => G.sum_erase_mul μ δ i]
    simp
  rw [← h3]
  exact h2

/-- At a maximum of `J` on the simplex the link probabilities of two vertices of positive weight are
equal. -/
theorem link_eq_link (G : FiveGraph V) {μ : V → ℝ} (h0 : ∀ v, 0 ≤ μ v) (h1 : ∑ v, μ v = 1)
    (hmax : ∀ ν : V → ℝ, (∀ v, 0 ≤ ν v) → ∑ v, ν v = 1 → G.J ν ≤ G.J μ) {v w : V}
    (hv : 0 < μ v) (hw : 0 < μ w) : G.link μ v = G.link μ w := by
  set δ : V → ℝ := fun u => (if u = v then 1 else 0) - (if u = w then 1 else 0) with hδ
  have hd := G.hasDerivAt_J μ δ
  have hloc : IsLocalMax (fun t : ℝ => G.J fun u => μ u + t * δ u) 0 := by
    have hε : 0 < min (μ v) (μ w) := lt_min hv hw
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
    have htv := min_le_left (μ v) (μ w)
    have htw := min_le_right (μ v) (μ w)
    simp only [zero_mul, add_zero]
    refine hmax _ (fun u => ?_) ?_
    · have := h0 u
      simp only [hδ]
      split_ifs with h2 h3 h3
      · simpa using this
      · subst h2; linarith
      · subst h3; linarith
      · simpa using this
    · rw [Finset.sum_add_distrib, h1, ← Finset.mul_sum]
      simp [hδ]
  have h := hloc.hasDerivAt_eq_zero hd
  simp only [hδ, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', mem_univ, ite_true] at h
  linarith

/-- At a maximum of `J` on the simplex every vertex of positive weight has link probability `J`. -/
theorem link_eq_J (G : FiveGraph V) {μ : V → ℝ} (h0 : ∀ v, 0 ≤ μ v) (h1 : ∑ v, μ v = 1)
    (hmax : ∀ ν : V → ℝ, (∀ v, 0 ≤ ν v) → ∑ v, ν v = 1 → G.J ν ≤ G.J μ) {v : V}
    (hv : 0 < μ v) : G.link μ v = G.J μ := by
  rw [← sum_mul_link]
  have : ∀ w ∈ (univ : Finset V), μ w * G.link μ w = μ w * G.link μ v := by
    intro w _
    rcases (h0 w).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [G.link_eq_link h0 h1 hmax hv h]
  rw [Finset.sum_congr rfl this, ← Finset.sum_mul, h1, one_mul]

/-- The `5`-graph induced on the vertices with `P`. -/
def restrict (G : FiveGraph V) (P : V → Prop) [DecidablePred P] : FiveGraph {v // P v} where
  edges := univ.filter fun e => e.map (Function.Embedding.subtype P) ∈ G.edges
  card_eq_five := fun e he => by
    rw [← Finset.card_map (Function.Embedding.subtype P)]
    exact G.card_eq_five _ (mem_filter.1 he).2

theorem mem_restrict (G : FiveGraph V) (P : V → Prop) [DecidablePred P] (e : Finset {v // P v}) :
    e ∈ (G.restrict P).edges ↔ e.map (Function.Embedding.subtype P) ∈ G.edges := by
  simp [restrict]

theorem IndepNbhds.restrict {G : FiveGraph V} (h : G.IndepNbhds) (P : V → Prop) [DecidablePred P] :
    (G.restrict P).IndepNbhds := by
  intro T hT e he hsub
  refine h (T.map (Function.Embedding.subtype P)) (by simpa using hT) _
    ((G.mem_restrict P e).1 he) fun v hv => ?_
  obtain ⟨u, hu, rfl⟩ := mem_map.1 hv
  have := (mem_filter.1 (hsub hu)).2
  rw [mem_restrict, Finset.map_insert] at this
  exact mem_filter.2 ⟨mem_univ _, this⟩

theorem ind_restrict (G : FiveGraph V) (P : V → Prop) [DecidablePred P] (x : Fin 5 → {v // P v}) :
    (G.restrict P).ind x = G.ind fun i => (x i : V) := by
  have : (univ.image x).map (Function.Embedding.subtype P) = univ.image fun i => (x i : V) := by
    rw [Finset.map_eq_image, Finset.image_image]; rfl
  unfold ind
  simp only [mem_restrict, this]

theorem J_restrict (G : FiveGraph V) (P : V → Prop) [DecidablePred P] {μ : V → ℝ}
    (h : ∀ v, ¬ P v → μ v = 0) : (G.restrict P).J (fun v => μ v) = G.J μ := by
  unfold J
  simp only [ind_restrict]
  exact sum_restrict P h G.ind

theorem link_restrict (G : FiveGraph V) (P : V → Prop) [DecidablePred P] {μ : V → ℝ}
    (h : ∀ v, ¬ P v → μ v = 0) (v : {v // P v}) :
    (G.restrict P).link (fun v => μ v) v = G.link μ v := by
  unfold link
  simp only [ind_restrict]
  rw [← sum_restrict P h fun t => G.ind (Fin.cons (v : V) t)]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 2
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

end FiveGraph

/-- The standard simplex is compact. -/
theorem isCompact_weights (V : Type) [Fintype V] :
    IsCompact {ν : V → ℝ | (∀ v, 0 ≤ ν v) ∧ ∑ v, ν v = 1} := by
  have h : IsCompact (Set.Icc (0 : V → ℝ) 1 ∩ {ν : V → ℝ | ∑ v, ν v = 1}) :=
    isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  convert h using 1
  ext ν
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, Pi.le_def, Pi.zero_apply,
    Pi.one_apply]
  refine ⟨fun ⟨h0, h1⟩ => ⟨⟨h0, fun v => ?_⟩, h1⟩, fun ⟨⟨h0, _⟩, h1⟩ => ⟨h0, h1⟩⟩
  rw [← h1]
  exact Finset.single_le_sum (fun w _ => h0 w) (mem_univ v)

/-- `J` has a maximum on the standard simplex. -/
theorem exists_max_J (G : FiveGraph V) {μ : V → ℝ} (h0 : ∀ v, 0 ≤ μ v) (h1 : ∑ v, μ v = 1) :
    ∃ ν : V → ℝ, (∀ v, 0 ≤ ν v) ∧ ∑ v, ν v = 1 ∧ G.J μ ≤ G.J ν ∧
      ∀ ν' : V → ℝ, (∀ v, 0 ≤ ν' v) → ∑ v, ν' v = 1 → G.J ν' ≤ G.J ν := by
  obtain ⟨ν, hν, hm⟩ := (isCompact_weights V).exists_isMaxOn ⟨μ, h0, h1⟩
    G.continuous_J.continuousOn
  exact ⟨ν, hν.1, hν.2, hm ⟨h0, h1⟩, fun ν' h h' => hm ⟨h, h'⟩⟩

theorem stepStationary' : StepStationary := by
  classical
  intro hno V _ _ G hG μ h0 h1
  by_contra hJ
  rw [not_lt] at hJ
  obtain ⟨ν, hν0, hν1, hle, hmax⟩ := exists_max_J G h0 h1
  have hz : ∀ v, ¬ 0 < ν v → ν v = 0 := fun v hv => le_antisymm (not_lt.1 hv) (hν0 v)
  refine hno {v // 0 < ν v} (G.restrict fun v => 0 < ν v) (fun v => ν v)
    ⟨hG.restrict _, ⟨fun v => v.2, ?_⟩, fun v => ?_, ?_⟩
  · rw [← hν1]
    refine Fintype.sum_of_injective (fun v : {v // 0 < ν v} => (v : V)) Subtype.val_injective _ _
      (fun v hv => hz v fun h => hv ⟨⟨v, h⟩, rfl⟩) fun _ => rfl
  · rw [G.link_restrict _ hz, G.J_restrict _ hz]
    exact G.link_eq_J hν0 hν1 hmax v.2
  · rw [G.J_restrict _ hz]
    exact hJ.trans hle

end Turan5
