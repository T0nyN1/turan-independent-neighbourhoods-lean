import Powers.Base

/-!
# The sum `S_p` of a pulled back k-graph, for arbitrary multiplicities
-/

namespace Powers

open Finset

variable {k : ℕ} {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The number of copies of `v`. -/
def copies (f : W → V) (v : V) : ℕ := (univ.filter fun w => f w = v).card

omit [Fintype V] in
/-- The sets that `f` maps bijectively to `T` are the transversals of the fibres. -/
theorem card_transversal (f : W → V) (T : Finset V) :
    (((univ : Finset W).powersetCard T.card).filter fun T' => T'.image f = T).card = ∏ v ∈ T, copies f v := by
  have h1 : (T.pi fun v => univ.filter fun w => f w = v).card = ∏ v ∈ T, copies f v := card_pi _ _
  rw [← h1]
  symm
  have hval : ∀ g ∈ T.pi (fun v => univ.filter fun w => f w = v), ∀ v (hv : v ∈ T), f (g v hv) = v := by
    intro g hg v hv
    exact (mem_filter.1 (mem_pi.1 hg v hv)).2
  refine card_bij (fun g _ => T.attach.image fun v => g v.1 v.2) ?_ ?_ ?_
  · intro g hg
    have hv := hval g hg
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, ?_⟩
    · rw [card_image_of_injective, card_attach]
      intro x y hxy
      have := congrArg f hxy
      simp only [hv] at this
      exact Subtype.ext this
    · ext v
      simp only [mem_image, mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
        rw [hv]; exact hx
      · intro h
        exact ⟨_, ⟨v, h, rfl⟩, hv v h⟩
  · intro g hg g' hg' h
    funext v hv
    have : g v hv ∈ T.attach.image fun v => g v.1 v.2 := mem_image.2 ⟨⟨v, hv⟩, mem_attach _ _, rfl⟩
    rw [h] at this
    obtain ⟨⟨x, hx⟩, -, e⟩ := mem_image.1 this
    have e2 := congrArg f e
    simp only [hval g hg, hval g' hg'] at e2
    subst e2
    exact e.symm
  · intro T' hT'
    obtain ⟨h1, h2⟩ := mem_filter.1 hT'
    have hc := (mem_powersetCard.1 h1).2
    have hinj : Set.InjOn f (T' : Set W) := by
      apply card_image_iff.1
      rw [h2, hc]
    have hex : ∀ v ∈ T, ∃ w ∈ T', f w = v := by
      intro v hv
      rw [← h2] at hv
      exact mem_image.1 hv
    choose g hg1 hg2 using hex
    refine ⟨g, mem_pi.2 fun v hv => mem_filter.2 ⟨mem_univ _, hg2 v hv⟩, ?_⟩
    ext w
    simp only [mem_image, mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hg1 v hv
    · intro hw
      have hv : f w ∈ T := by rw [← h2]; exact mem_image_of_mem _ hw
      exact ⟨f w, hv, hinj (hg1 _ hv) hw (hg2 _ hv)⟩

theorem S_pull (G : KGraph k V) (hk : 1 ≤ k) (f : W → V) {p : ℝ} (hp : 0 < p) :
    (G.pull f).S p = ∑ T ∈ (univ : Finset V).powersetCard (k - 1),
      (∏ v ∈ T, (copies f v : ℝ)) * (∑ v ∈ G.nbhd T, (copies f v : ℝ)) ^ p := by
  unfold KGraph.S
  have h0 : ∀ T ∈ (univ : Finset W).powersetCard (k - 1), ¬ (T.image f).card = k - 1 → (((G.pull f).nbhd T).card : ℝ) ^ p = 0 := by
    intro T hT h
    have hc := (mem_powersetCard.1 hT).2
    rw [nbhd_pull_empty G f (by omega) (lt_of_le_of_ne card_image_le (by omega)), card_empty, Nat.cast_zero, Real.zero_rpow hp.ne']
  rw [← sum_filter_add_sum_filter_not _ (fun T => (T.image f).card = k - 1)]
  rw [sum_eq_zero (s := filter (fun T => ¬ (T.image f).card = k - 1) _) (fun T hT => h0 T (mem_filter.1 hT).1 (mem_filter.1 hT).2), add_zero]
  have hmaps : ∀ T ∈ filter (fun T => (T.image f).card = k - 1) ((univ : Finset W).powersetCard (k - 1)),
      T.image f ∈ (univ : Finset V).powersetCard (k - 1) :=
    fun T hT => mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hT).2⟩
  refine (sum_fiberwise_of_maps_to hmaps _).symm.trans (sum_congr rfl fun T hT => ?_)
  have hc := (mem_powersetCard.1 hT).2
  have hset : (filter (fun T' => T'.image f = T) (filter (fun T => (T.image f).card = k - 1) ((univ : Finset W).powersetCard (k - 1)))) =
      ((univ : Finset W).powersetCard T.card).filter fun T' => T'.image f = T := by
    ext T'
    simp only [mem_filter, hc]
    constructor
    · rintro ⟨⟨a, -⟩, b⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨⟨a, by rw [b, hc]⟩, b⟩
  rw [hset]
  have hval : ∀ T' ∈ ((univ : Finset W).powersetCard T.card).filter (fun T' => T'.image f = T),
      (((G.pull f).nbhd T').card : ℝ) ^ p = (∑ v ∈ G.nbhd T, (copies f v : ℝ)) ^ p := by
    intro T' hT'
    obtain ⟨h1, h2⟩ := mem_filter.1 hT'
    have hc' := (mem_powersetCard.1 h1).2
    rw [nbhd_pull G f (by omega) (by rw [h2, hc']), h2]
    congr 1
    have hm : ∀ w ∈ univ.filter (fun w => f w ∈ G.nbhd T), f w ∈ G.nbhd T := fun w hw => (mem_filter.1 hw).2
    rw [card_eq_sum_card_fiberwise hm]
    push_cast
    refine sum_congr rfl fun v hv => ?_
    unfold copies
    congr 2
    ext w
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨by rw [h]; exact hv, h⟩
  rw [sum_congr rfl hval, sum_const, card_transversal, nsmul_eq_mul]
  push_cast
  ring

theorem copies_sigma (m : V → ℕ) (v : V) : copies (Sigma.fst : (Σ v, Fin (m v)) → V) v = m v := by
  have h : (univ.filter fun w : Σ v, Fin (m v) => w.fst = v) = univ.map (Function.Embedding.sigmaMk v) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.sigmaMk_apply]
    constructor
    · rintro rfl; exact ⟨b, rfl⟩
    · rintro ⟨x, hx⟩; exact (congrArg Sigma.fst hx).symm
  rw [copies, h, card_map, card_univ, Fintype.card_fin]

end Powers
