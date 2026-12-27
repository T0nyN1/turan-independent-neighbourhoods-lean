import Turan5.Uniform.Basic

/-!
# (3.1): uniform weights

Every edge is the image of exactly `120` tuples, so `J = 120 |G| / n ^ 5` for uniform weights.
-/

namespace Turan5

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A set with five elements is the set of entries of exactly `120` tuples. -/
theorem card_tuples_image_eq {e : Finset V} (he : e.card = 5) :
    (univ.filter fun x : Fin 5 → V => univ.image x = e).card = 120 := by
  have h : (univ.filter fun x : Fin 5 → V => univ.image x = e) =
      (univ : Finset (Fin 5 ↪ e)).image fun f i => (f i : V) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hx
      have hinj : Function.Injective x := by
        have h5 : (univ.image x).card = (univ : Finset (Fin 5)).card := by rw [hx, he]; simp
        have := Finset.card_image_iff.1 h5
        rwa [Finset.coe_univ, Set.injOn_univ] at this
      exact ⟨⟨fun i => ⟨x i, hx ▸ mem_image_of_mem x (mem_univ i)⟩,
        fun i j hij => hinj (congrArg Subtype.val hij)⟩, rfl⟩
    · rintro ⟨f, rfl⟩
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro v hv
        obtain ⟨i, _, rfl⟩ := mem_image.1 hv
        exact (f i).2
      · have hf : Function.Injective fun i => (f i : V) := Subtype.val_injective.comp f.injective
        rw [Finset.card_image_of_injective _ hf, he]
        simp
  rw [h, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_embedding_eq,
    Fintype.card_coe, he, Fintype.card_fin]
  · rfl
  · intro f g hfg
    ext i
    exact congrFun hfg i

/-- The number of ordered edges is `120 |G|`. -/
theorem sum_ind (G : FiveGraph V) : ∑ x : Fin 5 → V, G.ind x = 120 * G.edges.card := by
  unfold FiveGraph.ind
  have hmap : Set.MapsTo (fun x : Fin 5 → V => univ.image x)
      (univ.filter fun x : Fin 5 → V => univ.image x ∈ G.edges) G.edges :=
    fun x hx => (mem_filter.1 hx).2
  rw [Finset.sum_boole, Finset.card_eq_sum_card_fiberwise hmap]
  have : ∀ e ∈ G.edges, ((univ.filter fun x : Fin 5 → V => univ.image x ∈ G.edges).filter
      fun x => univ.image x = e).card = 120 := by
    intro e he
    rw [← card_tuples_image_eq (G.card_eq_five e he), Finset.filter_filter]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ he, h⟩⟩
  rw [Finset.sum_congr rfl this]
  simp [mul_comm]

/-- (3.1) for `p = 1`: `J = 120 |G| / n ^ 5` for constant weights `1 / n`. -/
theorem J_const (G : FiveGraph V) (c : ℝ) : G.J (fun _ => c) = c ^ 5 * (120 * G.edges.card) := by
  unfold FiveGraph.J
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.mul_sum, sum_ind]

theorem stepUniform' : StepUniform := by
  intro hW n G hG
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : G.edges = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun e he => ?_
      have h5 := G.card_eq_five e he
      have := Finset.card_le_univ e
      simp [h5] at this
    simp [this]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h := hW (Fin n) G hG (fun _ => 1 / (n : ℝ)) (fun _ => by positivity)
      (by simp [hn'.ne'])
    rw [J_const, div_pow, one_pow, one_div_mul_eq_div, div_lt_iff₀ (by positivity)] at h
    linarith

end Turan5
