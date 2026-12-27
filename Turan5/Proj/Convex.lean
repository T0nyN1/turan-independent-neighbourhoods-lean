import Turan5.Projection

/-!
# Lemma 3.10: a multilinear form on a convex hull

The vectors are moved from `𝒱` to its convex hull one after the other. For fixed other vectors the form is
linear in the remaining one, so the bound passes to the convex hull (a half-space is convex).
-/

namespace Turan5

open Finset

/-- The form with coefficients `C` at five vectors. -/
def multiForm (C : (Fin 5 → Fin 4) → ℝ) (v : Fin 5 → Fin 4 → ℝ) : ℝ :=
  ∑ x : Fin 5 → Fin 4, (∏ i, v i (x i)) * C x

/-- The form is linear in the vector `k`. -/
theorem multiForm_update (C : (Fin 5 → Fin 4) → ℝ) (v : Fin 5 → Fin 4 → ℝ) (k : Fin 5)
    (w : Fin 4 → ℝ) :
    multiForm C (Function.update v k w) =
      ∑ x : Fin 5 → Fin 4, w (x k) * ((∏ i ∈ univ.erase k, v i (x i)) * C x) := by
  unfold multiForm
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_prod_erase univ _ (mem_univ k), Function.update_self, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- For fixed other vectors the vectors `w` with `form ≤ B` form a convex set. -/
theorem convex_multiForm_le (C : (Fin 5 → Fin 4) → ℝ) (v : Fin 5 → Fin 4 → ℝ) (k : Fin 5) (B : ℝ) :
    Convex ℝ {w | multiForm C (Function.update v k w) ≤ B} := by
  intro w₁ h₁ w₂ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, multiForm_update] at h₁ h₂ ⊢
  have : ∑ x : Fin 5 → Fin 4, (a • w₁ + b • w₂) (x k) * ((∏ i ∈ univ.erase k, v i (x i)) * C x) =
      a * ∑ x : Fin 5 → Fin 4, w₁ (x k) * ((∏ i ∈ univ.erase k, v i (x i)) * C x) +
      b * ∑ x : Fin 5 → Fin 4, w₂ (x k) * ((∏ i ∈ univ.erase k, v i (x i)) * C x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [this]
  calc _ ≤ a * B + b * B := add_le_add (mul_le_mul_of_nonneg_left h₁ ha)
        (mul_le_mul_of_nonneg_left h₂ hb)
    _ = B := by rw [← add_mul, hab, one_mul]

/-- The bound for vectors of `𝒱` holds for vectors of the convex hull. -/
theorem multiForm_le_of_convexHull (C : (Fin 5 → Fin 4) → ℝ) (𝒱 : Set (Fin 4 → ℝ)) (B : ℝ)
    (h : ∀ v : Fin 5 → Fin 4 → ℝ, (∀ i, v i ∈ 𝒱) → multiForm C v ≤ B) (s : Finset (Fin 5)) :
    ∀ v : Fin 5 → Fin 4 → ℝ, (∀ i ∈ s, v i ∈ convexHull ℝ 𝒱) → (∀ i ∉ s, v i ∈ 𝒱) →
      multiForm C v ≤ B := by
  induction s using Finset.induction_on with
  | empty => exact fun v _ hv => h v fun i => hv i (notMem_empty i)
  | insert k s hk ih =>
    intro v h1 h2
    have hsub : 𝒱 ⊆ {w | multiForm C (Function.update v k w) ≤ B} := by
      intro w hw
      refine ih _ (fun i hi => ?_) (fun i hi => ?_)
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hk)]
        exact h1 i (mem_insert_of_mem hi)
      · by_cases hik : i = k
        · subst hik; rwa [Function.update_self]
        · rw [Function.update_of_ne hik]
          exact h2 i fun hc => (mem_insert.1 hc).elim hik hi
    have := convexHull_min hsub (convex_multiForm_le C v k B) (h1 k (mem_insert_self k s))
    simpa using this

theorem convexBound' : ConvexBound := by
  intro C 𝒱 B u hu h
  exact multiForm_le_of_convexHull C 𝒱 B h univ (fun _ => u) (fun _ _ => hu)
    (fun i hi => absurd (mem_univ i) hi)

end Turan5
