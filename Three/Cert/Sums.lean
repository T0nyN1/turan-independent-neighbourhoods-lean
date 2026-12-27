import Mathlib
import Three.Cert.Kernel

/-! # Sums over five-tuples, and the kernel function `tot` as a sum over the orderings of five vertices -/

namespace Three.Cert
open Finset

theorem sum_cons {α M : Type*} [Fintype α] [AddCommMonoid M] {n : ℕ} (g : (Fin (n + 1) → α) → M) :
    ∑ X, g X = ∑ a, ∑ Y : Fin n → α, g (Fin.cons a Y) := by
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]; rfl

/-- A sum over five-tuples as an iterated sum. -/
theorem sum_fin5 {α M : Type*} [Fintype α] [AddCommMonoid M] (F : α → α → α → α → α → M) :
    ∑ X : Fin 5 → α, F (X 0) (X 1) (X 2) (X 3) (X 4) = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e := by
  simp only [sum_cons, Finset.univ_unique, Finset.sum_singleton]
  rfl

theorem S5_eq_sum (g : ℕ → ℕ) : S5 g = ∑ i : Fin 5, g i := by
  rw [Fin.sum_univ_five]
  show g 0 + (g 1 + (g 2 + (g 3 + g 4))) = g 0 + g 1 + g 2 + g 3 + g 4
  ring

/-- The five numbers are distinct. -/
def Dist5 (a b c d e : ℕ) : Prop :=
  ¬ b = a ∧ ¬ (c = a ∨ c = b) ∧ ¬ (d = a ∨ d = b ∨ d = c) ∧ ¬ (e = a ∨ e = b ∨ e = c ∨ e = d)

instance (a b c d e : ℕ) : Decidable (Dist5 a b c d e) := by unfold Dist5; infer_instance

theorem tot_eq_nested (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    tot F = ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5, ∑ e : Fin 5, if Dist5 a b c d e then F a b c d e else 0 := by
  simp only [tot, S5_eq_sum, Bool.cond_eq_ite, Bool.or_eq_true, Nat.beq_eq]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h1 : (b : ℕ) = a
  · simp [Dist5, h1]
  simp only [h1, ↓reduceIte]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h2 : (c : ℕ) = a ∨ (c : ℕ) = b
  · simp [Dist5, h2]
  simp only [h2, ↓reduceIte]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases h3 : (d : ℕ) = a ∨ (d : ℕ) = b ∨ (d : ℕ) = c
  · simp [Dist5, h3]
  simp only [h3, ↓reduceIte]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h4 : (e : ℕ) = a ∨ (e : ℕ) = b ∨ (e : ℕ) = c ∨ (e : ℕ) = d <;> simp [Dist5, h1, h2, h3, h4]

theorem inj_iff_dist (t : Fin 5 → Fin 5) : Function.Injective t ↔ Dist5 (t 0) (t 1) (t 2) (t 3) (t 4) := by
  constructor
  · intro h
    simp only [Dist5, Fin.val_inj, h.eq_iff]
    decide
  · intro hd i j hij
    have := congrArg Fin.val hij
    unfold Dist5 at hd
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at this; omega)

/-- The injective maps `Fin 5 → Fin 5`, that is, the orderings of five vertices. -/
def P5 : Finset (Fin 5 → Fin 5) := univ.filter Function.Injective

theorem tot_eq (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : tot F = ∑ t ∈ P5, F (t 0) (t 1) (t 2) (t 3) (t 4) := by
  rw [tot_eq_nested, P5, Finset.sum_filter]
  simp only [inj_iff_dist]
  exact (sum_fin5 (α := Fin 5) fun a b c d e : Fin 5 => if Dist5 a b c d e then F a b c d e else 0).symm

theorem tot_one : tot (fun _ _ _ _ _ => 1) = 120 := by decide +kernel

theorem card_P5 : P5.card = 120 := by
  have h : tot (fun _ _ _ _ _ => 1) = ∑ _t ∈ P5, 1 := tot_eq _
  rw [Finset.card_eq_sum_ones]
  exact h.symm.trans tot_one

/-- A sum of a constant over the orderings. -/
theorem sum_P5_const {M : Type*} [AddCommMonoid M] (c : M) : ∑ _t ∈ P5, c = 120 • c := by
  rw [Finset.sum_const, card_P5]

/-- Composing with a permutation permutes the orderings. -/
theorem sum_P5_comp {M : Type*} [AddCommMonoid M] (σ : Equiv.Perm (Fin 5)) (F : (Fin 5 → Fin 5) → M) :
    ∑ t ∈ P5, F (σ ∘ t) = ∑ t ∈ P5, F t := by
  simp only [P5, Finset.sum_filter]
  refine Fintype.sum_equiv ((Equiv.refl (Fin 5)).arrowCongr σ) _ _ fun t => ?_
  have : ((Equiv.refl (Fin 5)).arrowCongr σ) t = σ ∘ t := rfl
  simp only [this, σ.injective.of_comp_iff]

/-- Reordering the five sample points does not change a sum over all samples. -/
theorem sum_comp_inj {α M : Type*} [Fintype α] [AddCommMonoid M] {t : Fin 5 → Fin 5} (ht : Function.Injective t)
    (F : (Fin 5 → α) → M) : ∑ X, F (X ∘ t) = ∑ X, F X := by
  let e : Fin 5 ≃ Fin 5 := Equiv.ofBijective t (Finite.injective_iff_bijective.1 ht)
  exact Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl α)) _ _ fun X => rfl

end Three.Cert
