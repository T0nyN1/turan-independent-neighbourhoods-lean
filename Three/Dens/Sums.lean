import Three.Dens.Bits

/-!
# Sums over six-tuples

Sums over `Fin 6 → α` as iterated sums, and the kernel function `tot` as a sum over the injective
maps `Fin 6 → Fin 6`.
-/

namespace Three.Dens
open Finset

theorem sum_cons {α M : Type*} [Fintype α] [AddCommMonoid M] {n : ℕ} (g : (Fin (n + 1) → α) → M) :
    ∑ X, g X = ∑ a, ∑ Y : Fin n → α, g (Fin.cons a Y) := by
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]; rfl

/-- A sum over six-tuples as an iterated sum. -/
theorem sum_fin6 {α M : Type*} [Fintype α] [AddCommMonoid M] (F : α → α → α → α → α → α → M) :
    ∑ X : Fin 6 → α, F (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)
      = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F a b c d e f := by
  simp only [sum_cons, Finset.univ_unique, Finset.sum_singleton]
  rfl

theorem S6_eq_sum (g : ℕ → ℕ) : S6 g = ∑ i : Fin 6, g i := by
  rw [Fin.sum_univ_six]
  show g 0 + (g 1 + (g 2 + (g 3 + (g 4 + g 5)))) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5
  ring

/-- The six numbers are distinct. -/
def Dist6 (a b c d e f : ℕ) : Prop :=
  ¬ b = a ∧ ¬ (c = a ∨ c = b) ∧ ¬ (d = a ∨ d = b ∨ d = c) ∧ ¬ (e = a ∨ e = b ∨ e = c ∨ e = d) ∧
    ¬ (f = a ∨ f = b ∨ f = c ∨ f = d ∨ f = e)

instance (a b c d e f : ℕ) : Decidable (Dist6 a b c d e f) := by unfold Dist6; infer_instance

theorem tot_eq_nested (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    tot F = ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, ∑ d : Fin 6, ∑ e : Fin 6, ∑ f : Fin 6,
      if Dist6 a b c d e f then F a b c d e f else 0 := by
  simp only [tot, S6_eq_sum, Bool.cond_eq_ite, Bool.or_eq_true, Nat.beq_eq]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h1 : (b : ℕ) = a
  · simp [Dist6, h1]
  simp only [h1, ↓reduceIte]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h2 : (c : ℕ) = a ∨ (c : ℕ) = b
  · simp [Dist6, h2]
  simp only [h2, ↓reduceIte]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases h3 : (d : ℕ) = a ∨ (d : ℕ) = b ∨ (d : ℕ) = c
  · simp [Dist6, h3]
  simp only [h3, ↓reduceIte]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h4 : (e : ℕ) = a ∨ (e : ℕ) = b ∨ (e : ℕ) = c ∨ (e : ℕ) = d
  · simp [Dist6, h4]
  simp only [h4, ↓reduceIte]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases h5 : (f : ℕ) = a ∨ (f : ℕ) = b ∨ (f : ℕ) = c ∨ (f : ℕ) = d ∨ (f : ℕ) = e <;>
    simp [Dist6, h1, h2, h3, h4, h5]

theorem inj_iff_dist (t : Fin 6 → Fin 6) :
    Function.Injective t ↔ Dist6 (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) := by
  constructor
  · intro h
    simp only [Dist6, Fin.val_inj, h.eq_iff]
    decide
  · intro hd i j hij
    have := congrArg Fin.val hij
    unfold Dist6 at hd
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at this; omega)

theorem tot_eq (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    tot F = ∑ t : Fin 6 → Fin 6,
      if Function.Injective t then F (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) else 0 := by
  rw [tot_eq_nested]
  simp only [inj_iff_dist]
  exact (sum_fin6 (α := Fin 6) fun a b c d e f : Fin 6 =>
    if Dist6 a b c d e f then F a b c d e f else 0).symm

/-- The injective maps `Fin 6 → Fin 6`, that is, the orderings of six vertices. -/
def P6 : Finset (Fin 6 → Fin 6) := univ.filter Function.Injective

theorem tot_eq' (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    tot F = ∑ t ∈ P6, F (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) := by
  rw [tot_eq, P6, Finset.sum_filter]

theorem tot_one : tot (fun _ _ _ _ _ _ => 1) = 720 := by decide +kernel

/-- There are `720` orderings.  The proof avoids every step in which the kernel would have to
compare closed arithmetic terms that contain `P6.card`: it would evaluate `P6` by brute force. -/
theorem card_P6 : P6.card = 720 := by
  have h : tot (fun _ _ _ _ _ _ => 1) = ∑ _t ∈ P6, 1 := tot_eq' _
  rw [Finset.card_eq_sum_ones]
  exact h.symm.trans tot_one

/-- A sum of a constant over the orderings. -/
theorem sum_P6_const {M : Type*} [AddCommMonoid M] (c : M) : ∑ _t ∈ P6, c = 720 • c := by
  rw [Finset.sum_const, card_P6]

theorem sum_P6_le {f : (Fin 6 → Fin 6) → ℕ} {c : ℕ} (h : ∀ t, f t ≤ c) :
    ∑ t ∈ P6, f t ≤ 720 * c :=
  calc ∑ t ∈ P6, f t ≤ ∑ _t ∈ P6, c := Finset.sum_le_sum fun t _ => h t
    _ = 720 * c := by rw [sum_P6_const, smul_eq_mul]

/-- Composing with a permutation permutes the orderings. -/
theorem sum_P6_comp {M : Type*} [AddCommMonoid M] (σ : Equiv.Perm (Fin 6))
    (F : (Fin 6 → Fin 6) → M) : ∑ t ∈ P6, F (σ ∘ t) = ∑ t ∈ P6, F t := by
  simp only [P6, Finset.sum_filter]
  refine Fintype.sum_equiv ((Equiv.refl (Fin 6)).arrowCongr σ) _ _ fun t => ?_
  have : ((Equiv.refl (Fin 6)).arrowCongr σ) t = σ ∘ t := rfl
  simp only [this, σ.injective.of_comp_iff]

/-- Reordering the six sample points does not change a sum over all samples. -/
theorem sum_comp_inj {α M : Type*} [Fintype α] [AddCommMonoid M] {t : Fin 6 → Fin 6}
    (ht : Function.Injective t) (F : (Fin 6 → α) → M) : ∑ X, F (X ∘ t) = ∑ X, F X := by
  let e : Fin 6 ≃ Fin 6 := Equiv.ofBijective t (Finite.injective_iff_bijective.1 ht)
  exact Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl α)) _ _ fun X => rfl

end Three.Dens
