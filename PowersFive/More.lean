import PowersFive.Steps

/-!
# Paper IV: further statements

In addition to `PowersFive.Defs`: Lemma 2.3 with the end point `p = 1`, the constant in Theorem 1.1 for large `n`, the identity (2.5), and
stability with a rate for every largest neighbourhood.
-/

namespace PowersFive

open Finset Powers

/-- Second half of Theorem 1.1: the constant is best possible even if the bound is only required for large `n`. -/
def FiveBest : Prop := ∀ p : ℝ, 1 ≤ p → ∀ (c : ℝ) (n₀ : ℕ),
  (∀ n ≥ n₀, ∀ G : KGraph 5 (Fin n), G.IndepNbhds → G.S p ≤ c * (n : ℝ) ^ (4 + p)) → lam 5 p ≤ c

/-- Lemma 2.3 with the end point `p = 1`, where the derivative and the power series are taken from the right. It implies `SplitFive`. -/
def SplitFiveFull : Prop :=
  (∀ p : ℝ, 1 ≤ p → ∃! a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ a' ∈ Set.Icc (0 : ℝ) 1, F 5 p a' ≤ F 5 p a) ∧
  ∀ α : ℝ → ℝ, IsSplit α → α 1 = 2 / 3 ∧ AnalyticOn ℝ α (Set.Ici 1) ∧ (∀ p : ℝ, 8 / 5 ≤ p → 3 / 4 < α p) ∧
    ∀ p : ℝ, 1 ≤ p → α p < 1 ∧ deriv (deriv (F 5 p)) (α p) < 0 ∧ 0 < derivWithin α (Set.Ici 1) p

/-- (2.5): `24 S_p(O(A, B)) = n ^ (4 + p) H_p(|A| / n, 1 / n)`. -/
def Grid : Prop := ∀ (n : ℕ) (A : Finset (Fin n)) (p : ℝ), 1 ≤ p → 3 ≤ A.card → A.card + 3 ≤ n →
  24 * (odd 5 A).S p = (n : ℝ) ^ (4 + p) * Hp p (A.card / n) (1 / n)

/-- The square root of the distance of `S_p` from the bound, plus `1 / n`. -/
noncomputable def epsn {n : ℕ} (G : KGraph 5 (Fin n)) (p : ℝ) : ℝ := √(24 * lam 5 p - 24 * G.S p / (n : ℝ) ^ (4 + p)) + 1 / n

/-- Stability with a rate, for every largest neighbourhood `A` (compare Theorem 4.1, which has a better rate for fixed `p ≥ 79/50`). -/
def StableLinearOn (I : Set ℝ) : Prop :=
  ∃ η₀ C : ℝ, 0 < η₀ ∧ ∀ (n : ℕ) (G : KGraph 5 (Fin n)) (A : Finset (Fin n)), Setup G A → ∀ p ∈ I, epsn G p ≤ η₀ →
    (dist G (odd 5 A) : ℝ) ≤ C * epsn G p * (n : ℝ) ^ 5 ∧ 24 * lam 5 p - 24 * F 5 p (ratio A) ≤ C * epsn G p

/-- The rate follows from the range statement. -/
def StableLinearOf : Prop :=
  ∀ (P₀ P : ℝ) (Q : Set (ℝ × ℝ)), 1 ≤ P₀ → RangeOn Q → (∀ p a : ℝ, P₀ ≤ p → p ≤ P → 0 < a → a ≤ 1 → (p, a) ∈ Q) → StableLinearOn (Set.Icc P₀ P)

end PowersFive
