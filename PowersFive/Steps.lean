import PowersFive.Defs
import Powers.Steps

/-!
# Paper IV: statements between the parts of the proof

`Setup`, `ratio` are those of `Powers.Steps`.
-/

namespace PowersFive

open Finset Powers

/-! ## Local theorem and stability -/

/-- Theorem 2.5 (Theorem A.2 of paper I), for all `1 ≤ p ≤ P`. -/
def LocalFive : Prop :=
  ∀ P : ℝ, 1 ≤ P → ∃ (ε c C : ℝ) (n₀ : ℕ), 0 < ε ∧ 0 < c ∧ 0 < C ∧ ∀ p : ℝ, 1 ≤ p → p ≤ P → ∀ n ≥ n₀,
    ∀ (G : KGraph 5 (Fin n)) (A : Finset (Fin n)), G.IndepNbhds →
      (∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 → F 5 p α = lam 5 p → |ratio A - α| ≤ ε) → (dist G (odd 5 A) : ℝ) ≤ ε * (n : ℝ) ^ 5 →
        ∃ R : Finset (Fin n), ((symmDiff A R).card : ℝ) ≤ C * (dist G (odd 5 A) : ℝ) / (n : ℝ) ^ 4 ∧
          c * (n : ℝ) ^ (p - 1) * (dist G (odd 5 R) : ℝ) ≤ (odd 5 R).S p - G.S p ∧
          (¬ G.edges ⊆ (odd 5 R).edges → c * (n : ℝ) ^ p ≤ (odd 5 R).S p - G.S p)

/-- Stability, uniformly for the exponents in `I`. -/
def StableOn (I : Set ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (δ₀ : ℝ) (n₀ : ℕ), 0 < δ₀ ∧ ∀ p ∈ I, ∀ n ≥ n₀, ∀ G : KGraph 5 (Fin n), G.IndepNbhds →
    (24 * lam 5 p - δ₀) * (n : ℝ) ^ (4 + p) ≤ 24 * G.S p →
      ∃ A : Finset (Fin n), (dist G (odd 5 A) : ℝ) ≤ ε * (n : ℝ) ^ 5 ∧ ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 → F 5 p α = lam 5 p → |ratio A - α| ≤ ε

/-- Theorem 7.2, first part: stability uniformly for `1 ≤ p ≤ P`. -/
def StableFive : Prop := ∀ P : ℝ, 1 ≤ P → StableOn (Set.Icc 1 P)

/-! ## Equal contributions, and the bound on a set of pairs `(p, a)` -/

/-- The deviation of the vertices of `X` from equal contributions to `S_p`, divided by `n ^ p`. -/
noncomputable def equalErr {n : ℕ} (G : KGraph 5 (Fin n)) (p : ℝ) (X : Finset (Fin n)) : ℝ :=
  ∑ T ∈ (univ : Finset (Fin n)).powersetCard 4,
    (((T ∩ X).card : ℝ) * (((G.nbhd T).card : ℝ) / n) ^ p +
      p * (((G.nbhd T).card : ℝ) / n) ^ (p - 1) * (((G.nbhd T ∩ X).card : ℝ) / n) -
      (4 + p) * ((X.card : ℝ) / n) * (((G.nbhd T).card : ℝ) / n) ^ p)

/-- The number of 5-sets with exactly one vertex in `V \ A` that are not edges (for `A` a neighbourhood). -/
def missing {n : ℕ} (G : KGraph 5 (Fin n)) (A : Finset (Fin n)) : ℝ := ∑ T ∈ A.powersetCard 4, (((univ \ A).card : ℝ) - (G.nbhd T).card)

/-- The bound for the pairs `(p, a)` in `Q`, with an error term and with a gain that is needed for stability. -/
def RangeOn (Q : Set (ℝ × ℝ)) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ p : ℝ, ∀ n ≥ n₀, ∀ (G : KGraph 5 (Fin n)) (A : Finset (Fin n)), Setup G A → (p, ratio A) ∈ Q →
    ∀ e : ℝ, 0 ≤ e → (∀ X : Finset (Fin n), |equalErr G p X| ≤ e * (n : ℝ) ^ 4) →
      24 * G.S p / (n : ℝ) ^ (4 + p) + c * (missing G A / (n : ℝ) ^ 5) ≤ 24 * lam 5 p + C * (e + 1 / n)

/-- Nearly equal contributions in nearly extremal 5-graphs. -/
def EqualNear : Prop :=
  ∀ P : ℝ, 1 ≤ P → ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 1 ≤ p → p ≤ P → FiveBoundAt p → ∀ n : ℕ, 1 ≤ n → ∀ G : KGraph 5 (Fin n), G.IndepNbhds →
    ∀ δ : ℝ, 24 * lam 5 p - 24 * G.S p / (n : ℝ) ^ (4 + p) = δ → δ ≤ 1 / 4 → ∀ X : Finset (Fin n), |equalErr G p X| ≤ C * √δ * (n : ℝ) ^ 4

/-! ## The main statements to be put together

`BoundOf` and `StableOf` are what the gluing has to prove; the certificates have to prove `RangeOn Q` for a set `Q` that contains `I × [0, 1]`. -/

/-- The bound follows from the range statement. -/
def BoundOf : Prop := ∀ (p : ℝ) (Q : Set (ℝ × ℝ)), 1 ≤ p → RangeOn Q → (∀ a : ℝ, 0 < a → a ≤ 1 → (p, a) ∈ Q) → FiveBoundAt p

/-- Stability follows from the range statement. -/
def StableOf : Prop :=
  ∀ (P₀ P : ℝ) (Q : Set (ℝ × ℝ)), 1 ≤ P₀ → RangeOn Q → (∀ p a : ℝ, P₀ ≤ p → p ≤ P → 0 < a → a ≤ 1 → (p, a) ∈ Q) → StableOn (Set.Icc P₀ P)

/-! ## Transfer of the results of paper I (`p = 1`) and of paper III -/

/-- Theorem 1.1 for `p = 1`. -/
def BoundOne : Prop := FiveBoundAt 1

/-- Theorem 2.6: stability for `p = 1`. -/
def StableOne : Prop := StableOn {1}

/-- All exponents that are large enough for paper III. -/
def LargeFive : Prop := (∀ p : ℝ, 511 / 100 ≤ p → FiveBoundAt p) ∧ ∀ P : ℝ, StableOn (Set.Icc (511 / 100) P)

/-- The exact theorem follows from stability and the local theorem. -/
def ExactOf : Prop := StableFive → LocalFive → FiveExact

/-- The classification follows from the bound for 5-graphs. -/
def ClassOf : Prop := FiveBound → Classification

/-- Uniqueness follows from the exact theorem and the lemma on the sizes. -/
def UniqueOf : Prop := FiveExact → SplitFive → Sizes → UniqueFive

end PowersFive
