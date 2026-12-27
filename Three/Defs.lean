import Mathlib

/-!
# Convex functions of codegrees in 3-graphs with independent neighbourhoods (paper II): definitions and statements

The statements use only the definitions of this file.
-/

namespace Three

open Finset

/-- A `3`-graph on the vertex set `V`: a finite set of `3`-element subsets of `V`. -/
@[ext]
structure ThreeGraph (V : Type*) where
  /-- the edges -/
  edges : Finset (Finset V)
  /-- every edge has three elements -/
  card_eq_three : ∀ e ∈ edges, e.card = 3

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The neighbourhood `N(i, j)`; it is empty if `i = j`. -/
def ThreeGraph.nbhd (G : ThreeGraph V) (i j : V) : Finset V := univ.filter fun v => ({i, j, v} : Finset V) ∈ G.edges

/-- `G` is free: it has independent neighbourhoods, that is, no `N(i, j)` contains an edge. -/
def ThreeGraph.Free (G : ThreeGraph V) : Prop := ∀ i j, i ≠ j → ∀ e ∈ G.edges, ¬ e ⊆ G.nbhd i j

/-- The codegree of the pair `i, j`. -/
def ThreeGraph.codeg (G : ThreeGraph V) (i j : V) : ℕ := (G.nbhd i j).card

/-- `O(A, V \ A)`: the triples with exactly two vertices in `A`. -/
def odd (A : Finset V) : ThreeGraph V where
  edges := ((univ : Finset V).powersetCard 3).filter fun e => (e ∩ A).card = 2
  card_eq_three := fun _ he => (mem_powersetCard.1 (mem_filter.1 he).1).2

/-! ## Functions -/

/-- The functions of Theorem 1.1: convex and nondecreasing on `[0, 1]` with the value `0` at `0`. -/
structure Admissible (φ : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ (Set.Icc 0 1) φ
  mono : MonotoneOn φ (Set.Icc 0 1)
  zero : φ 0 = 0

/-- The functions of Theorem 1.3: strictly convex and nonnegative on `[0, 1]` with the value `0` at `0`. -/
structure StrictAdmissible (φ : ℝ → ℝ) : Prop where
  convex : StrictConvexOn ℝ (Set.Icc 0 1) φ
  nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ t
  zero : φ 0 = 0

/-- `F_φ(a) = a² φ(1 - a) + 2 a (1 - a) φ(a)` -/
noncomputable def F (φ : ℝ → ℝ) (a : ℝ) : ℝ := a ^ 2 * φ (1 - a) + 2 * a * (1 - a) * φ a

/-- `M_φ`, the maximum of `F_φ` on `[0, 1]`. -/
noncomputable def M (φ : ℝ → ℝ) : ℝ := sSup (F φ '' Set.Icc 0 1)

/-- `Σ φ(d(x, y) / n)` over the unordered pairs of vertices. -/
noncomputable def ThreeGraph.sum (G : ThreeGraph V) (φ : ℝ → ℝ) : ℝ :=
  1 / 2 * ∑ i, ∑ j, if i = j then 0 else φ ((G.codeg i j : ℝ) / Fintype.card V)

/-! ## Weighted 3-graphs -/

/-- Probability weights (zero is allowed). -/
structure IsWeight (x : V → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  sum_one : ∑ i, x i = 1

/-- The codegree weight `w_{ij}`. -/
def ThreeGraph.w (G : ThreeGraph V) (x : V → ℝ) (i j : V) : ℝ := ∑ v ∈ G.nbhd i j, x v

/-- `S_φ = Σ_{i ≠ j} x_i x_j φ(w_{ij})` -/
noncomputable def ThreeGraph.S (G : ThreeGraph V) (x : V → ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else x i * x j * φ (G.w x i j)

/-- `a` is the largest codegree weight. -/
def ThreeGraph.MaxWeight (G : ThreeGraph V) (x : V → ℝ) (a : ℝ) : Prop :=
  (∀ i j, i ≠ j → G.w x i j ≤ a) ∧ ∃ i j, i ≠ j ∧ G.w x i j = a

/-! ## The theorems -/

/-- Theorem 1.1. -/
def ConvexBound : Prop :=
  ∀ φ, Admissible φ → ∀ n ≥ 2, ∀ G : ThreeGraph (Fin n), G.Free → G.sum φ ≤ (n : ℝ) ^ 2 / 2 * M φ

/-- Theorem 1.2. -/
def FixedCodegree : Prop :=
  ∀ φ, Admissible φ → ∀ n ≥ 2, ∀ G : ThreeGraph (Fin n), G.Free → ∀ i j, i ≠ j → (∀ i' j', i' ≠ j' → G.codeg i' j' ≤ G.codeg i j) →
    0.585 ≤ (G.codeg i j : ℝ) / n → G.sum φ ≤ (n : ℝ) ^ 2 / 2 * F φ ((G.codeg i j : ℝ) / n)

/-- Theorem 2.1. -/
def Weighted : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : ThreeGraph V) (x : V → ℝ) (φ : ℝ → ℝ) (a : ℝ),
    G.Free → IsWeight x → Admissible φ → G.MaxWeight x a →
      (a ≤ 1 / 2 → G.S x φ ≤ F φ (2 / 3)) ∧
      (1 / 2 ≤ a → a ≤ 117 / 200 → G.S x φ ≤ F φ (16 / 25)) ∧
      (117 / 200 ≤ a → G.S x φ ≤ F φ a)

/-- The weight of the triples of distinct vertices that lie in exactly one of `G` and `H`. -/
def distW (G H : ThreeGraph V) (x : V → ℝ) : ℝ := ∑ e ∈ symmDiff G.edges H.edges, ∏ i ∈ e, x i

/-- Theorem 4.1 (stability). -/
def Stability : Prop :=
  ∀ φ, StrictAdmissible φ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : ThreeGraph V) (x : V → ℝ) (a ε : ℝ),
      2 ≤ Fintype.card V → G.Free → IsWeight x → G.MaxWeight x a → 0 ≤ ε → ε ≤ ε₀ → M φ - ε ≤ G.S x φ →
        117 / 200 < a ∧ a ≤ 1 - c ∧ M φ - ε ≤ F φ a ∧
          ∀ u v, u ≠ v → G.w x u v = a → distW G (odd (G.nbhd u v)) x ≤ C * ε

/-- `Σ φ(d / n)` for `O(A, V \ A)` with `|A| = m` and `|V| = n`. -/
noncomputable def f (φ : ℝ → ℝ) (n m : ℕ) : ℝ :=
  m.choose 2 * φ (((n : ℝ) - m) / n) + m * ((n : ℝ) - m) * φ (((m : ℝ) - 1) / n)

/-- `m` maximises `f φ n` over `1 ≤ m ≤ n`. -/
def BestSize (φ : ℝ → ℝ) (n m : ℕ) : Prop := 1 ≤ m ∧ m ≤ n ∧ ∀ k, 1 ≤ k → k ≤ n → f φ n k ≤ f φ n m

/-- The maximum of `Σ φ(d / n)` over free 3-graphs on `n` vertices is attained exactly by the `O(A, V \ A)` with the best `|A|`. -/
def ExactFor (φ : ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ G : ThreeGraph (Fin n), G.Free →
    ((∀ H : ThreeGraph (Fin n), H.Free → H.sum φ ≤ G.sum φ) ↔ ∃ A : Finset (Fin n), BestSize φ n A.card ∧ G = odd A)

/-- The sum for `O(A, V \ A)` is `f φ n |A|`. -/
def SumOdd : Prop := ∀ (φ : ℝ → ℝ) (n : ℕ) (A : Finset (Fin n)), 1 ≤ A.card → φ 0 = 0 → (odd A).sum φ = f φ n A.card

/-- The bound of Theorem 1.1 is asymptotically best possible. -/
def Sharp : Prop :=
  ∀ φ, Admissible φ → ∀ ε : ℝ, 0 < ε → ∃ n₀, ∀ n ≥ n₀, ∃ G : ThreeGraph (Fin n), G.Free ∧ (n : ℝ) ^ 2 / 2 * (M φ - ε) ≤ G.sum φ

/-- Theorem 1.3, first part. -/
def ExactMaximum : Prop := ∀ φ, StrictAdmissible φ → ∃ n₀, ∀ n ≥ n₀, ExactFor φ n

/-- Theorem 1.3 for powers. -/
def ExactPowers : Prop := ∀ p : ℝ, 1 < p → ∃ n₀, ∀ n ≥ n₀, ExactFor (fun t => t ^ p) n

/-- Theorem 1.3, last sentence, and Theorem 6.1: `n₀ = 10⁶` for the sum of squares. -/
def ExactSquares : Prop := ∀ n ≥ 10 ^ 6, ExactFor (fun t => t ^ 2) n

/-- Lemma 5.1. -/
def SplitUnique : Prop :=
  ∀ p : ℝ, 1 < p → ∃ α : ℝ, 2 / 3 < α ∧ α < 1 ∧ (∀ a ∈ Set.Icc (0 : ℝ) 1, a ≠ α → F (fun t => t ^ p) a < F (fun t => t ^ p) α) ∧
    deriv (deriv (F fun t => t ^ p)) α < 0

/-- `α` is the function `p ↦ α_p` of Lemma 5.1. -/
def IsSplit (α : ℝ → ℝ) : Prop :=
  ∀ p : ℝ, 1 < p → α p ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ a ∈ Set.Icc (0 : ℝ) 1, F (fun t => t ^ p) a ≤ F (fun t => t ^ p) (α p)

/-- Lemma 5.2. -/
def SplitMonotone : Prop :=
  ∀ α : ℝ → ℝ, IsSplit α → AnalyticOnNhd ℝ α (Set.Ioi 1) ∧ ∀ p : ℝ, 1 < p → 0 < deriv α p

/-- `H_p(u, h)` of Section 5. -/
noncomputable def Hp (p u h : ℝ) : ℝ := u * (u - h) * (1 - u) ^ p + 2 * u * (1 - u) * (u - h) ^ p

/-- `k` is an integer nearest to `x`. -/
def Nearest (k : ℕ) (x : ℝ) : Prop := |(k : ℝ) - x| ≤ 1 / 2

/-- Theorem 5.3. -/
def Sizes : Prop :=
  ∀ α : ℝ → ℝ, IsSplit α → ∀ P₀ P : ℝ, 1 < P₀ → P₀ < P →
    ∃ (n₀ : ℕ) (C : ℝ) (αh : ℝ × ℝ → ℝ), AnalyticOnNhd ℝ αh (Set.Icc P₀ P ×ˢ {0}) ∧ (∀ p ∈ Set.Icc P₀ P, αh (p, 0) = α p) ∧
      (∀ n ≥ n₀, ∀ p ∈ Set.Icc P₀ P, ∀ m : ℕ, BestSize (fun t => t ^ p) n m ↔ Nearest m (n * αh (p, 1 / n))) ∧
      (∀ n ≥ n₀, ∀ p ∈ Set.Icc P₀ P,
        |n * αh (p, 1 / n) - (α p * n + -(deriv (fun u => deriv (fun h => Hp p u h) 0) (α p) / deriv (deriv fun u => Hp p u 0) (α p)))| ≤ C / n) ∧
      ∀ n ≥ n₀, {p ∈ Set.Icc P₀ P | ∃ m₁ m₂, m₁ ≠ m₂ ∧ BestSize (fun t => t ^ p) n m₁ ∧ BestSize (fun t => t ^ p) n m₂}.Finite ∧
        |({p ∈ Set.Icc P₀ P | ∃ m₁ m₂, m₁ ≠ m₂ ∧ BestSize (fun t => t ^ p) n m₁ ∧ BestSize (fun t => t ^ p) n m₂}.ncard : ℝ) -
          (α P - α P₀) * n| ≤ C

/-- Proposition 6.2: one or two adjacent best sizes for the sum of squares, and when there are two. -/
def Ties : Prop :=
  (∀ n ≥ 3, ∃ m, BestSize (fun t => t ^ 2) n m ∧ ∀ k, BestSize (fun t => t ^ 2) n k → k = m ∨ k = m + 1) ∧
  (∀ n ≥ 3, (∃ m, BestSize (fun t => t ^ 2) n m ∧ BestSize (fun t => t ^ 2) n (m + 1)) ↔
    ∃ t ≥ 1, 1 < n - 1 ∧ 2 * (n - 1) ^ 2 = 4 * t ^ 2 + 5 * t + 2) ∧
  {n | n ≤ 36927 ∧ ∃ t ≥ 1, 1 < n - 1 ∧ 2 * (n - 1) ^ 2 = 4 * t ^ 2 + 5 * t + 2} = {33, 1088, 36927} ∧
  {n | ∃ t ≥ 1, 1 < n - 1 ∧ 2 * (n - 1) ^ 2 = 4 * t ^ 2 + 5 * t + 2}.Infinite ∧
  (∀ k, BestSize (fun t => t ^ 2) 33 k ↔ k = 23 ∨ k = 24)

end Three
