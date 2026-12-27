import Mathlib

/-!
# Powers of codegrees in k-graphs with independent neighbourhoods (papers III and IV): definitions and statements for paper III

The statements use only the definitions of this file.
-/

namespace Powers

open Finset

/-- A `k`-graph on the vertex set `V`: a finite set of `k`-element subsets of `V`. -/
@[ext]
structure KGraph (k : ℕ) (V : Type*) where
  /-- the edges -/
  edges : Finset (Finset V)
  /-- every edge has `k` elements -/
  card_eq : ∀ e ∈ edges, e.card = k

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- The neighbourhood `N(T)`; it is used for sets `T` with `k - 1` elements. -/
def KGraph.nbhd (G : KGraph k V) (T : Finset V) : Finset V := univ.filter fun v => insert v T ∈ G.edges

/-- `G` has independent neighbourhoods: no `N(T)` contains an edge. -/
def KGraph.IndepNbhds (G : KGraph k V) : Prop := ∀ T : Finset V, T.card + 1 = k → ∀ e ∈ G.edges, ¬ e ⊆ G.nbhd T

/-- `S_p(G)`, the sum of the `p`-th powers of the codegrees of all `(k - 1)`-sets. -/
noncomputable def KGraph.S (G : KGraph k V) (p : ℝ) : ℝ := ∑ T ∈ (univ : Finset V).powersetCard (k - 1), ((G.nbhd T).card : ℝ) ^ p

/-- `O(A, B)` with `B = V \ A`: the `k`-sets that meet `B` in an odd number of vertices, but are not contained in `B`. -/
def odd (k : ℕ) (A : Finset V) : KGraph k V where
  edges := ((univ : Finset V).powersetCard k).filter fun e => Odd (e \ A).card ∧ (e \ A).card < k
  card_eq := fun _ he => (mem_powersetCard.1 (mem_filter.1 he).1).2

/-- The number of `k`-sets that are an edge of exactly one of the two `k`-graphs. -/
def dist (G H : KGraph k V) : ℕ := (symmDiff G.edges H.edges).card

/-- `G` has the largest `S_p` among the `k`-graphs with independent neighbourhoods on the same vertex set. -/
def KGraph.Best (G : KGraph k V) (p : ℝ) : Prop := G.IndepNbhds ∧ ∀ H : KGraph k V, H.IndepNbhds → H.S p ≤ G.S p

/-- The numbers `g_j`. -/
def g (k j : ℕ) (a : ℝ) : ℝ := if Odd j then a else if j + 1 < k then 1 - a else 0

/-- `F_{k,p}(a)` -/
noncomputable def F (k : ℕ) (p a : ℝ) : ℝ :=
  ∑ j ∈ range k, a ^ (k - 1 - j) * (1 - a) ^ j / ((k - 1 - j).factorial * j.factorial) * g k j a ^ p

/-- `λ_{k,p}`, the maximum of `F_{k,p}` on `[0, 1]`. -/
noncomputable def lam (k : ℕ) (p : ℝ) : ℝ := sSup (F k p '' Set.Icc 0 1)

/-- Odd `k`-graphs are asymptotically optimal for `p`. -/
def AsympOptimal (k : ℕ) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : KGraph k (Fin n), G.IndepNbhds →
    ∃ A : Finset (Fin n), G.S p ≤ (1 + ε) * (odd k A).S p

/-- `p₀(k)` -/
noncomputable def p₀ (k : ℕ) : ℝ := sInf {q : ℝ | 1 ≤ q ∧ ∀ p ≥ q, AsympOptimal k p}

/-! ## The results for all k -/

/-- Theorem 1.1 (i). -/
def ThresholdUpper : Prop :=
  (∀ k : ℕ, 4 ≤ k → ∀ p : ℝ, 3 * ((k : ℝ) - 1) ≤ p → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : KGraph k (Fin n), G.Best p → ∃ A, G = odd k A) ∧
  ∀ k : ℕ, 4 ≤ k → (∀ p : ℝ, 3 * ((k : ℝ) - 1) ≤ p → AsympOptimal k p) ∧ p₀ k ≤ 3 * ((k : ℝ) - 1)

/-- Theorem 1.1 (ii). -/
def ThresholdLower : Prop := ∀ k : ℕ, 6 ≤ k → (k : ℝ) / 6 ≤ p₀ k

/-- Theorem 1.1 (iii). -/
def NotOptimal : Prop := (∀ k : ℕ, 7 ≤ k → ¬ AsympOptimal k 2) ∧ ¬ AsympOptimal 6 (8 / 5)

/-- The pairs of Theorem 4.1: `k ≥ 4` and `p ≥ 3 (k - 1)`, or `4 ≤ k ≤ 8` and `p ≥ p_k`. -/
def Range (k : ℕ) (p : ℝ) : Prop :=
  (4 ≤ k ∧ 3 * ((k : ℝ) - 1) ≤ p) ∨ (k = 4 ∧ 389 / 100 ≤ p) ∨ (k = 5 ∧ 511 / 100 ≤ p) ∨ (k = 6 ∧ 662 / 100 ≤ p) ∨
    (k = 7 ∧ 817 / 100 ≤ p) ∨ (k = 8 ∧ 973 / 100 ≤ p)

/-- Theorem 4.1. -/
def LargeExponents : Prop :=
  ∀ (k : ℕ) (p : ℝ), Range k p →
    (∀ (n : ℕ) (G : KGraph k (Fin n)), 1 ≤ n → G.IndepNbhds →
      G.S p ≤ lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) + 2 * (k : ℝ) ^ 2 * (n : ℝ) ^ ((k : ℝ) - 2 + p)) ∧
    (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∃ A : Finset (Fin n),
      lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) - C * (n : ℝ) ^ ((k : ℝ) - 2 + p) ≤ (odd k A).S p) ∧
    (∃ C₁ ε₀ : ℝ, ∃ n₀ : ℕ, 0 < ε₀ ∧ ∀ n ≥ n₀, ∀ G : KGraph k (Fin n), G.IndepNbhds → ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
      (lam k p - ε) * (n : ℝ) ^ ((k : ℝ) - 1 + p) ≤ G.S p →
        ∃ A : Finset (Fin n), (dist G (odd k A) : ℝ) ≤ C₁ * (ε + 1 / n) * (n : ℝ) ^ k) ∧
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : KGraph k (Fin n), G.Best p → ∃ A, G = odd k A

/-! ## The results for 4-graphs -/

/-- The part of Theorem 1.2 (i) for one exponent, Theorem 7.1. -/
def FourBoundAt (p : ℝ) : Prop := ∀ (n : ℕ) (G : KGraph 4 (Fin n)), G.IndepNbhds → G.S p ≤ lam 4 p * (n : ℝ) ^ (3 + p)

/-- Theorem 1.2 (i). -/
def FourBound : Prop := (∀ p : ℝ, 1 ≤ p → FourBoundAt p) ∧ p₀ 4 = 1

/-- Theorem 1.2 (ii): the maximum is attained exactly by the odd 4-graphs with the best partition, and linear stability. -/
def FourExact : Prop :=
  ∀ P : ℝ, 1 ≤ P → ∃ (n₀ : ℕ) (C : ℝ), ∀ n ≥ n₀, ∀ p : ℝ, 1 ≤ p → p ≤ P →
    (∀ G : KGraph 4 (Fin n), G.Best p ↔ ∃ A : Finset (Fin n), G = odd 4 A ∧ ∀ A' : Finset (Fin n), (odd 4 A').S p ≤ (odd 4 A).S p) ∧
    ∀ G : KGraph 4 (Fin n), G.IndepNbhds → ∃ A : Finset (Fin n), ∀ A' : Finset (Fin n), (∀ A'' : Finset (Fin n), (odd 4 A'').S p ≤ (odd 4 A').S p) →
      (dist G (odd 4 A) : ℝ) ≤ C * (n : ℝ) ^ (1 - p) * ((odd 4 A').S p - G.S p)

/-- `F_φ` for 4-graphs: `F_{4,p}` with `φ` in place of the `p`-th power, times `6`. -/
noncomputable def Fconv (φ : ℝ → ℝ) (a : ℝ) : ℝ :=
  a ^ 3 * φ (1 - a) + 3 * a ^ 2 * (1 - a) * φ a + 3 * a * (1 - a) ^ 2 * φ (1 - a) + (1 - a) ^ 3 * φ a

/-- `D` is the largest codegree. -/
def KGraph.MaxCodeg (G : KGraph k V) (D : ℕ) : Prop :=
  (∀ T : Finset V, T.card + 1 = k → (G.nbhd T).card ≤ D) ∧ ∃ T : Finset V, T.card + 1 = k ∧ (G.nbhd T).card = D

/-- Theorem 6.2: all convex functions when the largest codegree is at least `0.722 n`; `s` is any number that is at least the left
derivative of `φ` at `a`, that is, an upper bound for the slopes to the left of `a`. -/
def ConvexFour : Prop :=
  ∀ (n : ℕ) (G : KGraph 4 (Fin n)) (D : ℕ) (φ : ℝ → ℝ) (s : ℝ), 4 ≤ n → G.IndepNbhds → G.MaxCodeg D → 722 / 1000 * (n : ℝ) ≤ D →
    ConvexOn ℝ (Set.Icc 0 1) φ → MonotoneOn φ (Set.Icc 0 1) → 0 ≤ φ 0 →
    (∀ t : ℝ, 0 ≤ t → t < (D : ℝ) / n → φ ((D : ℝ) / n) - φ t ≤ s * ((D : ℝ) / n - t)) →
      ∑ T ∈ (univ : Finset (Fin n)).powersetCard 3, φ (((G.nbhd T).card : ℝ) / n) ≤ (n : ℝ) ^ 3 / 6 * Fconv φ ((D : ℝ) / n) + s * (n : ℝ) ^ 2

/-- `α` is the function `p ↦ α_p`: the maximiser of `F_{4,p}` on `[1/2, 1]`. -/
def IsSplit (α : ℝ → ℝ) : Prop :=
  ∀ p : ℝ, 1 ≤ p → α p ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ ∀ a ∈ Set.Icc (1 / 2 : ℝ) 1, F 4 p a ≤ F 4 p (α p)

/-- Lemma 8.2 and the lemma on monotonicity. -/
def SplitFour : Prop :=
  (∀ p : ℝ, 1 ≤ p → ∃! a : ℝ, a ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ ∀ a' ∈ Set.Icc (1 / 2 : ℝ) 1, F 4 p a' ≤ F 4 p a) ∧
  ∀ α : ℝ → ℝ, IsSplit α → α 1 = 1 / 2 ∧ ContinuousOn α (Set.Ici 1) ∧ AnalyticOnNhd ℝ α (Set.Ioi 1) ∧
    ∀ p : ℝ, 1 < p → 1 / 2 < α p ∧ α p < 1 ∧ deriv (deriv (F 4 p)) (α p) < 0 ∧ 0 < deriv α p

/-- `H_p(u, h)` of Section 8. -/
noncomputable def Hp (p u h : ℝ) : ℝ :=
  u * (u - h) * (u - 2 * h) * (1 - u) ^ p + 3 * u * (u - h) * (1 - u) * (u - 2 * h) ^ p +
    3 * u * (1 - u) * (1 - u - h) * (1 - u - 2 * h) ^ p + (1 - u) * (1 - u - h) * (1 - u - 2 * h) * u ^ p

/-- `m` is a best size of the larger part. -/
def BestSize (p : ℝ) (n m : ℕ) : Prop :=
  n ≤ 2 * m ∧ m ≤ n ∧ ∃ A : Finset (Fin n), A.card = m ∧ ∀ A' : Finset (Fin n), (odd 4 A').S p ≤ (odd 4 A).S p

/-- The exponents in `[P₀, P]` with two best sizes. -/
def TwoSizes (P₀ P : ℝ) (n : ℕ) : Set ℝ := {p ∈ Set.Icc P₀ P | ∃ m₁ m₂, m₁ ≠ m₂ ∧ BestSize p n m₁ ∧ BestSize p n m₂}

/-- Theorem 8.13, on the sizes of the parts; with `FourExact` it gives Corollary 8.14 on uniqueness. -/
def Sizes : Prop :=
  ∀ α : ℝ → ℝ, IsSplit α → ∀ P₀ P : ℝ, 1 < P₀ → P₀ < P →
    ∃ (n₀ : ℕ) (C : ℝ) (αh : ℝ × ℝ → ℝ), AnalyticOnNhd ℝ αh (Set.Icc P₀ P ×ˢ {0}) ∧ (∀ p ∈ Set.Icc P₀ P, αh (p, 0) = α p) ∧
      (∀ n ≥ n₀, ∀ p ∈ Set.Icc P₀ P, ∀ m : ℕ, BestSize p n m ↔ |(m : ℝ) - n * αh (p, 1 / n)| ≤ 1 / 2) ∧
      (∀ n ≥ n₀, ∀ p ∈ Set.Icc P₀ P,
        |n * αh (p, 1 / n) - (α p * n + -(deriv (fun u => deriv (fun h => Hp p u h) 0) (α p) / deriv (deriv fun u => Hp p u 0) (α p)))| ≤ C / n) ∧
      ∀ n ≥ n₀, (TwoSizes P₀ P n).Finite ∧ |((TwoSizes P₀ P n).ncard : ℝ) - (α P - α P₀) * n| ≤ C

/-- `P_n(m)` -/
def Pn (n m : ℕ) : ℕ :=
  (n - m) * m.choose 2 * (m - 2) ^ 2 + (n - m).choose 3 * m ^ 2 + m.choose 3 * (n - m) ^ 2 + m * (n - m).choose 2 * (n - m - 2) ^ 2

/-- `h_n` -/
def hn (n : ℕ) : ℕ := if 4 ∣ n then 3 * n / 4 + 1 else (3 * n + 3) / 4

/-- Proposition 8.15: the best sizes for `p = 2`; Corollary 8.16: the maximum for large `n`. -/
def SquaresFour : Prop :=
  (∀ (n : ℕ) (A : Finset (Fin n)), (odd 4 A).S 2 = Pn n A.card) ∧
  (∀ n ≥ 9, ∀ m ≤ n, (∀ m' ≤ n, Pn n m' ≤ Pn n m) ↔ max m (n - m) = hn n) ∧
  (∀ m ≤ 8, (∀ m' ≤ 8, Pn 8 m' ≤ Pn 8 m) ↔ max m (8 - m) = 6 ∨ max m (8 - m) = 7) ∧
  (∀ n, 4 ≤ n → n ≤ 7 → ∀ m ≤ n, (∀ m' ≤ n, Pn n m' ≤ Pn n m) ↔ max m (n - m) = (3 * n + 3) / 4) ∧
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : KGraph 4 (Fin n), G.Best 2 ↔ ∃ A : Finset (Fin n), A.card = hn n ∧ G = odd 4 A

end Powers
