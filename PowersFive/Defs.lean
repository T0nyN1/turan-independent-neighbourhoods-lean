import Powers.More

/-!
# Paper IV (5-graphs, all exponents `p ≥ 1`): definitions and statements

The definitions of `k`-graphs, `S_p`, odd `k`-graphs, `F_{k,p}` and `λ_{k,p}` are those of `Powers.Defs`. In the notation of the paper
`F_p = 24 F_{5,p}` and `L(p) = 24 λ_{5,p}`. Numbers are those of paper IV.
-/

namespace PowersFive

open Finset Powers

/-- The upper bound of Theorem 1.1 for one exponent. -/
def FiveBoundAt (p : ℝ) : Prop := ∀ (n : ℕ) (G : KGraph 5 (Fin n)), G.IndepNbhds → G.S p ≤ lam 5 p * (n : ℝ) ^ (4 + p)

/-- Theorem 1.1: the upper bound, and the constant is best possible. -/
def FiveBound : Prop :=
  (∀ p : ℝ, 1 ≤ p → FiveBoundAt p) ∧
    ∀ p : ℝ, 1 ≤ p → ∀ c : ℝ, (∀ (n : ℕ) (G : KGraph 5 (Fin n)), G.IndepNbhds → G.S p ≤ c * (n : ℝ) ^ (4 + p)) → lam 5 p ≤ c

/-- Theorem 1.2: the maximum is attained exactly by the odd 5-graphs with the best partition, and linear stability, uniformly for `1 ≤ p ≤ P`. -/
def FiveExact : Prop :=
  ∀ P : ℝ, 1 ≤ P → ∃ (n₀ : ℕ) (C : ℝ), ∀ n ≥ n₀, ∀ p : ℝ, 1 ≤ p → p ≤ P →
    (∀ G : KGraph 5 (Fin n), G.Best p ↔ ∃ A : Finset (Fin n), G = odd 5 A ∧ ∀ A' : Finset (Fin n), (odd 5 A').S p ≤ (odd 5 A).S p) ∧
    ∀ G : KGraph 5 (Fin n), G.IndepNbhds → ∃ A : Finset (Fin n), ∀ A' : Finset (Fin n), (∀ A'' : Finset (Fin n), (odd 5 A'').S p ≤ (odd 5 A').S p) →
      (dist G (odd 5 A) : ℝ) ≤ C * (n : ℝ) ^ (1 - p) * ((odd 5 A').S p - G.S p)

/-- Theorem 1.3: odd `k`-graphs are asymptotically optimal for all `p ≥ 1` if and only if `k ≤ 5`. -/
def Classification : Prop := ∀ k : ℕ, 3 ≤ k → ((∀ p : ℝ, 1 ≤ p → AsympOptimal k p) ↔ k ≤ 5)

/-! ## The sizes of the parts -/

/-- `α` is the function `p ↦ α_p`: a maximiser of `F_{5,p}` on `[0, 1]`. -/
def IsSplit (α : ℝ → ℝ) : Prop := ∀ p : ℝ, 1 ≤ p → α p ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ a ∈ Set.Icc (0 : ℝ) 1, F 5 p a ≤ F 5 p (α p)

/-- Lemma 2.3. -/
def SplitFive : Prop :=
  (∀ p : ℝ, 1 ≤ p → ∃! a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ a' ∈ Set.Icc (0 : ℝ) 1, F 5 p a' ≤ F 5 p a) ∧
  ∀ α : ℝ → ℝ, IsSplit α → α 1 = 2 / 3 ∧ ContinuousOn α (Set.Ici 1) ∧ AnalyticOnNhd ℝ α (Set.Ioi 1) ∧ (∀ p : ℝ, 8 / 5 ≤ p → 3 / 4 < α p) ∧
    StrictMonoOn α (Set.Ici 1) ∧ ∀ p : ℝ, 1 ≤ p → 2 / 3 ≤ α p ∧ α p < 1 ∧ deriv (deriv (F 5 p)) (α p) < 0 ∧ (1 < p → 0 < deriv α p)

/-- `H_p(u, h)` of Section 2. -/
noncomputable def Hp (p u h : ℝ) : ℝ :=
  u * (u - h) * (u - 2 * h) * (u - 3 * h) * (1 - u) ^ p +
    4 * (u * (u - h) * (u - 2 * h)) * (1 - u) * (u - 3 * h) ^ p +
    6 * (u * (u - h)) * ((1 - u) * (1 - u - h)) * (1 - u - 2 * h) ^ p +
    4 * u * ((1 - u) * (1 - u - h) * (1 - u - 2 * h)) * (u - h) ^ p

/-- `m` is a best size of the part `A`. -/
def BestSize (p : ℝ) (n m : ℕ) : Prop := ∃ A : Finset (Fin n), A.card = m ∧ ∀ A' : Finset (Fin n), (odd 5 A').S p ≤ (odd 5 A).S p

/-- Lemma 2.4 without the expansion of the maximum: the best sizes are the integers nearest to `n η_p(1/n)`, and `n η_p(1/n) = n α_p + γ_p + O(1/n)`. -/
def Sizes : Prop :=
  ∀ α : ℝ → ℝ, IsSplit α → ∀ P : ℝ, 1 ≤ P →
    ∃ (n₀ : ℕ) (C : ℝ) (η : ℝ × ℝ → ℝ), AnalyticOnNhd ℝ η (Set.Icc 1 P ×ˢ {0}) ∧ (∀ p ∈ Set.Icc 1 P, η (p, 0) = α p) ∧
      (∀ n ≥ n₀, ∀ p ∈ Set.Icc 1 P, ∀ m : ℕ, BestSize p n m ↔ |(m : ℝ) - n * η (p, 1 / n)| ≤ 1 / 2) ∧
      (∀ n ≥ n₀, ∀ p ∈ Set.Icc 1 P,
        |n * η (p, 1 / n) - (α p * n + -(deriv (fun u => deriv (fun h => Hp p u h) 0) (α p) / deriv (deriv fun u => Hp p u 0) (α p)))| ≤ C / n) ∧
      ∀ n ≥ n₀, StrictMonoOn (fun p => n * η (p, 1 / n)) (Set.Icc 1 P)

/-- The distance of `x` to the nearest integer. -/
noncomputable def toInt (x : ℝ) : ℝ := |x - round x|

/-- The expansion of the maximum in Lemma 2.4; all derivatives of `H_p` are taken at `(α_p, 0)`. -/
def SizesExpansion : Prop :=
  ∀ α : ℝ → ℝ, IsSplit α → ∀ P : ℝ, 1 ≤ P → ∃ (n₀ : ℕ) (C : ℝ), ∀ n ≥ n₀, ∀ p ∈ Set.Icc 1 P, ∀ A : Finset (Fin n),
    (∀ A' : Finset (Fin n), (odd 5 A').S p ≤ (odd 5 A).S p) → ∀ Hh Hhh Huh Huu : ℝ, Hh = deriv (fun h => Hp p (α p) h) 0 →
      Hhh = deriv (deriv fun h => Hp p (α p) h) 0 → Huh = deriv (fun u => deriv (fun h => Hp p u h) 0) (α p) → Huu = deriv (deriv fun u => Hp p u 0) (α p) →
        |24 * (odd 5 A).S p / (n : ℝ) ^ (4 + p) -
          (24 * lam 5 p + Hh / n + (Hhh - Huh ^ 2 / Huu + Huu * toInt (n * α p + -(Huh / Huu)) ^ 2) / (2 * (n : ℝ) ^ 2))| ≤ C / (n : ℝ) ^ 3

/-- Corollary 7.3: one extremal 5-graph up to isomorphism, except for `(α_P - 2/3) n + O(1)` exponents, for which there are two. -/
def UniqueFive : Prop :=
  ∀ α : ℝ → ℝ, IsSplit α → ∀ P : ℝ, 1 < P → ∃ (n₀ : ℕ) (C : ℝ), ∀ n ≥ n₀, ∃ X : Finset ℝ,
    (∀ p ∈ X, p ∈ Set.Icc 1 P) ∧ |(X.card : ℝ) - (α P - 2 / 3) * n| ≤ C ∧
    (∀ p ∈ Set.Icc 1 P, p ∉ X → ∃ G : KGraph 5 (Fin n), G.Best p ∧ ∀ H : KGraph 5 (Fin n), H.Best p → Iso G H) ∧
    ∀ p ∈ X, ∃ G₁ G₂ : KGraph 5 (Fin n), G₁.Best p ∧ G₂.Best p ∧ ¬ Iso G₁ G₂ ∧ ∀ H : KGraph 5 (Fin n), H.Best p → Iso G₁ H ∨ Iso G₂ H

end PowersFive
