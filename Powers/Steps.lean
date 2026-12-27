import Powers.Base

/-!
# Statements between the parts of the proof of paper III

`a = |A| / n` and `b = 1 - a`, where `A` is a largest neighbourhood.
-/

namespace Powers

open Finset

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- `A` is a largest neighbourhood of `G`, and `G` has an edge. -/
structure Setup (G : KGraph k V) (A : Finset V) : Prop where
  indep : G.IndepNbhds
  nbhd : ∃ T : Finset V, T.card + 1 = k ∧ G.nbhd T = A
  max : ∀ T : Finset V, T.card + 1 = k → (G.nbhd T).card ≤ A.card
  pos : A.Nonempty

/-- `a = D / n` -/
noncomputable def ratio (A : Finset V) : ℝ := (A.card : ℝ) / Fintype.card V

/-! ## The main inequality and admissible pairs -/

/-- `U_{k,p}(a)` -/
noncomputable def U (k : ℕ) (p a : ℝ) : ℝ := (a ^ (k - 1) * (min a (1 - a)) ^ p + (1 - a ^ (k - 1)) * a ^ p) / (k - 1).factorial

/-- `θ₁` -/
noncomputable def θ₁ (k : ℕ) (p a ξ : ℝ) : ℝ := (1 - (2 * a - 1) ^ (k - 2)) / 2 / (ξ ^ (k - 2) * (1 - ((1 - ξ) / a) ^ p))

/-- `θ₂` -/
noncomputable def θ₂ (k : ℕ) (p a ξ : ℝ) : ℝ := ((k : ℝ) - 2) * (1 - a) / (2 * (2 * a - 1)) * (1 / (1 - ((ξ + (1 - a)) / a) ^ p))

/-- `θ₃` -/
noncomputable def θ₃ (k : ℕ) (a : ℝ) : ℝ := if Odd k then k * ((1 - a) / a) ^ (k - 1) else 0

/-- `θ` -/
noncomputable def θ (k : ℕ) (p a ξ : ℝ) : ℝ := max (θ₁ k p a ξ) (max (θ₂ k p a ξ) (θ₃ k a))

/-- `κ` -/
noncomputable def κ (k : ℕ) (p a ξ : ℝ) : ℝ := max 0 (1 - 1 / θ k p a ξ)

/-- Condition (A) -/
def CondA (k : ℕ) (p η a : ℝ) : Prop := U k p a ≤ (1 - η) * lam k p

/-- Condition (B) -/
def CondB (k : ℕ) (p η a : ℝ) : Prop :=
  1 / 2 < a ∧ ∃ ξ : ℝ, 1 - a < ξ ∧ ξ < 2 * a - 1 ∧ 1 - a + η ≤ ξ ∧ ξ ≤ 2 * a - 1 - η ∧ θ k p a ξ ≤ 1 - η

/-- Condition (C) -/
def CondC (k : ℕ) (p η a : ℝ) : Prop :=
  1 / 2 < a ∧ ∃ ξ : ℝ, 1 - a < ξ ∧ ξ < 2 * a - 1 ∧ (1 - κ k p a ξ) * F k p a + κ k p a ξ * U k p a ≤ (1 - η) * lam k p

/-- `(k, p)` is admissible with margin `η`. -/
def Adm (k : ℕ) (p η : ℝ) : Prop := ∀ a : ℝ, 0 < a → a < 1 → CondA k p η a ∨ CondB k p η a ∨ CondC k p η a

/-- The target `g(T)`. -/
def target (k : ℕ) (A T : Finset V) : ℕ :=
  if Odd (typ A T) then A.card else if typ A T + 1 < k then (univ \ A).card else 0

/-- `Σ^ℓ`: the losses of the sets with no vertex or an odd number of vertices in `B`. -/
noncomputable def loss (G : KGraph k V) (A : Finset V) (p : ℝ) : ℝ :=
  ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter (fun T => typ A T = 0 ∨ Odd (typ A T)),
    ((target k A T : ℝ) ^ p - ((G.nbhd T).card : ℝ) ^ p)

/-- `Σ^-` -/
noncomputable def deficit (G : KGraph k V) (A : Finset V) (p : ℝ) : ℝ :=
  ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter (fun T => 2 ≤ typ A T ∧ Even (typ A T)),
    max 0 ((target k A T : ℝ) ^ p - ((G.nbhd T).card : ℝ) ^ p)

/-- The crude bound. -/
def Crude : Prop :=
  ∀ (k n : ℕ) (p : ℝ), 3 ≤ k → 1 ≤ p → ∀ (G : KGraph k (Fin n)) (A : Finset (Fin n)), Setup G A →
    G.S p ≤ U k p (ratio A) * (n : ℝ) ^ ((k : ℝ) - 1 + p) + (k : ℝ) ^ 2 * (n : ℝ) ^ ((k : ℝ) - 2 + p)

/-- The two consequences of the main inequality. -/
def MainIneq : Prop :=
  ∀ (k n : ℕ) (p ξ : ℝ), 3 ≤ k → 1 ≤ p → ∀ (G : KGraph k (Fin n)) (A : Finset (Fin n)), Setup G A →
    1 / 2 < ratio A → 1 - ratio A < ξ → ξ < 2 * ratio A - 1 →
      G.S p ≤ ((1 - κ k p (ratio A) ξ) * F k p (ratio A) + κ k p (ratio A) ξ * U k p (ratio A)) * (n : ℝ) ^ ((k : ℝ) - 1 + p) +
        2 * (k : ℝ) ^ 2 * (n : ℝ) ^ ((k : ℝ) - 2 + p) ∧
      (θ k p (ratio A) ξ ≤ 1 →
        G.S p + (1 - θ k p (ratio A) ξ) * loss G A p + deficit G A p ≤
          F k p (ratio A) * (n : ℝ) ^ ((k : ℝ) - 1 + p) + 2 * (k : ℝ) ^ 2 * (n : ℝ) ^ ((k : ℝ) - 2 + p))

/-- Parts (b), (d) and (e) of the main inequality, in the form that is used for stability. -/
def MainParts : Prop :=
  ∀ (k n : ℕ) (p ξ : ℝ), 3 ≤ k → 1 ≤ p → ∀ (G : KGraph k (Fin n)) (A : Finset (Fin n)), Setup G A →
    1 / 2 < ratio A → 1 - ratio A < ξ → ξ < 2 * ratio A - 1 → θ₂ k p (ratio A) ξ ≤ 1 →
      ∃ BL Z : Finset (Fin n), BL ⊆ univ \ A ∧ Z ⊆ univ \ A ∧
        ((A.card : ℝ) ^ p * ∑ T ∈ ((univ : Finset (Fin n)).powersetCard (k - 1)).filter
            (fun T => 2 ≤ typ A T ∧ Even (typ A T) ∧ Disjoint T BL), ((G.nbhd T ∩ A).card : ℝ) ≤
          ((A.card : ℝ) - (univ \ A).card) * loss G A p) ∧
        ((BL.card : ℝ) * ((⌈ξ * n⌉₊.choose (k - 2) : ℝ) * ((A.card : ℝ) ^ p - ((1 - ξ) * n) ^ p)) ≤ loss G A p) ∧
        ((A.card.choose (k - 1) : ℝ) * Z.card * ((univ \ A).card : ℝ) ^ (p - 1) ≤ loss G A p) ∧
        ∀ e ∈ G.edges, e ⊆ univ \ A → (e ∩ Z).Nonempty

/-- Theorem 3.3 (i): all pairs with `k ≥ 4`, `p ≥ 3 (k - 1)` are admissible, with a margin. -/
def AdmHand : Prop := ∀ (k : ℕ) (p : ℝ), 4 ≤ k → 3 * ((k : ℝ) - 1) ≤ p → Adm k p (min (2 / 100) (8 / 100 / ((k : ℝ) - 1)))

/-- Theorem 3.3 (ii). -/
def AdmSmall : Prop :=
  ∀ (k : ℕ) (p : ℝ), (k = 4 ∧ 389 / 100 ≤ p) ∨ (k = 5 ∧ 511 / 100 ≤ p) ∨ (k = 6 ∧ 662 / 100 ≤ p) ∨ (k = 7 ∧ 817 / 100 ≤ p) ∨
    (k = 8 ∧ 973 / 100 ≤ p) → Adm k p (1 / 1000)

/-- The count in the proof of linear stability, for one position of `a`. -/
def CountStep : Prop :=
  ∀ (k : ℕ) (p η β : ℝ), 3 ≤ k → 1 ≤ p → 0 < η → 0 < β → ∃ (C : ℝ) (n₁ : ℕ), ∀ n ≥ n₁, ∀ (G : KGraph k (Fin n)) (A : Finset (Fin n)),
    Setup G A → CondB k p η (ratio A) → β ≤ 1 - ratio A →
      (dist G (odd k A) : ℝ) ≤
        C * (max (lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) - G.S p) 0 * (n : ℝ) ^ (1 - p) + (n : ℝ) ^ (k - 1))

/-- Linear stability. -/
def StabStep : Prop :=
  ∀ (k : ℕ) (p η : ℝ), 3 ≤ k → 1 ≤ p → 0 < η → Adm k p η → ∃ (C : ℝ) (n₁ : ℕ), ∀ n ≥ n₁, ∀ (G : KGraph k (Fin n)) (A : Finset (Fin n)),
    Setup G A → (1 - η / 2) * lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) ≤ G.S p →
      CondB k p η (ratio A) ∧ ((k - 1).factorial : ℝ) * lam k p / (2 * k) ≤ 1 - ratio A ∧
      (dist G (odd k A) : ℝ) ≤
        C * (max (lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) - G.S p) 0 * (n : ℝ) ^ (1 - p) + (n : ℝ) ^ (k - 1))

/-- The exact result for admissible pairs. -/
def ExactStep : Prop :=
  ∀ (k : ℕ) (p η : ℝ), 3 ≤ k → 2 ≤ p → 0 < η → Adm k p η →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : KGraph k (Fin n), G.Best p → ∃ A : Finset (Fin n), G = odd k A

/-! ## 4-graphs -/

/-- The hinge inequality for `D ≥ 0.722 n`. -/
def Hinge : Prop :=
  ∀ (n : ℕ) (G : KGraph 4 (Fin n)) (A : Finset (Fin n)), Setup G A → 722 / 1000 * (n : ℝ) ≤ A.card →
    ∑ T ∈ (univ : Finset (Fin n)).powersetCard 3, max 0 (((G.nbhd T).card : ℝ) - (univ \ A).card) ≤
      ((A.card.choose 2 : ℝ) * (univ \ A).card + ((univ \ A).card.choose 3 : ℝ)) * ((A.card : ℝ) - (univ \ A).card) + (n : ℝ) ^ 3

/-- The deviation of the vertices of `X` from equal contributions to `S_p`, divided by `n ^ p`. -/
noncomputable def equalErr {n : ℕ} (G : KGraph 4 (Fin n)) (p : ℝ) (X : Finset (Fin n)) : ℝ :=
  ∑ T ∈ (univ : Finset (Fin n)).powersetCard 3,
    (((T ∩ X).card : ℝ) * (((G.nbhd T).card : ℝ) / n) ^ p +
      p * (((G.nbhd T).card : ℝ) / n) ^ (p - 1) * (((G.nbhd T ∩ X).card : ℝ) / n) -
      (3 + p) * ((X.card : ℝ) / n) * (((G.nbhd T).card : ℝ) / n) ^ p)

/-- `M₁`: the number of 4-sets with one vertex in `B` that are not edges (for `A` independent). -/
def missing {n : ℕ} (G : KGraph 4 (Fin n)) (A : Finset (Fin n)) : ℝ := ∑ T ∈ A.powersetCard 3, (((univ \ A).card : ℝ) - (G.nbhd T).card)

/-- The bound on a range of exponents and of `a`, with an error term and with a gain that is needed for stability. This is what the
certificates have to prove for `1 ≤ p ≤ 3.89` and `1/2 ≤ a ≤ 0.722`. -/
def RangeBound (I J : Set ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ p ∈ I, ∀ n ≥ n₀, ∀ (G : KGraph 4 (Fin n)) (A : Finset (Fin n)), Setup G A → ratio A ∈ J →
    ∀ e : ℝ, 0 ≤ e → (∀ X : Finset (Fin n), |equalErr G p X| ≤ e * (n : ℝ) ^ 3) →
      6 * G.S p / (n : ℝ) ^ (3 + p) + c * (missing G A / (n : ℝ) ^ 4) ≤ 6 * lam 4 p + C * (e + 1 / n)

/-- All 4-graphs with independent neighbourhoods have at most `n ^ 4 / 48` edges. -/
def EdgeDensity : Prop := ∀ (n : ℕ) (G : KGraph 4 (Fin n)), G.IndepNbhds → 48 * (G.edges.card : ℝ) ≤ (n : ℝ) ^ 4

/-- The certificates for all exponents from `1` to `3.89`. -/
def RangeFour : Prop := RangeBound (Set.Icc 1 (389 / 100)) (Set.Icc (1 / 2) (722 / 1000))

/-- Equal contributions in extremal 4-graphs. -/
def EqualBest : Prop :=
  ∀ p : ℝ, 1 < p → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : KGraph 4 (Fin n), G.Best p → ∀ X : Finset (Fin n), |equalErr G p X| ≤ ε * (n : ℝ) ^ 3

/-- Nearly equal contributions in nearly extremal 4-graphs. -/
def EqualNear : Prop :=
  ∀ P : ℝ, 1 ≤ P → ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 1 ≤ p → p ≤ P → FourBoundAt p → ∀ n : ℕ, 1 ≤ n → ∀ G : KGraph 4 (Fin n), G.IndepNbhds →
    ∀ δ : ℝ, 6 * lam 4 p - 6 * G.S p / (n : ℝ) ^ (3 + p) = δ → δ ≤ 1 / 4 → ∀ X : Finset (Fin n), |equalErr G p X| ≤ C * √δ * (n : ℝ) ^ 3

/-- Stability for 4-graphs, uniformly in `p ∈ [1, P]`. -/
def StableFour : Prop :=
  ∀ P : ℝ, 1 ≤ P → ∀ ε : ℝ, 0 < ε → ∃ (δ₀ : ℝ) (n₀ : ℕ), 0 < δ₀ ∧ ∀ p : ℝ, 1 ≤ p → p ≤ P → ∀ n ≥ n₀, ∀ G : KGraph 4 (Fin n), G.IndepNbhds →
    (6 * lam 4 p - δ₀) * (n : ℝ) ^ (3 + p) ≤ 6 * G.S p →
      ∃ A : Finset (Fin n), Setup G A ∧ (dist G (odd 4 A) : ℝ) ≤ ε * (n : ℝ) ^ 4 ∧
        ∀ α : ℝ, α ∈ Set.Icc (1 / 2 : ℝ) 1 → F 4 p α = lam 4 p → |ratio A - α| ≤ ε

/-- The local comparison. -/
def LocalFour : Prop :=
  ∀ P : ℝ, 1 ≤ P → ∃ (ε c : ℝ) (n₀ : ℕ), 0 < ε ∧ 0 < c ∧ ∀ p : ℝ, 1 ≤ p → p ≤ P → ∀ n ≥ n₀, ∀ (G : KGraph 4 (Fin n)) (A : Finset (Fin n)),
    G.IndepNbhds → (∀ α : ℝ, α ∈ Set.Icc (1 / 2 : ℝ) 1 → F 4 p α = lam 4 p → |ratio A - α| ≤ ε) → (dist G (odd 4 A) : ℝ) ≤ ε * (n : ℝ) ^ 4 →
      ∃ R : Finset (Fin n), c * (n : ℝ) ^ (p - 1) * (dist G (odd 4 R) : ℝ) ≤ (odd 4 R).S p - G.S p

end Powers
