import Turan5.Projection
import Turan5.Pats

/-!
# The range `0.52 ≤ a ≤ 0.655`: statements (Sections 3.4 to 3.11 of the paper)

The propositions of this file are proved separately; `stepMiddle_of` derives `StepMiddle` from them.
-/

namespace Turan5

open Finset Checker

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `d = μ(A \ I)` and `y = μ(I \ A)`. -/
def dOf (μ : V → ℝ) (A I : Finset V) : ℝ := wt μ (A \ I)
def yOf (μ : V → ℝ) (A I : Finset V) : ℝ := wt μ (I \ A)

/-- A supporting pair: the line `y = κ d + (1 - κ) r` lies above the points of all independent sets and contains the points of
`I₀` (with `d ≤ b / 4`) and of `I₁` (with `d ≥ b / 4`); see (3.6) and (3.7) of the paper. -/
structure SuppPair (G : FiveGraph V) (μ : V → ℝ) (A : Finset V) (κ r : ℝ) (I₀ I₁ : Finset V) : Prop where
  indep₀ : G.Indep I₀
  indep₁ : G.Indep I₁
  κ_pos : 0 < κ
  κ_le : κ ≤ 1
  r_nonneg : 0 ≤ r
  r_le : r ≤ dOf μ A I₀
  r_eq : κ = 1 → r = 0
  line : ∀ I, G.Indep I → yOf μ A I ≤ κ * dOf μ A I + (1 - κ) * r
  on₀ : yOf μ A I₀ = κ * dOf μ A I₀ + (1 - κ) * r
  on₁ : yOf μ A I₁ = κ * dOf μ A I₁ + (1 - κ) * r
  left : dOf μ A I₀ ≤ (1 - wt μ A) / 4
  right : (1 - wt μ A) / 4 ≤ dOf μ A I₁
  zero : r = 0 → I₀ = A

/-- Lemma 3.5. -/
def PairExists : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : FiveGraph V) (μ : V → ℝ) (A : Finset V) (η : ℝ),
    Near G μ η → η ≤ 1 / 10 ^ 12 → G.MaxIndep μ A → ∃ κ r I₀ I₁, SuppPair G μ A κ r I₀ I₁

/-- Lemma 3.14 (first part; the second part `d₀ > 0.03 a` follows). -/
def LeftWitness : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : FiveGraph V) (μ : V → ℝ) (A I₀ I₁ : Finset V) (κ r e η : ℝ),
    Near G μ η → η ≤ 1 / 10 ^ 12 → G.MaxIndep μ A → SuppPair G μ A κ r I₀ I₁ →
    64 / 100 ≤ wt μ A → wt μ A ≤ 655 / 1000 → 0 ≤ e → e ≤ 4 / 100 → κ * (wt μ A - e) + (1 - κ) * r = 1 - wt μ A →
    0 < r → r ≤ 5 / 1000 → 3 / 100 * wt μ A < dOf μ A I₀

/-- The vectors of a list, divided by `D`. -/
noncomputable def vecs (D : ℕ) : L → Set (Fin 4 → ℝ)
  | .nil => ∅
  | .cons a b c d l => insert ![(a : ℝ) / D, (b : ℝ) / D, (c : ℝ) / D, (d : ℝ) / D] (vecs D l)

/-- The left sides of the three rows. -/
noncomputable def rowα (R : Rows) : Fin 3 → Fin 4 → ℝ :=
  ![![1, 1, 1, 1], ![(R.kp : ℝ) / KK, (R.kp : ℝ) / KK, 1, 1], ![(R.km : ℝ) / KK, (R.km : ℝ) / KK, 1, 1]]

/-- The right sides of the three rows. -/
noncomputable def rowβ (R : Rows) : Fin 3 → Fin 4 → ℝ :=
  ![![1, 1, 0, 0],
    ![((R.kp : ℝ) + R.h2) / KK, ((R.kp : ℝ) + R.h2) / KK, (R.h2 : ℝ) / KK, (R.h2 : ℝ) / KK],
    ![((R.h3 : ℝ) - R.z) / KK, ((R.h3 : ℝ) - R.z) / KK, 1 + ((R.h3 : ℝ) - R.z) / KK, 1 + ((R.h3 : ℝ) - R.z) / KK]]

/-- Soundness of the kernel computation: a passed test gives multipliers for which the sum of the two dual bounds is
smaller than `80 / 81 * (1 - 1 / 10 ^ 8)` on the convex hulls. -/
def TestSound : Prop :=
  ∀ (R : Rows) (d : Data) (l₀ l₁ : L), test pats R d l₀ l₁ = true → okData d = true →
    ∃ (ω : Fin 2 → Fin 4 → ℝ) (ξ : Fin 2 → Fin 3 → (Fin 4 → Fin 4) → ℝ) (π : ℕ → ℝ),
      (∀ s i, |ω s i| ≤ 100) ∧ (∀ s ρ γ, 0 ≤ ξ s ρ γ) ∧ (∀ s ρ γ (σ : Equiv.Perm (Fin 4)), ξ s ρ (γ ∘ σ) = ξ s ρ γ) ∧
      ∀ u₀ ∈ convexHull ℝ (vecs KK l₀), ∀ u₁ ∈ convexHull ℝ (vecs (1024 * KK) l₁),
        formVal (dualCoef (rowα R) (rowβ R) (ω 0) (ξ 0) π 1) u₀ +
          formVal (dualCoef (rowα R) (rowβ R) (ω 1) (ξ 1) π (-1)) u₁ < 80 / 81 * (1 - 1 / 10 ^ 8)

/-- The parameters `(a, z, r, f)` lie in the box. -/
def InBox (b : Box) (a z r f : ℝ) : Prop :=
  ((b.al : ℝ) / S ≤ a ∧ a ≤ (b.ah : ℝ) / S) ∧ ((b.zl : ℝ) / S ≤ z ∧ z ≤ (b.zh : ℝ) / S) ∧
    ((b.rl : ℝ) / S ≤ r ∧ r ≤ (b.rh : ℝ) / S) ∧ ((b.fl : ℝ) / 1024 ≤ f ∧ f ≤ (b.fh : ℝ) / 1024)

/-- The boxes that occur: this is what the proofs of the geometric lemmas may assume. -/
def BoxOK (b : Box) : Prop :=
  52 * S ≤ 100 * b.al ∧ b.al ≤ b.ah ∧ 1000 * b.ah ≤ 655 * S ∧ b.zl ≤ b.zh ∧ b.rl ≤ b.rh ∧ 100 * b.rh ≤ 12 * S ∧
    b.fl ≤ b.fh ∧ b.fh ≤ 1024

instance (b : Box) : Decidable (BoxOK b) := by unfold BoxOK; infer_instance

/-- Lemma 3.15 for one final box: no supporting pair with a high intercept has its parameters in the box. -/
def HighSound : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : FiveGraph V) (μ : V → ℝ) (A I₀ I₁ : Finset V) (κ r e f η : ℝ)
    (st : Bool) (b : Box) (d : Data),
    Near G μ η → η ≤ 1 / 10 ^ 12 → G.MaxIndep μ A → SuppPair G μ A κ r I₀ I₁ →
    0 ≤ e → κ * (wt μ A - e) + (1 - κ) * r = 1 - wt μ A →
    dOf μ A I₁ = (1 - f) * ((1 - wt μ A) / 4) + f * (wt μ A - e) → 0 ≤ f → f ≤ 1 →
    BoxOK b → InBox b (wt μ A) e r f → (st = true → 0 < r) →
    leafH pats st b d = true → okData d = true → False

/-- Lemma 3.13 for one final box: no supporting pair with a low intercept has its parameters in the box. -/
def LowSound : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : FiveGraph V) (μ : V → ℝ) (A I₀ I₁ : Finset V) (κ r ζ f η : ℝ)
    (b : Box) (d : Data),
    Near G μ η → η ≤ 1 / 10 ^ 12 → G.MaxIndep μ A → SuppPair G μ A κ r I₀ I₁ →
    0 ≤ ζ → κ * wt μ A + (1 - κ) * r = 1 - wt μ A - ζ →
    dOf μ A I₁ = (1 - f) * ((1 - wt μ A) / 4) + f * wt μ A → 0 ≤ f → f ≤ 1 →
    BoxOK b → 1000 * b.zh ≤ 244 * S → InBox b (wt μ A) ζ r f →
    leafL pats b d = true → okData d = true → False

/-- The certificates for a high intercept cover all parameters. -/
def HighCovered : Prop :=
  ∀ a e r f : ℝ, 52 / 100 ≤ a → a ≤ 655 / 1000 → 0 ≤ e → e ≤ 2 * a - 1 → 0 ≤ r → r ≤ 12 / 100 → 0 ≤ f → f ≤ 1 →
    ∃ (st : Bool) (b : Box) (d : Data), BoxOK b ∧ InBox b a e r f ∧ (st = true → 0 < r) ∧
      leafH pats st b d = true ∧ okData d = true

/-- The certificates for a low intercept cover all parameters. -/
def LowCovered : Prop :=
  ∀ a ζ r f : ℝ, 52 / 100 ≤ a → a ≤ 655 / 1000 → 0 ≤ ζ → ζ ≤ 244 / 1000 → 0 ≤ r → r ≤ 12 / 100 → 0 ≤ f → f ≤ 1 →
    ∃ (b : Box) (d : Data), BoxOK b ∧ 1000 * b.zh ≤ 244 * S ∧ InBox b a ζ r f ∧ leafL pats b d = true ∧ okData d = true

/-- The two cases of Section 3.4: every supporting pair has parameters in the root boxes. -/
def IntoRoot : Prop :=
  PairExists → HighSound → LowSound → HighCovered → LowCovered → StepMiddle

end Turan5
