import PowersFive.Steps

/-!
# Weak duality with selected 4-sets: what a certificate has to satisfy

Nothing in the certificate conditions (`Mult`, `Valid`, `CertS`, `CertE`, `Cover`, `CertOn`) refers to a graph. The soundness theorem is
`Sound : ∀ n Q, CertOn n Q → RangeOn Q`.

**Setting.** `A` is a largest neighbourhood, `a = |A| / n`, `b = 1 - a`. Among all 4-sets `S` is one with the largest `kap x + y`, where
`x = |N(S) ∩ A| / n` and `y = |N(S) \ A| / n`. For this `S` write `X = x` and `Z = y`. The atoms are `A ∩ N(S)`, `A \ N(S)`, `N(S) \ A` and the
rest, with weights `atoms a X Z = (X, a - X, Z, b - Z)`. As `A` is a neighbourhood itself, `kap X + Z ≥ kap a`; so `Z = ze b`, `X = a - th Z` with
`0 ≤ ze ≤ 1`, `1 ≤ th ≤ 1 / kap`. Other half planes `k x + y ≤ h'` that hold for all 4-sets are collected in a list `H`; they come from earlier
selections with other slopes (`Cover`).

**Units.** The rows with `Lam`, `nu`, `M` and the target are divided by a number `g`: take `g = 1`, or `g = a ^ (p - 1)`.

**Points.** A 4-tuple has a type `τ` (how many entries lie in each atom) and a point `c` (how much of its neighbourhood lies in each atom),
`s = c₀ + c₁ + c₂ + c₃`.

**Multipliers** (`Mult`): `wJ` for `S_p`, `mu i` for the equal contributions of atom `i`, `nu k` for the weighted edge bound with the weights `om k`,
`Lam τ i` for the edge identities, `M τ` for the maximum over all points of type `τ`.
-/

namespace PowersFive.Dual

open Finset Powers

/-! ## Types -/

/-- The 35 types of 4-tuples, in lexicographic order. -/
def tys : List (Fin 4 → ℕ) :=
  [![0, 0, 0, 4], ![0, 0, 1, 3], ![0, 0, 2, 2], ![0, 0, 3, 1], ![0, 0, 4, 0], ![0, 1, 0, 3], ![0, 1, 1, 2], ![0, 1, 2, 1], ![0, 1, 3, 0],
    ![0, 2, 0, 2], ![0, 2, 1, 1], ![0, 2, 2, 0], ![0, 3, 0, 1], ![0, 3, 1, 0], ![0, 4, 0, 0], ![1, 0, 0, 3], ![1, 0, 1, 2], ![1, 0, 2, 1],
    ![1, 0, 3, 0], ![1, 1, 0, 2], ![1, 1, 1, 1], ![1, 1, 2, 0], ![1, 2, 0, 1], ![1, 2, 1, 0], ![1, 3, 0, 0], ![2, 0, 0, 2], ![2, 0, 1, 1],
    ![2, 0, 2, 0], ![2, 1, 0, 1], ![2, 1, 1, 0], ![2, 2, 0, 0], ![3, 0, 0, 1], ![3, 0, 1, 0], ![3, 1, 0, 0], ![4, 0, 0, 0]]

/-- The 45 types of edges that can occur, in lexicographic order: no edge lies in `A` or in `N(S)`. -/
def etys : List (Fin 4 → ℕ) :=
  [![0, 0, 0, 5], ![0, 0, 1, 4], ![0, 0, 2, 3], ![0, 0, 3, 2], ![0, 0, 4, 1], ![0, 1, 0, 4], ![0, 1, 1, 3], ![0, 1, 2, 2], ![0, 1, 3, 1],
    ![0, 1, 4, 0], ![0, 2, 0, 3], ![0, 2, 1, 2], ![0, 2, 2, 1], ![0, 2, 3, 0], ![0, 3, 0, 2], ![0, 3, 1, 1], ![0, 3, 2, 0], ![0, 4, 0, 1],
    ![0, 4, 1, 0], ![1, 0, 0, 4], ![1, 0, 1, 3], ![1, 0, 2, 2], ![1, 0, 3, 1], ![1, 1, 0, 3], ![1, 1, 1, 2], ![1, 1, 2, 1], ![1, 1, 3, 0],
    ![1, 2, 0, 2], ![1, 2, 1, 1], ![1, 2, 2, 0], ![1, 3, 0, 1], ![1, 3, 1, 0], ![2, 0, 0, 3], ![2, 0, 1, 2], ![2, 0, 2, 1], ![2, 1, 0, 2],
    ![2, 1, 1, 1], ![2, 1, 2, 0], ![2, 2, 0, 1], ![2, 2, 1, 0], ![3, 0, 0, 2], ![3, 0, 1, 1], ![3, 1, 0, 1], ![3, 1, 1, 0], ![4, 0, 0, 1]]

/-- The number of orders of a type: `4! / (τ₀! τ₁! τ₂! τ₃!)`. -/
def mult (τ : Fin 4 → ℕ) : ℕ := 24 / ((τ 0).factorial * (τ 1).factorial * (τ 2).factorial * (τ 3).factorial)

/-- Remove one entry in atom `i`. -/
def pred (ε : Fin 4 → ℕ) (i : Fin 4) : Fin 4 → ℕ := fun j => if j = i then ε j - 1 else ε j

/-- The tuples of this type lie in `A`. -/
def inA (τ : Fin 4 → ℕ) : Prop := τ 2 = 0 ∧ τ 3 = 0

/-- The tuples of this type lie in `N(S)`. -/
def inN (τ : Fin 4 → ℕ) : Prop := τ 1 = 0 ∧ τ 3 = 0

instance : DecidablePred inA := fun τ => inferInstanceAs (Decidable (τ 2 = 0 ∧ τ 3 = 0))
instance : DecidablePred inN := fun τ => inferInstanceAs (Decidable (τ 1 = 0 ∧ τ 3 = 0))

/-! ## Atoms and points -/

/-- The weights of the four atoms. -/
def atoms (a X Z : ℝ) : Fin 4 → ℝ := ![X, a - X, Z, 1 - a - Z]

/-- The polytope of the points of type `τ`. The pair `(k, h')` in `H` stands for `k x + y ≤ h'`. -/
structure Point (a kap X Z : ℝ) (H : List (ℝ × ℝ)) (τ : Fin 4 → ℕ) (c : Fin 4 → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ c i
  le : ∀ i, c i ≤ atoms a X Z i
  sum : ∑ i, c i ≤ a
  sel : kap * (c 0 + c 1) + c 2 + c 3 ≤ kap * X + Z
  extra : ∀ h ∈ H, h.1 * (c 0 + c 1) + c 2 + c 3 ≤ h.2
  inA : inA τ → c 0 = 0 ∧ c 1 = 0
  inN : inN τ → c 0 = 0 ∧ c 2 = 0

/-! ## Multipliers -/

/-- The multipliers; `N` is the number of weight functions in the weighted edge bound. -/
structure Mult (N : ℕ) where
  /-- for the sum of the powers -/
  wJ : ℝ
  /-- for the equal contributions of the four atoms -/
  mu : Fin 4 → ℝ
  /-- for the weighted edge bounds -/
  nu : Fin N → ℝ
  /-- the weights in the weighted edge bounds, constant on the atoms -/
  om : Fin N → Fin 4 → ℝ
  /-- for the edge identities -/
  Lam : (Fin 4 → ℕ) → Fin 4 → ℝ
  /-- bounds for the maxima -/
  M : (Fin 4 → ℕ) → ℝ

namespace Mult

variable {N : ℕ}

/-- The factor of `S_p` on the left side of (D). -/
noncomputable def den (D : Mult N) (p a X Z : ℝ) : ℝ := D.wJ + (4 + p) * ∑ i, D.mu i * atoms a X Z i

/-- The coefficient of `s ^ p`. -/
noncomputable def coef (D : Mult N) (τ : Fin 4 → ℕ) : ℝ := D.wJ + ∑ i, D.mu i * τ i

/-- The coefficient of `c i` from the edge identities and the weighted edge bounds. -/
noncomputable def lin (D : Mult N) (τ : Fin 4 → ℕ) (i : Fin 4) : ℝ := D.Lam τ i - ∑ k, D.nu k * (∏ j, D.om k j ^ τ j) * D.om k i

/-- `G_τ(c)`, with the true powers, divided by `g`. -/
noncomputable def val (D : Mult N) (g p : ℝ) (τ : Fin 4 → ℕ) (c : Fin 4 → ℝ) : ℝ :=
  (D.coef τ * (∑ i, c i) ^ p + p * (∑ i, c i) ^ (p - 1) * ∑ i, D.mu i * c i) / g + ∑ i, D.lin τ i * c i

/-- The right side of (D), divided by `g`. -/
noncomputable def rhs (D : Mult N) (a X Z : ℝ) : ℝ :=
  (tys.map fun τ => (mult τ : ℝ) * (∏ i, atoms a X Z i ^ τ i) * D.M τ).sum + 40 / 81 * ∑ k, D.nu k * (∑ i, D.om k i * atoms a X Z i) ^ 5

/-- The bound for the multipliers that occur in the error term. No bound is needed for `nu`, `om`, `Lam`, `M`. -/
def Bdd (D : Mult N) (K : ℝ) : Prop := |D.wJ| ≤ K ∧ ∀ i, |D.mu i| ≤ K

end Mult

/-- The term for the missing edges, for the types inside `A`. -/
noncomputable def gain (γ a : ℝ) (τ : Fin 4 → ℕ) (c : Fin 4 → ℝ) : ℝ := if inA τ then γ * (1 - a - c 2 - c 3) else 0

/-- The multipliers are valid at the point `(p, a, X, Z)`. There is no sign condition for `wJ` and `mu`, because the powers are exact. -/
structure Valid {N : ℕ} (D : Mult N) (g p a kap X Z : ℝ) (H : List (ℝ × ℝ)) (γ : ℝ) : Prop where
  nu : ∀ k, 0 ≤ D.nu k
  om : ∀ k i, 0 ≤ D.om k i
  /-- the edge identities: `= 0` for equalities, but `≥ 0` is enough -/
  edge : ∀ ε ∈ etys, 0 ≤ ∑ i, (ε i : ℝ) * D.Lam (pred ε i) i
  max : ∀ τ ∈ tys, ∀ c : Fin 4 → ℝ, Point a kap X Z H τ c → D.val g p τ c + gain γ a τ c ≤ D.M τ

/-! ## Certificates -/

/-- Type S: a certificate with slack `σ`. The target `T` is any number with `T g ≤ L(p)`. -/
def CertS (K σ p a kap X Z : ℝ) (H : List (ℝ × ℝ)) : Prop :=
  ∃ (N : ℕ) (D : Mult N) (g T : ℝ), 1 / 32 ≤ g ∧ T * g ≤ 24 * lam 5 p ∧ D.Bdd K ∧ Valid D g p a kap X Z H 0 ∧ 0 ≤ D.den p a X Z ∧
    D.rhs a X Z + σ ≤ T * D.den p a X Z

/-- Type E: a certificate without slack, but with the gain `γ` for the types inside `A` and with `den ≥ δ`. -/
def CertE (K δ γ p a kap X Z : ℝ) (H : List (ℝ × ℝ)) : Prop :=
  ∃ (N : ℕ) (D : Mult N) (g T : ℝ), 1 / 32 ≤ g ∧ T * g ≤ 24 * lam 5 p ∧ D.Bdd K ∧ Valid D g p a kap X Z H γ ∧ δ ≤ D.den p a X Z ∧
    D.rhs a X Z ≤ T * D.den p a X Z

/-- One of the two types. -/
def Cert (K σ δ γ p a kap X Z : ℝ) (H : List (ℝ × ℝ)) : Prop := CertS K σ p a kap X Z H ∨ CertE K δ γ p a kap X Z H

/-- At most `m` selections, one after the other. In each step a slope `kap` is chosen, and `S` is a 4-set with the largest `kap x + y`. For every
possible position `(X, Z)` of `S` there is a certificate with the atoms of this `S`, or the half plane `kap x + y ≤ h'` is added to `H` and a new 4-set is
selected. The half planes in `H` hold for `S` too, so they may be used as hypotheses for `(X, Z)`. -/
def Cover (K σ δ γ p a : ℝ) : ℕ → List (ℝ × ℝ) → Prop
  | 0, _ => False
  | m + 1, H => ∃ kap : ℝ, 0 < kap ∧ kap ≤ 1 ∧ ∀ ze th X Z : ℝ, 0 ≤ ze → ze ≤ 1 → 1 ≤ th → th * kap ≤ 1 → Z = ze * (1 - a) → X = a - th * Z →
      0 ≤ X → (∀ h ∈ H, h.1 * X + Z ≤ h.2) →
        Cert K σ δ γ p a kap X Z H ∨ ∃ h' : ℝ, kap * X + Z ≤ h' ∧ Cover K σ δ γ p a m ((kap, h') :: H)

/-- Certificates for all pairs in `Q`: the constants `K, σ, δ, γ` are uniform on `Q` (but may depend on `Q`), everything else may depend on
`(p, a)` and on the position of the selected 4-sets. -/
def CertOn (m : ℕ) (Q : Set (ℝ × ℝ)) : Prop :=
  ∃ K σ δ γ : ℝ, 0 < σ ∧ 0 < δ ∧ 0 < γ ∧ ∀ p a : ℝ, (p, a) ∈ Q → 1 ≤ p ∧ p ≤ 6 ∧ a ≤ 1 ∧ Cover K σ δ γ p a m []

/-- The soundness theorem. -/
def Sound : Prop := ∀ (m : ℕ) (Q : Set (ℝ × ℝ)), CertOn m Q → RangeOn Q

/-! ## One slope, two slopes -/

/-- One selection. -/
def CertOne (Q : Set (ℝ × ℝ)) : Prop :=
  ∃ K σ δ γ : ℝ, 0 < σ ∧ 0 < δ ∧ 0 < γ ∧ ∀ p a : ℝ, (p, a) ∈ Q → 1 ≤ p ∧ p ≤ 6 ∧ a ≤ 1 ∧ ∃ kap : ℝ, 0 < kap ∧ kap ≤ 1 ∧
    ∀ ze th X Z : ℝ, 0 ≤ ze → ze ≤ 1 → 1 ≤ th → th * kap ≤ 1 → Z = ze * (1 - a) → X = a - th * Z → 0 ≤ X → Cert K σ δ γ p a kap X Z []

/-- Two slopes `k₁` and `k₂`. If the first selected 4-set has `a - X ≥ d₀`, its atoms are used. Otherwise all 4-sets satisfy
`k₁ x + y ≤ k₁ a + (1 - k₁) d₀`, and a second one is selected with the slope `k₂`. -/
def CertTwo (Q : Set (ℝ × ℝ)) : Prop :=
  ∃ K σ δ γ : ℝ, 0 < σ ∧ 0 < δ ∧ 0 < γ ∧ ∀ p a : ℝ, (p, a) ∈ Q → 1 ≤ p ∧ p ≤ 6 ∧ a ≤ 1 ∧
    ∃ k₁ k₂ d₀ : ℝ, 0 < k₁ ∧ k₁ ≤ 1 ∧ 0 < k₂ ∧ k₂ ≤ 1 ∧
      (∀ ze th X Z : ℝ, 0 ≤ ze → ze ≤ 1 → 1 ≤ th → th * k₁ ≤ 1 → Z = ze * (1 - a) → X = a - th * Z → 0 ≤ X → d₀ ≤ a - X →
        Cert K σ δ γ p a k₁ X Z []) ∧
      ∀ ze th X Z : ℝ, 0 ≤ ze → ze ≤ 1 → 1 ≤ th → th * k₂ ≤ 1 → Z = ze * (1 - a) → X = a - th * Z → 0 ≤ X → k₁ * X + Z ≤ k₁ * a + (1 - k₁) * d₀ →
        Cert K σ δ γ p a k₂ X Z [(k₁, k₁ * a + (1 - k₁) * d₀)]

/-- The two special cases. -/
def Special : Prop := ∀ Q : Set (ℝ × ℝ), (CertOne Q → RangeOn Q) ∧ (CertTwo Q → RangeOn Q)

/-! ## The unit `g` and the targets -/

/-- `F_p(a) / a ^ (p - 1)`, with `r = ((1 - a) / a) ^ (p - 1)`. -/
def Ftar (a r : ℝ) : ℝ := (4 * a ^ 3 * (1 - a) + 4 * a * (1 - a) ^ 3) * a + (a ^ 4 + 6 * a ^ 2 * (1 - a) ^ 2) * ((1 - a) * r)

/-- The unit `a ^ (p - 1)` is allowed. -/
def UnitOk : Prop := ∀ p a : ℝ, 1 ≤ p → p ≤ 6 → 1 / 2 ≤ a → 1 / 32 ≤ a ^ (p - 1)

/-- The target `F_p(a)`, in units of `a ^ (p - 1)`; an upper bound for the power is not allowed here. -/
def TargetE : Prop := ∀ p a r : ℝ, 1 ≤ p → 0 < a → a ≤ 1 → r * a ^ (p - 1) ≤ (1 - a) ^ (p - 1) → Ftar a r * a ^ (p - 1) ≤ 24 * lam 5 p

/-- A target from the value of `F_p` at any point `a'`. -/
def TargetS : Prop := ∀ p a' t : ℝ, 1 ≤ p → 0 ≤ a' → a' ≤ 1 →
  t ≤ (4 * a' ^ 3 * (1 - a') + 4 * a' * (1 - a') ^ 3) * a' ^ p + (a' ^ 4 + 6 * a' ^ 2 * (1 - a') ^ 2) * (1 - a') ^ p → t ≤ 24 * lam 5 p

/-! ## A majorant `φ` in place of the powers -/

/-- `G_τ(c)` with a function `φ` in place of `s ^ p / g`, and with `s ^ (p - 1) / g ≤ 1`. -/
noncomputable def Mult.valφ {N : ℕ} (D : Mult N) (φ : ℝ → ℝ) (p : ℝ) (τ : Fin 4 → ℕ) (c : Fin 4 → ℝ) : ℝ :=
  D.coef τ * φ (∑ i, c i) + p * ∑ i, D.mu i * c i + ∑ i, D.lin τ i * c i

/-- Validity from a majorant, with `g = a ^ (p - 1)`. -/
def ValidOfMajorant : Prop :=
  ∀ (N : ℕ) (D : Mult N) (p a kap X Z γ : ℝ) (H : List (ℝ × ℝ)) (φ : ℝ → ℝ), 1 ≤ p → 0 < a → (∀ s : ℝ, 0 ≤ s → s ≤ a → s ^ p ≤ a ^ (p - 1) * φ s) →
    0 ≤ D.wJ → (∀ i, 0 ≤ D.mu i) → (∀ k, 0 ≤ D.nu k) → (∀ k i, 0 ≤ D.om k i) → (∀ ε ∈ etys, 0 ≤ ∑ i, (ε i : ℝ) * D.Lam (pred ε i) i) →
    (∀ τ ∈ tys, ∀ c : Fin 4 → ℝ, Point a kap X Z H τ c → D.valφ φ p τ c + gain γ a τ c ≤ D.M τ) → Valid D (a ^ (p - 1)) p a kap X Z H γ

/-! ## Finitely many linear functions in place of the powers, and multipliers in place of the maximum -/

/-- On `[lo, hi]` the number `s ^ p / g` is at most `al s + be`, and `s ^ (p - 1) / g` is at most `rh`. -/
structure Piece where
  lo : ℝ
  hi : ℝ
  al : ℝ
  be : ℝ
  rh : ℝ

/-- The pieces cover `[0, a]`. -/
def Covers (g p a : ℝ) (L : List Piece) : Prop :=
  ∀ s : ℝ, 0 ≤ s → s ≤ a → ∃ l ∈ L, l.lo ≤ s ∧ s ≤ l.hi ∧ s ^ p ≤ g * (l.al * s + l.be) ∧ s ^ (p - 1) ≤ g * l.rh

/-- The chord between `x` and `y`; `v` and `w` are upper bounds for `x ^ (p - 1) / g` and `y ^ (p - 1) / g`. -/
noncomputable def chord (x v y w : ℝ) : Piece where
  lo := x
  hi := y
  al := (y * w - x * v) / (y - x)
  be := x * v - (y * w - x * v) / (y - x) * x
  rh := w

/-- The chords for a list of nodes `(x, v)`. -/
noncomputable def chords : List (ℝ × ℝ) → List Piece
  | [] => []
  | [_] => []
  | q :: r :: L => chord q.1 q.2 r.1 r.2 :: chords (r :: L)

/-- The chords for increasing nodes from `0` to `a` are a valid cover; upper bounds `v` for the powers at the nodes are enough. For the nodes
`0, 1 - a, 1/2, a` and `g = a ^ (p - 1)` take the values `0`, `((1 - a) / a) ^ (p - 1)`, `(1 / (2 a)) ^ (p - 1)`, `1`. -/
def ChordsCover : Prop := ∀ (g p a v : ℝ) (L : List (ℝ × ℝ)), 0 < g → 1 ≤ p → 0 < a → L.getLast? = some (a, v) →
  List.IsChain (fun q r => q.1 < r.1) ((0, 0) :: L) → (∀ q ∈ L, q.1 ^ (p - 1) ≤ g * q.2) → Covers g p a (chords ((0, 0) :: L))

/-- `c i` can be positive for the type `τ`. -/
def free (τ : Fin 4 → ℕ) (i : Fin 4) : Prop := ¬ (inA τ ∧ (i = 0 ∨ i = 1)) ∧ ¬ (inN τ ∧ (i = 0 ∨ i = 2))

instance (τ : Fin 4 → ℕ) (i : Fin 4) : Decidable (free τ i) := inferInstanceAs (Decidable (_ ∧ _))

/-- The coefficient of `c i` on a piece. -/
noncomputable def slope {N : ℕ} (D : Mult N) (p γ : ℝ) (l : Piece) (τ : Fin 4 → ℕ) (i : Fin 4) : ℝ :=
  D.coef τ * l.al + p * l.rh * D.mu i + D.lin τ i - (if inA τ ∧ (i = 2 ∨ i = 3) then γ else 0)

/-- `k` for the atoms in `A`, `1` for the others. -/
def side (k : ℝ) (i : Fin 4) : ℝ := if i = 0 ∨ i = 1 then k else 1

/-- The maximum of `G_τ` on a piece is at most `M τ`, shown by multipliers: `x` for `s ≤ hi`, `x'` for `lo ≤ s`, `y` for the choice of `S`, `w h` for the
half planes in `H` and `z i` for `c i ≤ u i`. Often `x' = 0`, and `z i = 0` for all but one or two `i`. The use of `hi` in place of `a` is an improvement;
a piece with `lo = 0`, `hi = a`, `rh = 1` is the version without it. -/
def Dom {N : ℕ} (D : Mult N) (p a kap X Z γ : ℝ) (H : List (ℝ × ℝ)) (l : Piece) (τ : Fin 4 → ℕ) : Prop :=
  ∃ (x x' y : ℝ) (w : ℝ × ℝ → ℝ) (z : Fin 4 → ℝ), 0 ≤ x ∧ 0 ≤ x' ∧ 0 ≤ y ∧ (∀ h ∈ H, 0 ≤ w h) ∧ (∀ i, 0 ≤ z i) ∧
    (∀ i, free τ i → slope D p γ l τ i ≤ x - x' + y * side kap i + (H.map fun h => w h * side h.1 i).sum + z i) ∧
    D.coef τ * l.be + (if inA τ then γ * (1 - a) else 0) + x * l.hi - x' * l.lo + y * (kap * X + Z) + (H.map fun h => w h * h.2).sum +
      ∑ i, z i * atoms a X Z i ≤ D.M τ

/-- Validity from finitely many linear inequalities. -/
def ValidOfDom : Prop :=
  ∀ (N : ℕ) (D : Mult N) (g p a kap X Z γ : ℝ) (H : List (ℝ × ℝ)) (L : List Piece), 0 < g → 1 ≤ p → Covers g p a L → 0 ≤ D.wJ → (∀ i, 0 ≤ D.mu i) →
    (∀ k, 0 ≤ D.nu k) → (∀ k i, 0 ≤ D.om k i) → (∀ ε ∈ etys, 0 ≤ ∑ i, (ε i : ℝ) * D.Lam (pred ε i) i) →
    (∀ τ ∈ tys, ∀ l ∈ L, Dom D p a kap X Z γ H l τ) → Valid D g p a kap X Z H γ

end PowersFive.Dual
