import PowersFive.Low.Check
import PowersFive.Low.EForm

/-!
# The loop over the types

What the accumulated numbers of `loop` are: sums over the types `τ` of 4-tuples and the atoms `i`, with the digit position of `succ τ i`.
-/

namespace PowersFive.Low

open Finset PowersFive.Dual Turan5.Checker

/-- Index of a type of 5-tuples. -/
def idx (ε : Fin 4 → ℕ) : ℕ := fty.idxOf ε

/-- The constant data of a list of types. -/
def TxOf : List (Fin 4 → ℕ) → Tx
  | [] => .nil
  | τ :: l => .cons (mult τ) (τ 0) (τ 1) (τ 2) (τ 3) (1920 * idx (succ τ 0)) (1920 * idx (succ τ 1)) (1920 * idx (succ τ 2)) (1920 * idx (succ τ 3)) (TxOf l)

/-- The four classes of types. -/
def tyG : List (Fin 4 → ℕ) := tys.filter fun τ => ¬ inA τ ∧ ¬ inN τ
def tyA : List (Fin 4 → ℕ) := tys.filter fun τ => inA τ ∧ ¬ inN τ
def tyN : List (Fin 4 → ℕ) := tys.filter fun τ => ¬ inA τ ∧ inN τ
def tyU : List (Fin 4 → ℕ) := tys.filter fun τ => inA τ ∧ inN τ

theorem txG_eq : txG = TxOf tyG := by decide +kernel
theorem txA_eq : txA = TxOf tyA := by decide +kernel
theorem txN_eq : txN = TxOf tyN := by decide +kernel
theorem txU_eq : txU = TxOf tyU := by decide +kernel

/-- The multipliers of one type. -/
structure Row (R : Type*) where
  (x wc y v0 v1 v2 v3 v4 : R)

/-- The packed or unpacked data for the linear bounds, in any semiring. -/
structure Bds (R : Type*) where
  (m0 m1 m2 m3 A1 B1 A2 B2 A3 B3 A4 B4 k kc nA nB : R)

section
variable {R : Type*} [CommSemiring R]

/-- Coefficient of `c i` in the bounds for the powers; `C`, `P` are the bounds for `s ^ (p - 1)` and `p s ^ (p - 1)`. -/
def gU (b : Bds R) (C P : R) (r : Row R) : Fin 4 → R :=
  ![r.v0 * C + r.v1 * b.A1 + r.v2 * b.A2 + r.v3 * b.A3 + r.v4 * b.A4 + P * b.m0, r.v0 * C + r.v1 * b.A1 + r.v2 * b.A2 + r.v3 * b.A3 + r.v4 * b.A4 + P * b.m1,
    r.v0 * C + r.v1 * b.B1 + r.v2 * b.B2 + r.v3 * b.B3 + r.v4 * b.B4 + P * b.m2, r.v0 * C + r.v1 * b.B1 + r.v2 * b.B2 + r.v3 * b.B3 + r.v4 * b.B4 + P * b.m3]

/-- Coefficient of `c i` in the constraints. -/
def gN (b : Bds R) (r : Row R) : Fin 4 → R :=
  ![r.x * 1000 + r.wc * b.kc + r.y * b.k, r.x * 1000 + r.wc * b.kc + r.y * b.k, (r.x + r.wc + r.y) * 1000, (r.x + r.wc + r.y) * 1000]

/-- Coefficient of `u i` in the right sides of the constraints. -/
def gR (b : Bds R) (r : Row R) : Fin 4 → R :=
  ![r.x * 1000000 + r.wc * b.nA + r.y * (b.k * 1000), r.x * 1000000 + r.wc * b.nA, r.wc * b.nB + r.y * 1000000, r.wc * b.nB]

/-- The sum of all multipliers. -/
def Row.tot (r r' : Row ℕ) : ℕ := r.x + r.wc + r.y + (r.v0 + r.v1 + (r.v2 + r.v3)) + (r.v4 + (r'.x + r'.wc + r'.y + (r'.v0 + r'.v1 + (r'.v2 + r'.v3)) + r'.v4))

/-- The values for `θ = 0` and `θ = 1` in one row. -/
def Row.pr (r r' : Row ℕ) : Row ℕ :=
  ⟨Low.pr r.x r'.x, Low.pr r.wc r'.wc, Low.pr r.y r'.y, Low.pr r.v0 r'.v0, Low.pr r.v1 r'.v1, Low.pr r.v2 r'.v2, Low.pr r.v3 r'.v3, Low.pr r.v4 r'.v4⟩

end

/-- The multipliers of the powers. -/
structure Wm where
  (w m0 m1 m2 m3 : ℕ)

/-- The multipliers for `(w + Σ mu i τ i) s ^ p` are large enough. -/
def RowOk (M : Wm) (τ : Fin 4 → ℕ) (r : Row ℕ) : Prop := M.w + (M.m0 * τ 0 + M.m1 * τ 1 + (M.m2 * τ 2 + M.m3 * τ 3)) ≤ r.v0 + r.v1 + (r.v2 + r.v3) + r.v4

/-- The sum over the atoms with the digit positions. -/
def sh (τ : Fin 4 → ℕ) (g : Fin 4 → ℕ) : ℕ := mult τ * ∑ i, g i * 2 ^ (1920 * idx (succ τ i))

theorem shl (x n : ℕ) : Nat.shiftLeft x n = x * 2 ^ n := Nat.shiftLeft_eq x n

/-- The loop with bundled arguments. -/
noncomputable def lp (M M' : Wm) (b : Bds ℕ) (C P : ℕ) (l : List (Fin 4 → ℕ)) : Rw → Rw → ℕ → ℕ → ℕ → ℕ → (Rw → Rw → ℕ → ℕ → ℕ → ℕ → Bool) → Bool :=
  loop M.w M.m0 M.m1 M.m2 M.m3 M'.w M'.m0 M'.m1 M'.m2 M'.m3 b.m0 b.m1 b.m2 b.m3 C P b.A1 b.B1 b.A2 b.B2 b.A3 b.B3 b.A4 b.B4 b.k b.kc b.nA b.nB (TxOf l)

theorem lp_nil (M M' : Wm) (b : Bds ℕ) (C P : ℕ) (r s : Rw) (U N R tot : ℕ) (K : Rw → Rw → ℕ → ℕ → ℕ → ℕ → Bool) :
    lp M M' b C P [] r s U N R tot K = K r s U N R tot := rfl

theorem lp_cons_nil (M M' : Wm) (b : Bds ℕ) (C P : ℕ) (τ : Fin 4 → ℕ) (l : List (Fin 4 → ℕ)) (s : Rw) (U N R tot : ℕ) (K : Rw → Rw → ℕ → ℕ → ℕ → ℕ → Bool) :
    lp M M' b C P (τ :: l) .nil s U N R tot K = false := rfl

theorem lp_cons_nil' (M M' : Wm) (b : Bds ℕ) (C P : ℕ) (τ : Fin 4 → ℕ) (l : List (Fin 4 → ℕ)) (x wc y v0 v1 v2 v3 v4 : ℕ) (r : Rw) (U N R tot : ℕ)
    (K : Rw → Rw → ℕ → ℕ → ℕ → ℕ → Bool) : lp M M' b C P (τ :: l) (.cons x wc y v0 v1 v2 v3 v4 r) .nil U N R tot K = false := rfl

theorem bool_and {a b : Bool} (h : and a b = true) : a = true ∧ b = true := by simpa using h

theorem lp_cons (M M' : Wm) (b : Bds ℕ) (C P : ℕ) (τ : Fin 4 → ℕ) (l : List (Fin 4 → ℕ)) (x wc y v0 v1 v2 v3 v4 : ℕ) (r : Rw)
    (x' wc' y' v0' v1' v2' v3' v4' : ℕ) (s : Rw) (U N R tot : ℕ) (K : Rw → Rw → ℕ → ℕ → ℕ → ℕ → Bool)
    (h : lp M M' b C P (τ :: l) (.cons x wc y v0 v1 v2 v3 v4 r) (.cons x' wc' y' v0' v1' v2' v3' v4' s) U N R tot K = true) :
    (RowOk M τ ⟨x, wc, y, v0, v1, v2, v3, v4⟩ ∧ RowOk M' τ ⟨x', wc', y', v0', v1', v2', v3', v4'⟩) ∧
    lp M M' b C P l r s (U + sh τ (gU b C P (Row.pr ⟨x, wc, y, v0, v1, v2, v3, v4⟩ ⟨x', wc', y', v0', v1', v2', v3', v4'⟩)))
      (N + sh τ (gN b (Row.pr ⟨x, wc, y, v0, v1, v2, v3, v4⟩ ⟨x', wc', y', v0', v1', v2', v3', v4'⟩)))
      (R + sh τ (gR b (Row.pr ⟨x, wc, y, v0, v1, v2, v3, v4⟩ ⟨x', wc', y', v0', v1', v2', v3', v4'⟩)))
      (tot + Row.tot ⟨x, wc, y, v0, v1, v2, v3, v4⟩ ⟨x', wc', y', v0', v1', v2', v3', v4'⟩) K = true := by
  unfold lp loop at h ⊢
  simp only [TxOf] at h
  rcases hb : and (rowOk M.w M.m0 M.m1 M.m2 M.m3 (τ 0) (τ 1) (τ 2) (τ 3) v0 v1 v2 v3 v4) (rowOk M'.w M'.m0 M'.m1 M'.m2 M'.m3 (τ 0) (τ 1) (τ 2) (τ 3) v0' v1' v2' v3' v4')
    with _ | _
  · rw [hb] at h; exact absurd h Bool.false_ne_true
  · rw [hb] at h
    obtain ⟨h1, h2⟩ := bool_and hb
    refine ⟨⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩, ?_⟩
    simp only [force_eq, Nat.add_eq, Nat.mul_eq, shl] at h ⊢
    simp only [sh, Fin.sum_univ_four, gU, gN, gR, Row.tot, Row.pr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact h

/-- What the loop computes. The multipliers of the types in `l` are the first entries of the two lists. -/
theorem lp_sound (M M' : Wm) (b : Bds ℕ) (C P : ℕ) (K : Rw → Rw → ℕ → ℕ → ℕ → ℕ → Bool) : ∀ (l : List (Fin 4 → ℕ)), l.Nodup → ∀ (r s : Rw) (U N R tot : ℕ),
    lp M M' b C P l r s U N R tot K = true →
    ∃ (f : (Fin 4 → ℕ) → Row ℕ × Row ℕ) (r' s' : Rw), (∀ τ ∈ l, RowOk M τ (f τ).1 ∧ RowOk M' τ (f τ).2) ∧
      K r' s' (U + (l.map fun τ => sh τ (gU b C P (Row.pr (f τ).1 (f τ).2))).sum) (N + (l.map fun τ => sh τ (gN b (Row.pr (f τ).1 (f τ).2))).sum)
        (R + (l.map fun τ => sh τ (gR b (Row.pr (f τ).1 (f τ).2))).sum) (tot + (l.map fun τ => Row.tot (f τ).1 (f τ).2).sum) = true := by
  intro l
  induction l with
  | nil =>
    intro _ r s U N R tot h
    exact ⟨fun _ => (⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩), r, s, by simp, by rw [lp_nil] at h; simpa using h⟩
  | cons τ l ih =>
    intro hl r s U N R tot h
    obtain ⟨hτ, hl'⟩ := List.nodup_cons.1 hl
    cases r with
    | nil => rw [lp_cons_nil] at h; exact absurd h Bool.false_ne_true
    | cons x wc y v0 v1 v2 v3 v4 r =>
      cases s with
      | nil => rw [lp_cons_nil'] at h; exact absurd h Bool.false_ne_true
      | cons x' wc' y' v0' v1' v2' v3' v4' s =>
        obtain ⟨h1, h2⟩ := lp_cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
        obtain ⟨f, r', s', h3, h4⟩ := ih hl' _ _ _ _ _ _ h2
        obtain ⟨ρ, hρ⟩ : ∃ ρ : Row ℕ × Row ℕ, ρ = (⟨x, wc, y, v0, v1, v2, v3, v4⟩, ⟨x', wc', y', v0', v1', v2', v3', v4'⟩) := ⟨_, rfl⟩
        have hf : ∀ τ' ∈ l, Function.update f τ ρ τ' = f τ' := fun τ' h' =>
          Function.update_of_ne (show τ' ≠ τ from fun e => hτ (by rw [← e]; exact h')) _ _
        refine ⟨Function.update f τ ρ, r', s', fun τ' h' => ?_, ?_⟩
        · rcases List.mem_cons.1 h' with rfl | h'
          · rw [Function.update_self, hρ]; exact h1
          · rw [hf τ' h']; exact h3 τ' h'
        · have e : ∀ {M : Type} [AddCommMonoid M] (g : (Fin 4 → ℕ) → Row ℕ × Row ℕ → M), ((τ :: l).map fun τ' => g τ' (Function.update f τ ρ τ')).sum =
              g τ ρ + (l.map fun τ' => g τ' (f τ')).sum := fun g => by
            rw [List.map_cons, List.sum_cons, Function.update_self]
            congr 2
            exact List.map_congr_left fun τ' h' => by rw [hf τ' h']
          rw [e fun τ' ρ => sh τ' (gU b C P (Row.pr ρ.1 ρ.2)), e fun τ' ρ => sh τ' (gN b (Row.pr ρ.1 ρ.2)), e fun τ' ρ => sh τ' (gR b (Row.pr ρ.1 ρ.2)),
            e fun _ ρ => Row.tot ρ.1 ρ.2, ← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc, hρ]
          exact h4

end PowersFive.Low
