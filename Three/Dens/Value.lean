import Three.Dens.Sums
import Three.Dens.PsdData
import Three.Dens.Chk0
import Three.Dens.Chk1
import Three.Dens.Chk2
import Three.Dens.Chk3
import Three.Dens.Chk4
import Three.Dens.Chk5

/-!
# The real values behind the natural numbers of the certificate

`phiR` is `β i j k + Q₁-entry + Q₂-entry` for one ordering of six vertices, and `phiP` encodes `D * phiR`.  The checks `chk0, …, chk5`
give the inequality of the certificate for every class (`class_bound`), and `psd1`, `psd2` say that the two matrices are positive
semidefinite.
-/

namespace Three.Dens
open Finset

/-- The entry `(r, c)` of the table `T` with side length `s`, as a real number. -/
noncomputable def QR (T s r c : ℕ) : ℝ := (look T s r c : ℝ) - OFF

/-- `D (β i j k + Q₁-entry + Q₂-entry)` for one ordering of six vertices, as a real number. -/
noncomputable def phiR {ι : Type*} (β : ι → ι → ι → ℕ) (i j k l p q : ι) : ℝ :=
  D * (β i j k : ℝ) + QR T1 16 (c1 β i j k l) (c1 β i j p q)
    + if c1 β i j k l = 3 then QR T2 64 (c2 β i j k l p) (c2 β i j k l q) else 0

theorem phiP_spec {ι : Type*} (β : ι → ι → ι → ℕ) (i j k l p q : ι) :
    phiR β i j k l p q = (phiP β i j k l p q : ℝ) - 2 * OFF := by
  have hP : phiP β i j k l p q = D * β i j k + (look T1 16 (c1 β i j k l) (c1 β i j p q)
      + cond (Nat.beq (c1 β i j k l) 3) (look T2 64 (c2 β i j k l p) (c2 β i j k l q)) OFF) := rfl
  rw [hP]
  unfold phiR QR
  by_cases hc : c1 β i j k l = 3
  · rw [show Nat.beq (c1 β i j k l) 3 = true from Nat.beq_eq.symm ▸ hc, Bool.cond_true, ite_eq_left hc]
    push_cast; ring
  · rw [show Nat.beq (c1 β i j k l) 3 = false from nbeq.symm ▸ hc, Bool.cond_false, ite_eq_right hc]
    push_cast; ring

theorem chk_all : ∀ r < 426, goodK r = true := by
  intro r hr
  rcases Nat.lt_or_ge r 71 with h | h
  · exact allFrom_spec chk0 r (by omega) (by omega)
  rcases Nat.lt_or_ge r 142 with h | h
  · exact allFrom_spec chk1 r (by omega) (by omega)
  rcases Nat.lt_or_ge r 213 with h | h
  · exact allFrom_spec chk2 r (by omega) (by omega)
  rcases Nat.lt_or_ge r 284 with h | h
  · exact allFrom_spec chk3 r (by omega) (by omega)
  rcases Nat.lt_or_ge r 355 with h | h
  · exact allFrom_spec chk4 r (by omega) (by omega)
  · exact allFrom_spec chk5 r (by omega) (by omega)

/-- The inequality of the certificate, summed over the `720` orderings, for the `r`-th class. -/
theorem class_bound {r : ℕ} (hr : r < 426) :
    ∑ t ∈ P6, phiR (fun i j k : Fin 6 => bit (rep6 r) i j k) (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) ≤ 320 * D := by
  have ht : tot (phiP (bit (rep6 r))) = ∑ t ∈ P6,
      phiP (fun i j k : Fin 6 => bit (rep6 r) i j k) (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) := tot_eq' _
  have hg := chk_all r hr
  rw [goodK, Nat.ble_eq, ht] at hg
  have hg' := (Nat.cast_le (α := ℝ)).2 hg
  simp only [Nat.add_eq, Nat.mul_eq] at hg'
  push_cast at hg'
  simp only [phiP_spec, Finset.sum_sub_distrib, sum_P6_const, nsmul_eq_mul]
  push_cast
  linarith

/-! ### Positive semidefiniteness -/

/-- Row `r` of a column table, as a real number. -/
noncomputable def colR (M r : ℕ) : ℝ := (colE M r : ℝ) - 1048576

theorem psd_core {ι : Type*} (s : Finset ι) (y : ι → ℝ) (code : ι → ℕ) : ∀ cols : List (ℕ × ℕ),
    0 ≤ ∑ a ∈ s, ∑ b ∈ s, y a * y b * ((psdP cols (code a) (code b) : ℝ) - psdN cols (code a) (code b))
  | [] => by simp [psdP, psdN]
  | (w, M) :: rest => by
    have ih := psd_core s y code rest
    have key : ∀ a b, y a * y b * ((psdP ((w, M) :: rest) (code a) (code b) : ℝ) - psdN ((w, M) :: rest) (code a) (code b))
        = w * ((y a * colR M (code a)) * (y b * colR M (code b)))
          + y a * y b * ((psdP rest (code a) (code b) : ℝ) - psdN rest (code a) (code b)) := by
      intro a b
      simp only [psdP, psdN, Nat.add_eq, Nat.mul_eq, colR]
      push_cast; ring
    have hsq : ∑ a ∈ s, ∑ b ∈ s, (w : ℝ) * ((y a * colR M (code a)) * (y b * colR M (code b)))
        = w * (∑ a ∈ s, y a * colR M (code a)) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    simp only [key, Finset.sum_add_distrib, hsq]
    positivity

theorem psd_sum {ι : Type*} {cols : List (ℕ × ℕ)} {T U : ℕ}
    (hok : allFrom (fun r => allFrom (fun c => psdChk cols T U r c) 0 U) 0 U = true)
    (s : Finset ι) (y : ι → ℝ) (code : ι → ℕ) (hcode : ∀ a, code a < U) :
    0 ≤ ∑ a ∈ s, ∑ b ∈ s, y a * y b * QR T U (code a) (code b) := by
  have key : ∀ a b, QR T U (code a) (code b) = (psdP cols (code a) (code b) : ℝ) - psdN cols (code a) (code b) := by
    intro a b
    have h1 := allFrom_spec hok (code a) (Nat.zero_le _) (by have := hcode a; omega)
    have h2 := allFrom_spec h1 (code b) (Nat.zero_le _) (by have := hcode b; omega)
    rw [psdChk, Nat.beq_eq] at h2
    have h3 := congrArg (Nat.cast (R := ℝ)) h2
    simp only [Nat.add_eq] at h3
    push_cast at h3
    unfold QR; linarith
  simp only [key]
  exact psd_core s y code cols

theorem c1_lt {ι : Type*} {β : ι → ι → ι → ℕ} (hβ : ∀ i j k, β i j k ≤ 1) (i j x y : ι) : c1 β i j x y < 16 := by
  have h : c1 β i j x y = β i j x + (2 * β i j y + (4 * β i x y + 8 * β j x y)) := rfl
  have := hβ i j x; have := hβ i j y; have := hβ i x y; have := hβ j x y
  omega

theorem c2_lt {ι : Type*} {β : ι → ι → ι → ℕ} (hβ : ∀ i j k, β i j k ≤ 1) (i j k l x : ι) : c2 β i j k l x < 64 := by
  have h : c2 β i j k l x = β i j x + (2 * β i k x + (4 * β j k x + (8 * β i l x + (16 * β j l x + 32 * β k l x)))) := rfl
  have := hβ i j x; have := hβ i k x; have := hβ j k x; have := hβ i l x; have := hβ j l x; have := hβ k l x
  omega

end Three.Dens
