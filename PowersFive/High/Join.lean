import PowersFive.High.Cell
import PowersFive.Easy

/-!
# Cells next to each other, and the easy regions
-/

namespace PowersFive.High

open PowersFive.Easy

/-- Two cells with a common end. -/
theorem join {P0 P1 A B D : ℕ} (h : RangeOn (cellSet P0 P1 A B)) (h' : RangeOn (cellSet P0 P1 B D)) : RangeOn (cellSet P0 P1 A D) := by
  refine (h.union h').mono fun q hq => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hq
  rcases lt_or_ge (10 ^ 6 * q.2) (B : ℝ) with g | g
  · exact Or.inl ⟨h1, h2, h3, g⟩
  · exact Or.inr ⟨h1, h2, g, h4⟩

/-- All `a`, for `100 p` in `[P0, P1]`. -/
def pStrip (P0 P1 : ℕ) : Set (ℝ × ℝ) := {q | (P0 : ℝ) ≤ 100 * q.1 ∧ 100 * q.1 ≤ P1 ∧ 0 < q.2 ∧ q.2 ≤ 1}

/-- The cells reach from the first easy region to the second one. -/
theorem strip_ok {P0 P1 A B : ℕ} (h : RangeOn (cellSet P0 P1 A B)) (h0 : 101 ≤ P0) (h1 : P1 ≤ 511) (h2 : P0 ≤ P1) (hA : A ≤ 1000 * loN.getD (P0 - 100) 0)
    (hB : 1000 * hiN.getD (P1 - 100) 1001 ≤ B) : RangeOn (pStrip P0 P1) := by
  have c0 : (101 : ℝ) ≤ P0 := by exact_mod_cast h0
  have c1 : (P1 : ℝ) ≤ 511 := by exact_mod_cast h1
  have e (P : ℕ) (hP : 100 ≤ P) : (1 : ℝ) + ((P - 100 : ℕ) : ℝ) / 100 = P / 100 := by rw [Nat.cast_sub hP]; push_cast; ring
  have hA' : (A : ℝ) ≤ 1000 * (loN.getD (P0 - 100) 0 : ℕ) := by exact_mod_cast hA
  have hB' : 1000 * ((hiN.getD (P1 - 100) 1001 : ℕ) : ℝ) ≤ B := by exact_mod_cast hB
  have v0 := (values (P0 - 100)).1
  have v1 := (values (P1 - 100)).2
  rw [e P0 (by omega)] at v0
  rw [e P1 (by omega)] at v1
  have l := loStrip (P0 / 100) (P1 / 100) (A / 10 ^ 6) (by linarith) (by linarith) (by rw [v0]; linarith)
  have r := hiStrip (P0 / 100) (P1 / 100) (B / 10 ^ 6) (by linarith) (by linarith) (by rw [v1]; linarith)
  refine ((l.union h).union r).mono fun q hq => ?_
  obtain ⟨g1, g2, g3, g4⟩ := hq
  have g1' : (P0 : ℝ) / 100 ≤ q.1 := by linarith
  have g2' : q.1 ≤ P1 / 100 := by linarith
  rcases le_total q.2 (A / 10 ^ 6) with g | g
  · exact Or.inl (Or.inl ⟨g1', g2', g3, g⟩)
  · rcases lt_or_ge (10 ^ 6 * q.2) (B : ℝ) with g' | g'
    · exact Or.inl (Or.inr ⟨g1, g2, by linarith, g'⟩)
    · exact Or.inr ⟨g1', g2', by linarith, g4⟩

/-- Two strips with a common end. -/
theorem joinP {P Q R : ℕ} (h : RangeOn (pStrip P Q)) (h' : RangeOn (pStrip Q R)) : RangeOn (pStrip P R) := by
  refine (h.union h').mono fun q hq => ?_
  obtain ⟨h1, h2, h3⟩ := hq
  rcases le_total (100 * q.1) (Q : ℝ) with g | g
  · exact Or.inl ⟨h1, g, h3⟩
  · exact Or.inr ⟨g, h2, h3⟩

end PowersFive.High
