import PowersFive.Low.Cell
import PowersFive.Easy
import PowersFive.Glue

/-!
# Cells next to each other, and the easy regions
-/

namespace PowersFive.Low

open PowersFive.Easy

/-- Two cells with a common end in `a`. -/
theorem joinA {P₀ : ℝ} {q0 q1 a b c : ℕ} (h : RangeOn (cset P₀ q0 q1 a b)) (h' : RangeOn (cset P₀ q0 q1 b c)) : RangeOn (cset P₀ q0 q1 a c) := by
  refine (h.union h').mono fun x hx => ?_
  obtain ⟨h0, h1, h2, h3, h4⟩ := hx
  rcases lt_or_ge (1000 * x.2) (b : ℝ) with g | g
  · exact Or.inl ⟨h0, h1, h2, h3, g⟩
  · exact Or.inr ⟨h0, h1, h2, g, h4⟩

/-- Two cells with a common end in `q`. -/
theorem joinQ {P₀ : ℝ} {q0 q1 q2 a b : ℕ} (h : RangeOn (cset P₀ q0 q1 a b)) (h' : RangeOn (cset P₀ q1 q2 a b)) : RangeOn (cset P₀ q0 q2 a b) := by
  refine (h.union h').mono fun x hx => ?_
  obtain ⟨h0, h1, h2, h3, h4⟩ := hx
  rcases lt_or_ge (1000 * (x.1 - 1)) (q1 : ℝ) with g | g
  · exact Or.inl ⟨h0, h1, g, h3, h4⟩
  · exact Or.inr ⟨h0, g, h2, h3, h4⟩

/-- A smaller cell. -/
theorem cset_mono {P₀ : ℝ} {q0 q1 q0' q1' a b a' b' : ℕ} (h : RangeOn (cset P₀ q0 q1 a b)) (h0 : q0 ≤ q0') (h1 : q1' ≤ q1) (h2 : a ≤ a') (h3 : b' ≤ b) :
    RangeOn (cset P₀ q0' q1' a' b') := by
  refine h.mono fun x hx => ?_
  obtain ⟨g0, g1, g2, g3, g4⟩ := hx
  exact ⟨g0, (Nat.cast_le.2 h0).trans g1, g2.trans_le (Nat.cast_le.2 h1), (Nat.cast_le.2 h2).trans g3, g4.trans_le (Nat.cast_le.2 h3)⟩

/-- All `a`, for `q0 ≤ 1000 (p - 1) < q1` and `P₀ ≤ p`. -/
def qStrip (P₀ : ℝ) (q0 q1 : ℕ) : Set (ℝ × ℝ) := {x | P₀ ≤ x.1 ∧ (q0 : ℝ) ≤ 1000 * (x.1 - 1) ∧ 1000 * (x.1 - 1) < q1 ∧ 0 < x.2 ∧ x.2 ≤ 1}

/-- The cells reach from the first easy region to the second one; `i0`, `i1` are the nodes of the table around `q0`, `q1`. -/
theorem qstrip_ok {P₀ : ℝ} {q0 q1 A B : ℕ} (i0 i1 : ℕ) (h : RangeOn (cset P₀ q0 q1 A B)) (hP : 1 < P₀) (h0 : 10 * i0 ≤ q0) (h1 : q1 ≤ 10 * i1) (hi : i1 ≤ 411)
    (hi0 : i0 ≤ 411) (hA : A ≤ loN.getD i0 0) (hB : hiN.getD i1 1001 ≤ B) : RangeOn (qStrip P₀ q0 q1) := by
  have c0 : (10 : ℝ) * i0 ≤ q0 := by exact_mod_cast h0
  have c1 : (q1 : ℝ) ≤ 10 * i1 := by exact_mod_cast h1
  have c2 : (i1 : ℝ) ≤ 411 := by exact_mod_cast hi
  have c3 : (i0 : ℝ) ≤ 411 := by exact_mod_cast hi0
  have hA' : (A : ℝ) ≤ (loN.getD i0 0 : ℕ) := by exact_mod_cast hA
  have hB' : ((hiN.getD i1 1001 : ℕ) : ℝ) ≤ B := by exact_mod_cast hB
  have v0 := (values i0).1
  have v1 := (values i1).2
  have i0' : (0 : ℝ) ≤ i0 := Nat.cast_nonneg _
  rcases le_total P₀ (511 / 100) with hP' | hP'
  · have m : loA (1 + i0 / 100) ≤ loA (max P₀ (1 + i0 / 100)) := mono.1 ⟨by linarith, by linarith⟩ ⟨le_max_of_le_left hP.le, max_le hP' (by linarith)⟩ (le_max_right _ _)
    have l := loStrip (max P₀ (1 + i0 / 100)) (1 + i1 / 100) (A / 1000) (lt_max_of_lt_left hP) (by linarith) (by rw [v0] at m; linarith)
    have r := hiStrip P₀ (1 + i1 / 100) (B / 1000) hP.le (by linarith) (by rw [v1]; linarith)
    refine ((l.union h).union r).mono fun x hx => ?_
    obtain ⟨g0, g1, g2, g3, g4⟩ := hx
    rcases le_total x.2 (A / 1000) with g | g
    · exact Or.inl (Or.inl ⟨max_le g0 (by linarith), by linarith, g3, g⟩)
    · rcases lt_or_ge (1000 * x.2) (B : ℝ) with g' | g'
      · exact Or.inl (Or.inr ⟨g0, g1, g2, by linarith, g'⟩)
      · exact Or.inr ⟨g0, by linarith, by linarith, g4⟩
  · refine h.mono fun x hx => ?_
    obtain ⟨g0, g1, g2, g3, g4⟩ := hx
    exact absurd g0 (by linarith)

/-- Two strips with a common end. -/
theorem joinS {P₀ : ℝ} {q0 q1 q2 : ℕ} (h : RangeOn (qStrip P₀ q0 q1)) (h' : RangeOn (qStrip P₀ q1 q2)) : RangeOn (qStrip P₀ q0 q2) := by
  refine (h.union h').mono fun x hx => ?_
  obtain ⟨h0, h1, h2, h3⟩ := hx
  rcases lt_or_ge (1000 * (x.1 - 1)) (q1 : ℝ) with g | g
  · exact Or.inl ⟨h0, h1, g, h3⟩
  · exact Or.inr ⟨h0, g, h2, h3⟩

end PowersFive.Low
