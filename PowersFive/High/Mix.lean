import PowersFive.High.Two
import PowersFive.High.Join
import PowersFive.Low.Cell

/-!
# Cells of part Low inside the strips

`PowersFive.Low.range_one` and `range_two` give `RangeOn (cset P₀ q0 q1 a0 a1)`, type S on boxes that are wide in the exponent. `cset_join` joins two such cells,
`of_cset` restricts one to a set `cellSet P0 P1 A B`, so that both kinds of cells can be joined with `join` and `strip_ok`.
-/

namespace PowersFive.High

open PowersFive.Low

theorem cset_join {P : ℝ} {q0 q1 a b c : ℕ} (h : RangeOn (cset P q0 q1 a b)) (h' : RangeOn (cset P q0 q1 b c)) : RangeOn (cset P q0 q1 a c) := by
  refine (h.union h').mono fun q hq => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := hq
  rcases lt_or_ge (1000 * q.2) (b : ℝ) with g | g
  · exact Or.inl ⟨h1, h2, h3, h4, g⟩
  · exact Or.inr ⟨h1, h2, h3, g, h5⟩

theorem of_cset {P : ℝ} {q0 q1 a b : ℕ} (h : RangeOn (cset P q0 q1 a b)) {P0 P1 A B : ℕ} (hP : P ≤ P0 / 100)
    (hc : Nat.ble (q0 + 1000) (10 * P0) && Nat.blt (10 * P1) (q1 + 1000) && Nat.ble (1000 * a) A && Nat.ble B (1000 * b) = true) : RangeOn (cellSet P0 P1 A B) := by
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
  have c1 : ((q0 : ℝ) + 1000) ≤ 10 * P0 := by exact_mod_cast Nat.le_of_ble_eq_true c1
  have c2 : (10 * P1 : ℝ) < q1 + 1000 := by exact_mod_cast (by simpa [Nat.blt_eq] using c2 : 10 * P1 < q1 + 1000)
  have c3 : (1000 * a : ℝ) ≤ A := by exact_mod_cast Nat.le_of_ble_eq_true c3
  have c4 : (B : ℝ) ≤ 1000 * b := by exact_mod_cast Nat.le_of_ble_eq_true c4
  refine h.mono fun q hq => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hq
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

end PowersFive.High
