import PowersFive.Assemble
import PowersFive.High.BandB
import PowersFive.Low
import PowersFive.Low.Band.Main

/-!
# Paper IV: the range statement for all `1 < p ≤ 5.11`

The parts are `Low.q0` (`p < 101/100`), `Low.left_part` and `R10_0` to `R70_0` (`101/100 ≤ p ≤ 11/10` away from the critical `a`), the band around the critical `a`
(`Low.Band.b10`, `Low.Band.b30`, `High.band50`, `High.band70`) and `strip110` (`p ≥ 11/10`).
-/

namespace PowersFive

open Finset Powers

theorem strip11 : RangeOn (Strip (11 / 10) (511 / 100)) := by
  have h := strip110
  norm_num at h ⊢
  exact h

/-- The band around the critical `a`: `664 ≤ 1000 a`, and `1000 a` below `674`, `677`, `680`, `683` for `1000 (p - 1)` in
`[10, 30)`, `[30, 50)`, `[50, 70)`, `[70, 101)`. -/
structure Band : Prop where
  b10 : RangeOn (Low.cset (101 / 100) 10 30 664 674)
  b30 : RangeOn (Low.cset (101 / 100) 30 50 664 677)
  b50 : RangeOn (Low.cset (101 / 100) 50 70 664 680)
  b70 : RangeOn (Low.cset (101 / 100) 70 101 664 683)

theorem strip_all (h : Band) {P₀ : ℝ} (hP : 1 < P₀) : RangeOn (Strip P₀ (511 / 100)) := by
  have h0 : (1 : ℝ) < 101 / 100 := by norm_num
  have j1 := (Low.joinA h.b10 (Low.R10_0.range h0))
  have j2 := (Low.joinA h.b30 (Low.R30_0.range h0))
  have j3 := (Low.joinA h.b50 (Low.R50_0.range h0))
  have j4 := (Low.joinA h.b70 (Low.R70_0.range h0))
  have r1 := Low.hi_part 3 j1 (by decide) (by decide) (by decide)
  have r2 := Low.hi_part 5 j2 (by decide) (by decide) (by decide)
  have r3 := Low.hi_part 7 j3 (by decide) (by decide) (by decide)
  have r4 := Low.hi_part 11 j4 (by decide) (by decide) (by decide)
  refine (((Low.q0 hP).union Low.left_part).union (((r1.union r2).union (r3.union r4)).union strip11)).mono fun q hq => ?_
  obtain ⟨g1, g2, g3, g4⟩ := hq
  rcases lt_or_ge q.1 (101 / 100) with a | a
  · exact Or.inl (Or.inl ⟨g1, by push_cast; linarith, by push_cast; linarith, g3, g4⟩)
  rcases le_total (11 / 10) q.1 with b | b
  · exact Or.inr (Or.inr ⟨b, g2, g3, g4⟩)
  rcases lt_or_ge q.2 (83 / 125) with c | c
  · exact Or.inl (Or.inr ⟨a, b, g3, c⟩)
  refine Or.inr (Or.inl ?_)
  rcases lt_or_ge (1000 * (q.1 - 1)) 30 with d | d
  · exact Or.inl (Or.inl ⟨a, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, g4⟩)
  rcases lt_or_ge (1000 * (q.1 - 1)) 50 with e | e
  · exact Or.inl (Or.inr ⟨a, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, g4⟩)
  rcases lt_or_ge (1000 * (q.1 - 1)) 70 with f | f
  · exact Or.inr (Or.inl ⟨a, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, g4⟩)
  · exact Or.inr (Or.inr ⟨a, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, g4⟩)

theorem band : Band := ⟨Low.Band.b10, Low.Band.b30, High.band50, High.band70⟩

/-- **The range statement for `P₀ ≤ p ≤ 511/100` and all `a`, for every `P₀ > 1`.** -/
theorem rangeFive {P₀ : ℝ} (hP : 1 < P₀) : RangeOn (Strip P₀ (511 / 100)) := strip_all band hP

theorem lowStrips : LowStrips := fun P₀ hP _ => (rangeFive hP).mono fun q hq => ⟨hq.1, by linarith [hq.2.1], hq.2.2⟩

theorem highStrip' : HighStrip := (rangeFive (P₀ := 79 / 50) (by norm_num)).mono fun _ hq => hq

end PowersFive
