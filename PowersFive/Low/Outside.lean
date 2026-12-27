import PowersFive.Low.Join
import PowersFive.Low.R10_0
import PowersFive.Low.R30_0
import PowersFive.Low.R50_0
import PowersFive.Low.R70_0
import PowersFive.Low.L10_0
import PowersFive.Low.L10_1
import PowersFive.Low.L10_2
import PowersFive.Low.L10_3
import PowersFive.Low.L30_0
import PowersFive.Low.L30_1
import PowersFive.Low.L30_2
import PowersFive.Low.L60_0
import PowersFive.Low.L60_1
import PowersFive.Low.L60_2

/-!
# `101/100 ≤ p ≤ 11/10` outside of the band around the critical `a`
-/

namespace PowersFive.Low

open PowersFive.Easy

/-- Small `a`: the first easy region and the cells up to `B / 1000`. -/
theorem lo_part {A B : ℕ} (h : RangeOn (cset (101 / 100) 10 101 A B)) (hA : A ≤ 529) :
    RangeOn {x : ℝ × ℝ | 101 / 100 ≤ x.1 ∧ x.1 ≤ 11 / 10 ∧ 0 < x.2 ∧ 1000 * x.2 < B} := by
  have hA' : (A : ℝ) ≤ 529 := by exact_mod_cast hA
  have v := (values 1).1
  have l := loStrip (1 + (1 : ℕ) / 100) (11 / 10) (A / 1000) (by norm_num) (by norm_num) (by rw [v]; have : loN.getD 1 0 = 529 := rfl; rw [this]; push_cast; linarith)
  refine (l.union h).mono fun x hx => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hx
  rcases le_total x.2 (A / 1000) with g | g
  · exact Or.inl ⟨by push_cast; linarith, h2, h3, g⟩
  · exact Or.inr ⟨h1, by push_cast; linarith, by push_cast; linarith, by linarith, h4⟩

/-- Large `a`: the cells from `A / 1000` on and the second easy region. -/
theorem hi_part {q0 q1 A B : ℕ} (i : ℕ) (h : RangeOn (cset (101 / 100) q0 q1 A B)) (h1 : q1 ≤ 10 * i) (hi : i ≤ 411) (hB : hiN.getD i 1001 ≤ B) :
    RangeOn {x : ℝ × ℝ | 101 / 100 ≤ x.1 ∧ (q0 : ℝ) ≤ 1000 * (x.1 - 1) ∧ 1000 * (x.1 - 1) < q1 ∧ (A : ℝ) ≤ 1000 * x.2 ∧ x.2 ≤ 1} := by
  have c1 : (q1 : ℝ) ≤ 10 * i := by exact_mod_cast h1
  have c2 : (i : ℝ) ≤ 411 := by exact_mod_cast hi
  have hB' : ((hiN.getD i 1001 : ℕ) : ℝ) ≤ B := by exact_mod_cast hB
  have r := hiStrip (101 / 100) (1 + i / 100) (B / 1000) (by norm_num) (by linarith) (by rw [(values i).2]; linarith)
  refine (h.union r).mono fun x hx => ?_
  obtain ⟨g0, g1, g2, g3, g4⟩ := hx
  rcases lt_or_ge (1000 * x.2) (B : ℝ) with g | g
  · exact Or.inl ⟨g0, g1, g2, g3, g⟩
  · exact Or.inr ⟨g0, by linarith, by linarith, g4⟩

/-- Everything to the right of the line `2/3 + 3/20 (p - 1) + 3/500`. -/
theorem right_part : RangeOn {x : ℝ × ℝ | 101 / 100 ≤ x.1 ∧ x.1 ≤ 11 / 10 ∧ 2 / 3 + 3 / 20 * (x.1 - 1) + 3 / 500 ≤ x.2 ∧ x.2 ≤ 1} := by
  have h : (1 : ℝ) < 101 / 100 := by norm_num
  have h1 := hi_part 3 (R10_0.range h) (by decide) (by decide) (by decide)
  have h2 := hi_part 5 (R30_0.range h) (by decide) (by decide) (by decide)
  have h3 := hi_part 7 (R50_0.range h) (by decide) (by decide) (by decide)
  have h4 := hi_part 11 (R70_0.range h) (by decide) (by decide) (by decide)
  refine ((h1.union h2).union (h3.union h4)).mono fun x hx => ?_
  obtain ⟨g1, g2, g3, g4⟩ := hx
  rcases lt_or_ge (1000 * (x.1 - 1)) 30 with a | a
  · exact Or.inl (Or.inl ⟨g1, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, g4⟩)
  rcases lt_or_ge (1000 * (x.1 - 1)) 50 with b | b
  · exact Or.inl (Or.inr ⟨g1, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, g4⟩)
  rcases lt_or_ge (1000 * (x.1 - 1)) 70 with c | c
  · exact Or.inr (Or.inl ⟨g1, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, g4⟩)
  · exact Or.inr (Or.inr ⟨g1, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, g4⟩)

/-- Everything to the left of `83/125 = 664/1000`. -/
theorem left_part : RangeOn {x : ℝ × ℝ | 101 / 100 ≤ x.1 ∧ x.1 ≤ 11 / 10 ∧ 0 < x.2 ∧ x.2 < 83 / 125} := by
  have h : (1 : ℝ) < 101 / 100 := by norm_num
  have h1 := joinA (joinA (joinA (L10_0.range h) (L10_1.range h)) (L10_2.range h)) (L10_3.range h)
  have h2 := joinA (joinA (L30_0.range h) (L30_1.range h)) (L30_2.range h)
  have h3 := joinA (joinA (L60_0.range h) (L60_1.range h)) (L60_2.range h)
  refine (lo_part (joinQ (joinQ h1 h2) h3) le_rfl).mono fun x hx => ?_
  obtain ⟨g1, g2, g3, g4⟩ := hx
  exact ⟨g1, g2, g3, by push_cast; linarith⟩

/-- **All `p` in `[101/100, 11/10]` outside of the band `83/125 ≤ a ≤ 2/3 + 3/20 (p - 1) + 3/500`.** -/
theorem outside : RangeOn {x : ℝ × ℝ | 101 / 100 ≤ x.1 ∧ x.1 ≤ 11 / 10 ∧ 0 < x.2 ∧ x.2 ≤ 1 ∧ (x.2 < 83 / 125 ∨ 2 / 3 + 3 / 20 * (x.1 - 1) + 3 / 500 ≤ x.2)} := by
  refine (left_part.union right_part).mono fun x hx => ?_
  obtain ⟨g1, g2, g3, g4, g5 | g5⟩ := hx
  · exact Or.inl ⟨g1, g2, g3, g5⟩
  · exact Or.inr ⟨g1, g2, g5, g4⟩

end PowersFive.Low
