import Turan5.Stable

/-!
# Lemma 4.8: the optimal split, and the limit of `120 exOddMax n / n ^ 5`
-/

namespace Turan5

open Finset

theorem two_mul_choose_two (m : ℕ) : (2 : ℤ) * m.choose 2 = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right]
    push_cast
    linarith

theorem six_mul_choose_three (m : ℕ) : (6 : ℤ) * m.choose 3 = m * (m - 1) * (m - 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ' m 2]
    push_cast
    linarith [two_mul_choose_two m]

theorem mul_choose_four (m : ℕ) : (24 : ℤ) * m.choose 4 = m * (m - 1) * (m - 2) * (m - 3) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ' m 3]
    push_cast
    linarith [six_mul_choose_three m]

/-- `24 exOdd (m + r) m` as a polynomial. -/
def oddPoly {R : Type*} [CommRing R] (m r : R) : R :=
  m * (m - 1) * (m - 2) * (m - 3) * r + 2 * (m * (m - 1)) * (r * (r - 1) * (r - 2))

theorem exOdd_add (m r : ℕ) : (24 : ℤ) * exOdd (m + r) m = oddPoly (m : ℤ) r := by
  have h : exOdd (m + r) m = m.choose 4 * r + m.choose 2 * r.choose 3 := by
    unfold exOdd; rw [Nat.add_sub_cancel_left]
  rw [h]
  push_cast
  unfold oddPoly
  rw [← mul_choose_four, ← six_mul_choose_three, ← two_mul_choose_two]
  ring

/-- (4.8): the change of the number of edges if one vertex is moved to `A`. -/
theorem oddPoly_diff (d q : ℤ) :
    oddPoly (d + 2 * q + 2 + 1) (q + 1) - oddPoly (d + 2 * q + 2) (q + 2) =
      (d + 2 * q + 2) * (6 * q ^ 2 - d * ((d + q - 2) ^ 2 + q ^ 2 - 10 * q - 9)) := by
  unfold oddPoly; ring

theorem lam_pos {d q : ℤ} (hn : 45 ≤ d + 3 * q + 4) (hd : d ≤ 3) :
    0 < 6 * q ^ 2 - d * ((d + q - 2) ^ 2 + q ^ 2 - 10 * q - 9) := by
  rcases le_or_gt d 0 with h | h
  · have hq : 14 ≤ q := by omega
    have hR : 0 ≤ (d + q - 2) ^ 2 + q ^ 2 - 10 * q - 9 := by nlinarith [sq_nonneg (d + q - 2)]
    nlinarith [mul_nonneg (neg_nonneg.2 h) hR]
  · have hq : 13 ≤ q := by omega
    interval_cases d <;> nlinarith

theorem lam_neg {d q : ℤ} (hn : 45 ≤ d + 3 * q + 4) (hq1 : -1 ≤ q) (hd : 4 ≤ d) :
    6 * q ^ 2 - d * ((d + q - 2) ^ 2 + q ^ 2 - 10 * q - 9) < 0 := by
  rcases le_or_gt d 5 with h | h
  · have hq : 12 ≤ q := by omega
    have hq' : d = 4 → 13 ≤ q := by omega
    interval_cases d
    · have := hq' rfl
      nlinarith
    · nlinarith
  · have h6 : 6 ≤ d := h
    have hR : 2 * q ^ 2 - 2 * q + 7 ≤ (d + q - 2) ^ 2 + q ^ 2 - 10 * q - 9 := by
      nlinarith [mul_nonneg (sub_nonneg.2 h6) (by linarith : (0 : ℤ) ≤ d + 2 * q + 2)]
    have hR0 : 0 < 2 * q ^ 2 - 2 * q + 7 := by nlinarith [sq_nonneg (q - 1), sq_nonneg q]
    have := mul_le_mul h6 hR hR0.le (by linarith)
    nlinarith [sq_nonneg (q - 1)]

theorem exOdd_step {n m : ℕ} (hmn : m + 1 ≤ n) :
    (24 : ℤ) * exOdd n (m + 1) - 24 * exOdd n m =
      m * (6 * ((n : ℤ) - m - 2) ^ 2 - (3 * m - 2 * n + 2) *
        ((3 * m - 2 * n + 2 + ((n : ℤ) - m - 2) - 2) ^ 2 + ((n : ℤ) - m - 2) ^ 2 -
          10 * ((n : ℤ) - m - 2) - 9)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have h1 := exOdd_add (m + 1) r
  have h2 := exOdd_add m (r + 1)
  rw [show m + (r + 1) = m + 1 + r by omega] at h2
  rw [h1, h2]
  unfold oddPoly
  push_cast
  ring

theorem exOdd_lt_succ {n m : ℕ} (hn : 45 ≤ n) (hm : 1 ≤ m) (h : 3 * m ≤ 2 * n + 1) :
    exOdd n m < exOdd n (m + 1) := by
  have hs := exOdd_step (n := n) (m := m) (by omega)
  have hl := lam_pos (d := 3 * m - 2 * n + 2) (q := (n : ℤ) - m - 2) (by omega) (by omega)
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have := mul_pos hm' hl
  have h3 : (exOdd n m : ℤ) < exOdd n (m + 1) := by linarith
  exact_mod_cast h3

theorem exOdd_succ_lt {n m : ℕ} (hn : 45 ≤ n) (hmn : m + 1 ≤ n) (h : 2 * n + 2 ≤ 3 * m) :
    exOdd n (m + 1) < exOdd n m := by
  have hs := exOdd_step (n := n) (m := m) hmn
  have hl := lam_neg (d := 3 * m - 2 * n + 2) (q := (n : ℤ) - m - 2) (by omega) (by omega) (by omega)
  have hm' : (0 : ℤ) < m := by omega
  have := mul_neg_of_pos_of_neg hm' hl
  have h3 : (exOdd n (m + 1) : ℤ) < exOdd n m := by linarith
  exact_mod_cast h3

/-- `(2 n + 4) / 3` is the only maximum. -/
theorem exOdd_lt_opt {n m : ℕ} (hn : 45 ≤ n) (hmn : m ≤ n) (hne : m ≠ (2 * n + 4) / 3) :
    exOdd n m < exOdd n ((2 * n + 4) / 3) := by
  have up : ∀ k, 1 ≤ m → m + (k + 1) ≤ (2 * n + 4) / 3 → exOdd n m < exOdd n (m + (k + 1)) := by
    intro k hm
    induction k with
    | zero => intro h; exact exOdd_lt_succ hn hm (by omega)
    | succ k ih =>
      intro h
      exact (ih (by omega)).trans (exOdd_lt_succ (m := m + (k + 1)) hn (by omega) (by omega))
  have down : ∀ k, (2 * n + 4) / 3 + (k + 1) ≤ n →
      exOdd n ((2 * n + 4) / 3 + (k + 1)) < exOdd n ((2 * n + 4) / 3) := by
    intro k
    induction k with
    | zero => intro h; exact exOdd_succ_lt hn h (by omega)
    | succ k ih =>
      intro h
      exact (exOdd_succ_lt (m := (2 * n + 4) / 3 + (k + 1)) hn h (by omega)).trans (ih (by omega))
  rcases lt_or_gt_of_ne hne with h | h
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 : exOdd n 0 = 0 := by simp [exOdd]
      rw [h0]
      unfold exOdd
      have h1 : 0 < ((2 * n + 4) / 3).choose 4 := Nat.choose_pos (by omega)
      have h2 : 0 < n - (2 * n + 4) / 3 := by omega
      positivity
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
      rw [hk]
      exact up k hm (by omega)
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
    rw [hk]
    exact down k (by omega)

theorem exOdd_le_max {n m : ℕ} (h : m ≤ n) : exOdd n m ≤ exOddMax n :=
  Finset.le_sup (f := exOdd n) (mem_range.2 (by omega))

theorem exOddMax_eq {n : ℕ} (hn : 45 ≤ n) : exOddMax n = exOdd n ((2 * n + 4) / 3) := by
  refine le_antisymm (Finset.sup_le fun m hm => ?_) (exOdd_le_max (by omega))
  rcases eq_or_ne m ((2 * n + 4) / 3) with h | h
  · rw [h]
  · exact (exOdd_lt_opt hn (by have := mem_range.1 hm; omega) h).le

/-- Lemma 4.8. -/
theorem optimalSplit' : OptimalSplit := by
  intro n hn m hm
  rw [exOddMax_eq hn]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  by_contra hne
  exact (exOdd_lt_opt hn hm hne).ne h

/-! ### The limit -/

theorem exOddMax_eq_poly {n : ℕ} (hn : 45 ≤ n) : ∃ s : ℝ, (s = 0 ∨ s = 1 ∨ s = 2) ∧
    (24 : ℝ) * exOddMax n = oddPoly ((2 * n + 4 - s) / 3 : ℝ) ((n - 4 + s) / 3) := by
  have hle : (2 * n + 4) / 3 ≤ n := by omega
  have h := exOdd_add ((2 * n + 4) / 3) (n - (2 * n + 4) / 3)
  rw [Nat.add_sub_cancel' hle, ← exOddMax_eq hn] at h
  have h' : (24 : ℝ) * exOddMax n =
      oddPoly (((2 * n + 4) / 3 : ℕ) : ℝ) ((n - (2 * n + 4) / 3 : ℕ) : ℝ) := by
    have := congrArg (Int.cast : ℤ → ℝ) h
    unfold oddPoly at this ⊢
    push_cast at this ⊢
    exact this
  have hm : (3 : ℝ) * ((2 * n + 4) / 3 : ℕ) + ((2 * n + 4) % 3 : ℕ) = 2 * n + 4 := by
    exact_mod_cast Nat.div_add_mod (2 * n + 4) 3
  have hr : (((2 * n + 4) / 3 : ℕ) : ℝ) + ((n - (2 * n + 4) / 3 : ℕ) : ℝ) = n := by
    exact_mod_cast Nat.add_sub_cancel' hle
  have h2 : (2 * n + 4) % 3 = 0 ∨ (2 * n + 4) % 3 = 1 ∨ (2 * n + 4) % 3 = 2 := by omega
  refine ⟨((2 * n + 4) % 3 : ℕ), by exact_mod_cast h2, ?_⟩
  rw [h']
  congr 1 <;> linarith

/-- `120 exOddMax n = 40 / 81 n ^ 5 + O(n ^ 4)`. -/
theorem abs_exOddMax_sub_le {n : ℕ} (hn : 45 ≤ n) :
    |120 * (exOddMax n : ℝ) - 40 / 81 * (n : ℝ) ^ 5| ≤ 100 * (n : ℝ) ^ 4 := by
  obtain ⟨s, hs, h⟩ := exOddMax_eq_poly hn
  have hn' : (45 : ℝ) ≤ n := by exact_mod_cast hn
  have e : 120 * (exOddMax n : ℝ) = 5 * oddPoly ((2 * n + 4 - s) / 3 : ℝ) ((n - 4 + s) / 3) := by
    rw [← h]; ring
  rw [e]
  unfold oddPoly
  obtain ⟨y, hy⟩ : ∃ y : ℝ, (n : ℝ) = 45 + y := ⟨n - 45, by ring⟩
  have hy0 : 0 ≤ y := by linarith
  rw [hy, abs_le]
  rcases hs with rfl | rfl | rfl <;> constructor <;> rw [← sub_nonneg] <;> ring_nf <;> positivity

theorem tendsto_exOddMax :
    Filter.Tendsto (fun n : ℕ => 120 * (exOddMax n : ℝ) / (n : ℝ) ^ 5) Filter.atTop (nhds (40 / 81)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h0 : Filter.Tendsto (fun n : ℕ => (100 : ℝ) / n) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 100
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_ h0
  filter_upwards [Filter.eventually_ge_atTop 45] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h := abs_exOddMax_sub_le hn
  rw [Real.dist_eq]
  have e : 120 * (exOddMax n : ℝ) / (n : ℝ) ^ 5 - 40 / 81 =
      (120 * (exOddMax n : ℝ) - 40 / 81 * (n : ℝ) ^ 5) / (n : ℝ) ^ 5 := by
    field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 5), div_le_div_iff₀ (by positivity) hn']
  calc _ ≤ 100 * (n : ℝ) ^ 4 * n := mul_le_mul_of_nonneg_right h hn'.le
    _ = _ := by ring

end Turan5
