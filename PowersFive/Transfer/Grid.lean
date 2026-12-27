import PowersFive.More

/-!
# The value of `S_p` for odd 5-graphs, identities (2.1) and (2.5)
-/

namespace PowersFive.Tr

open Finset Powers

/-- (2.1), with subtraction in `ℕ`. -/
theorem S_odd_five {n : ℕ} (A : Finset (Fin n)) (p : ℝ) :
    (odd 5 A).S p = (A.card.choose 4 : ℝ) * ((n - A.card : ℕ) : ℝ) ^ p
      + ((n - A.card : ℕ) : ℝ) * A.card.choose 3 * ((A.card - 3 : ℕ) : ℝ) ^ p
      + ((n - A.card).choose 2 : ℝ) * A.card.choose 2 * ((n - A.card - 2 : ℕ) : ℝ) ^ p
      + ((n - A.card).choose 3 : ℝ) * A.card * ((A.card - 1 : ℕ) : ℝ) ^ p
      + ((n - A.card).choose 4 : ℝ) * (0 : ℝ) ^ p := by
  rw [S_odd (by norm_num) A p, card_sdiff_of_subset (subset_univ A), card_fin]
  have h1 : ¬ Odd 2 := by decide
  have h2 : Odd 3 := by decide
  have h3 : ¬ Odd 4 := by decide
  simp [sum_range_succ, oddCodeg, h1, h2, h3]

/-- (2.5) -/
theorem grid : Grid := by
  intro n A p hp1 hA hB
  have hp : 0 < p := by linarith
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show A.card ≤ n by omega)
  rw [S_odd_five, Real.zero_rpow hp.ne']
  generalize A.card = a at *
  have hb3 : 3 ≤ b := by omega
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnab : (n : ℝ) = a + b := by rw [hb]; push_cast; ring
  have e1 : n - a = b := by omega
  rw [e1, Real.rpow_add hn]
  have hd : ∀ x : ℝ, 0 ≤ x → (x / n) ^ p = x ^ p / (n : ℝ) ^ p := fun x hx => Real.div_rpow hx hn.le p
  have hnp : (0 : ℝ) < (n : ℝ) ^ p := Real.rpow_pos_of_pos hn p
  have c0 : (1 : ℝ) - a / n = b / n := by field_simp; linarith
  have ha' : (3 : ℝ) ≤ a := by exact_mod_cast hA
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb3
  have c1 : (a : ℝ) / n - 3 * (1 / n) = (a - 3 : ℝ) / n := by ring
  have c2 : (b : ℝ) / n - 2 * (1 / n) = (b - 2 : ℝ) / n := by ring
  have c3 : (a : ℝ) / n - 1 / n = (a - 1 : ℝ) / n := by ring
  unfold PowersFive.Hp
  rw [c0, c1, c2, c3, hd _ (by linarith), hd _ (by linarith), hd _ (by linarith), hd _ (by linarith)]
  rw [Nat.cast_choose_eq_descPochhammer_div, Nat.cast_choose_eq_descPochhammer_div, Nat.cast_choose_eq_descPochhammer_div,
    Nat.cast_choose_eq_descPochhammer_div, Nat.cast_choose_eq_descPochhammer_div, Nat.cast_sub hA, Nat.cast_sub (by omega : 2 ≤ b),
    Nat.cast_sub (by omega : 1 ≤ a)]
  simp [descPochhammer_succ_eval, Nat.factorial]
  field_simp
  norm_num
  ring

end PowersFive.Tr
