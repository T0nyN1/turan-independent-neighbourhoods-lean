import Powers.Sizes.Rule

/-!
# The best sizes for `p = 2`

For `d = 2 m - n` the paper's expansion gives `24 (P_n(m₁) - P_n(m₂)) = (n - 3) (d₁² - d₂²) (n² + 6 n - 8 - 2 (d₁² + d₂²))`.
All `m` are compared directly with `h_n`, so the table of the paper (values of `|g(r)|` for the two neighbours of the zero) is not needed.
-/

namespace Powers.Sz

open Finset

/-- The odd 4-graph does not change if the two parts are exchanged. -/
lemma odd_compl {n : ℕ} (A : Finset (Fin n)) : odd 4 (univ \ A) = odd 4 A := by
  ext e
  simp only [odd, mem_filter, mem_powersetCard]
  refine and_congr_right fun he => ?_
  have h1 : (e \ (univ \ A)).card + (e \ A).card = 4 := by
    rw [← he.2, ← card_sdiff_add_card_inter e A, add_comm]
    congr 2
    ext x
    simp
  have h2 : (e \ (univ \ A)).card = 4 - (e \ A).card := by omega
  have h3 : (e \ A).card ≤ 4 := by omega
  rw [h2]
  generalize (e \ A).card = j at h3 ⊢
  interval_cases j <;> decide

lemma S_two {n : ℕ} (A : Finset (Fin n)) : (odd 4 A).S 2 = Pn n A.card := by
  rw [S_odd_four]
  unfold Pn
  simp only [Real.rpow_two]
  push_cast
  ring

lemma Pn_cast (a b : ℕ) : (24 * Pn (a + b) a : ℝ) =
    12 * b * (a * (a - 1)) * (a - 2) ^ 2 + 4 * (b * (b - 1) * (b - 2)) * a ^ 2 + 4 * (a * (a - 1) * (a - 2)) * b ^ 2 +
      12 * a * (b * (b - 1)) * (b - 2) ^ 2 := by
  have key : ∀ c : ℕ, (c : ℝ) * (c - 1) * ((c - 2 : ℕ) : ℝ) ^ 2 = c * (c - 1) * ((c : ℝ) - 2) ^ 2 := by
    intro c
    rcases lt_or_ge c 2 with h | h
    · have : c = 0 ∨ c = 1 := by omega
      rcases this with rfl | rfl <;> simp
    · push_cast [Nat.cast_sub h]; ring
  have ka := key a
  have kb := key b
  unfold Pn
  simp only [Nat.add_sub_cancel_left]
  push_cast
  rw [cast_choose_three, cast_choose_three, Nat.cast_choose_two, Nat.cast_choose_two]
  linear_combination (12 * (b : ℝ)) * ka + (12 * (a : ℝ)) * kb

lemma Pn_diff {n m₁ m₂ : ℕ} (h1 : m₁ ≤ n) (h2 : m₂ ≤ n) : 24 * ((Pn n m₁ : ℤ) - Pn n m₂) =
    (n - 3) * ((2 * m₁ - n) ^ 2 - (2 * m₂ - n) ^ 2) * (n ^ 2 + 6 * n - 8 - 2 * ((2 * m₁ - n) ^ 2 + (2 * m₂ - n) ^ 2)) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h2
  have e1 := Pn_cast m₁ b
  have e2 := Pn_cast m₂ d
  rw [← hd] at e2
  have hd' : (d : ℝ) = m₁ + b - m₂ := by
    have : ((m₁ + b : ℕ) : ℝ) = ((m₂ + d : ℕ) : ℝ) := by rw [hd]
    push_cast at this
    linarith
  rw [hd'] at e2
  have : (24 : ℝ) * ((Pn (m₁ + b) m₁ : ℝ) - Pn (m₁ + b) m₂) = (((m₁ + b : ℕ) : ℝ) - 3) *
      ((2 * m₁ - ((m₁ + b : ℕ) : ℝ)) ^ 2 - (2 * m₂ - ((m₁ + b : ℕ) : ℝ)) ^ 2) *
        (((m₁ + b : ℕ) : ℝ) ^ 2 + 6 * ((m₁ + b : ℕ) : ℝ) - 8 -
          2 * ((2 * m₁ - ((m₁ + b : ℕ) : ℝ)) ^ 2 + (2 * m₂ - ((m₁ + b : ℕ) : ℝ)) ^ 2)) := by
    push_cast
    linear_combination e1 - e2
  exact_mod_cast this

lemma Pn_symm {n m : ℕ} (hm : m ≤ n) : Pn n (n - m) = Pn n m := by
  have h := Pn_diff (Nat.sub_le n m) hm
  have e : (2 * ((n - m : ℕ) : ℤ) - n) ^ 2 - (2 * m - n) ^ 2 = 0 := by push_cast [Nat.cast_sub hm]; ring
  rw [e, mul_zero, zero_mul] at h
  omega

/-- `2 h_n - n` lies on the right side of the vertex, and `2 h_n - n - 2` on the left side. -/
lemma hn_spec {n : ℕ} (hn9 : 9 ≤ n) : n ≤ 2 * hn n ∧ hn n ≤ n ∧
    2 * ((2 * (hn n : ℤ) - n) ^ 2 + (2 * (hn n : ℤ) - n - 2) ^ 2) < n ^ 2 + 6 * n - 8 ∧
    (n : ℤ) ^ 2 + 6 * n - 8 < 2 * ((2 * (hn n : ℤ) - n) ^ 2 + (2 * (hn n : ℤ) - n + 2) ^ 2) ∧ 2 ≤ 2 * (hn n : ℤ) - n := by
  unfold hn
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 4 ∧ n = 4 * j + r := ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
  have hj : 2 ≤ j := by omega
  interval_cases r
  · have e : (if 4 ∣ 4 * j + 0 then 3 * (4 * j + 0) / 4 + 1 else (3 * (4 * j + 0) + 3) / 4) = 3 * j + 1 := by
      rw [ite_eq_left (by omega)]; omega
    have hj' : (3 : ℤ) ≤ j := by omega
    rw [e]
    push_cast
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩ <;> nlinarith
  · have e : (if 4 ∣ 4 * j + 1 then 3 * (4 * j + 1) / 4 + 1 else (3 * (4 * j + 1) + 3) / 4) = 3 * j + 1 := by
      rw [ite_eq_right (by omega)]; omega
    have hj' : (2 : ℤ) ≤ j := by omega
    rw [e]
    push_cast
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩ <;> nlinarith
  · have e : (if 4 ∣ 4 * j + 2 then 3 * (4 * j + 2) / 4 + 1 else (3 * (4 * j + 2) + 3) / 4) = 3 * j + 2 := by
      rw [ite_eq_right (by omega)]; omega
    have hj' : (2 : ℤ) ≤ j := by omega
    rw [e]
    push_cast
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩ <;> nlinarith
  · have e : (if 4 ∣ 4 * j + 3 then 3 * (4 * j + 3) / 4 + 1 else (3 * (4 * j + 3) + 3) / 4) = 3 * j + 3 := by
      rw [ite_eq_right (by omega)]; omega
    have hj' : (2 : ℤ) ≤ j := by omega
    rw [e]
    push_cast
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩ <;> nlinarith

lemma sign_aux {x y N : ℤ} (h2 : 2 ≤ x) (h3 : 2 * (x ^ 2 + (x - 2) ^ 2) < N) (h4 : N < 2 * (x ^ 2 + (x + 2) ^ 2)) (hy : 0 ≤ y)
    (h : y ≤ x - 2 ∨ x + 2 ≤ y) : 0 < (x ^ 2 - y ^ 2) * (N - 2 * (x ^ 2 + y ^ 2)) := by
  rcases h with h | h
  · have h5 : y ^ 2 ≤ (x - 2) ^ 2 := pow_le_pow_left₀ hy h 2
    exact mul_pos (by nlinarith) (by linarith)
  · have h5 : (x + 2) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by linarith) h 2
    exact mul_pos_of_neg_of_neg (by nlinarith) (by linarith)

lemma Pn_lt {n m : ℕ} (hn9 : 9 ≤ n) (hm : m ≤ n) (h2 : n ≤ 2 * m) (hne : m ≠ hn n) : Pn n m < Pn n (hn n) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hn_spec hn9
  have hd := Pn_diff a2 hm
  have hn3 : (0 : ℤ) < n - 3 := by omega
  have hpos := sign_aux (y := 2 * (m : ℤ) - n) a5 a3 a4 (by omega) (by omega)
  have h3 := mul_pos hn3 hpos
  rw [← mul_assoc, ← hd] at h3
  omega

lemma Pn_max_iff {n m : ℕ} (hn9 : 9 ≤ n) (hm : m ≤ n) : (∀ m' ≤ n, Pn n m' ≤ Pn n m) ↔ max m (n - m) = hn n := by
  obtain ⟨a1, a2, -⟩ := hn_spec hn9
  have hmax : ∀ m ≤ n, Pn n (max m (n - m)) = Pn n m := by
    intro m hm
    rcases le_total m (n - m) with h | h
    · rw [max_eq_right h, Pn_symm hm]
    · rw [max_eq_left h]
  constructor
  · intro h
    by_contra hne
    have h1 := Pn_lt hn9 (max_le hm (Nat.sub_le n m)) (by omega) hne
    rw [hmax m hm] at h1
    exact absurd (h _ a2) (not_le.2 h1)
  · intro h m' hm'
    rw [← hmax m hm, h, ← hmax m' hm']
    by_cases he : max m' (n - m') = hn n
    · rw [he]
    · exact (Pn_lt hn9 (max_le hm' (Nat.sub_le n m')) (by omega) he).le

end Powers.Sz

namespace Powers

open Finset Sz

/-- Proposition `sq4:odd` and Corollary `cor:sq4`. -/
theorem squaresFour_of (hE : FourExact) : SquaresFour := by
  refine ⟨fun n A => S_two A, fun n hn m hm => Pn_max_iff hn hm, by decide, ?_, ?_⟩
  · intro n h4 h7
    interval_cases n <;> decide
  · obtain ⟨n₀, _, h⟩ := hE 2 (by norm_num)
    refine ⟨max n₀ 9, fun n hN G => ?_⟩
    have hn9 : 9 ≤ n := le_trans (le_max_right _ _) hN
    rw [(h n (le_trans (le_max_left _ _) hN) 2 (by norm_num) le_rfl).1 G]
    have key : ∀ A : Finset (Fin n), (∀ A' : Finset (Fin n), (odd 4 A').S 2 ≤ (odd 4 A).S 2) ↔ max A.card (n - A.card) = hn n := by
      intro A
      rw [← Pn_max_iff hn9 (card_le' A)]
      constructor
      · intro h m hm
        obtain ⟨A', rfl⟩ := exists_card hm
        have := h A'
        rw [S_two, S_two] at this
        exact_mod_cast this
      · intro h A'
        rw [S_two, S_two]
        exact_mod_cast h _ (card_le' A')
    obtain ⟨a1, a2, -⟩ := hn_spec hn9
    constructor
    · rintro ⟨A, rfl, hA⟩
      have h1 := (key A).1 hA
      rcases le_total A.card (n - A.card) with h2 | h2
      · rw [max_eq_right h2] at h1
        exact ⟨univ \ A, by rw [card_compl', h1], (odd_compl A).symm⟩
      · rw [max_eq_left h2] at h1
        exact ⟨A, h1, rfl⟩
    · rintro ⟨A, hA, rfl⟩
      refine ⟨A, rfl, (key A).2 ?_⟩
      rw [hA]
      exact max_eq_left (by omega)

end Powers
