import PowersFive.Sizes.Diff
import Powers.Sizes.Rule

/-!
# The value of an odd 5-graph, and the rule for the best sizes for one `n` and one `p`

Adapted from `Powers/Sizes/Rule.lean`; here `m = |A|` is any size, not the size of the larger part.
-/

namespace PowersFive.Sz

open Set Filter Topology Powers
open Powers.Sz (Nearest cast_choose_three card_compl' card_le' exists_card)

lemma cast_choose_four (a : ℕ) : (a.choose 4 : ℝ) = a * (a - 1) * (a - 2) * (a - 3) / 24 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.choose_succ_succ' a 3, Nat.cast_add, ih, cast_choose_three]
    push_cast
    ring

/-- `S_p` of an odd 5-graph; the subtractions are in `ℕ`. -/
lemma S_odd_five {n : ℕ} (A : Finset (Fin n)) {p : ℝ} (hp : 1 ≤ p) :
    (odd 5 A).S p = (A.card.choose 4 : ℝ) * ((n - A.card : ℕ) : ℝ) ^ p + ((n - A.card : ℕ) : ℝ) * A.card.choose 3 * ((A.card - 3 : ℕ) : ℝ) ^ p +
      ((n - A.card).choose 2 : ℝ) * A.card.choose 2 * ((n - A.card - 2 : ℕ) : ℝ) ^ p +
      ((n - A.card).choose 3 : ℝ) * A.card * ((A.card - 1 : ℕ) : ℝ) ^ p := by
  rw [S_odd (by norm_num) A p, card_compl']
  have h2 : ¬ Odd 2 := by decide
  have h3 : Odd 3 := by decide
  have h4 : ¬ Odd 4 := by decide
  have h0 : (0 : ℝ) ^ p = 0 := Real.zero_rpow (by linarith)
  simp [Finset.sum_range_succ, oddCodeg, h2, h3, h4, h0]

/-- `24 S_p / n ^ (4 + p)` for the odd 5-graph with `|A| = m`. -/
noncomputable def val (p : ℝ) (n m : ℕ) : ℝ := Hp p (m / n) (1 / n)

/-- (2.5), for all sizes `m`. -/
lemma S_eq_val {n : ℕ} (hn : 0 < n) (A : Finset (Fin n)) {p : ℝ} (hp : 1 ≤ p) :
    (odd 5 A).S p = (n : ℝ) ^ (4 + p) / 24 * val p n A.card := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hle := card_le' A
  rw [S_odd_five A hp]
  generalize A.card = a at hle ⊢
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hle
  simp only [Nat.add_sub_cancel_left]
  have hnp : (((a + b : ℕ) : ℝ)) ^ (4 + p) = ((a + b : ℕ) : ℝ) ^ 4 * ((a + b : ℕ) : ℝ) ^ p := by
    rw [Real.rpow_add hn0]
    norm_cast
  set N : ℝ := ((a + b : ℕ) : ℝ) with hN
  have hNp : 0 < N ^ p := Real.rpow_pos_of_pos hn0 _
  have hv : 1 - (a : ℝ) / N = b / N := by
    rw [eq_div_iff hn0.ne', sub_mul, div_mul_cancel₀ _ hn0.ne', hN]; push_cast; ring
  -- a shifted power, for all sizes for which it has a nonzero coefficient
  have sh : ∀ c j : ℕ, j ≤ c → ((c : ℝ) / N - j * (1 / N)) ^ p = ((c - j : ℕ) : ℝ) ^ p / N ^ p := by
    intro c j h
    have e : (c : ℝ) / N - j * (1 / N) = ((c - j : ℕ) : ℝ) / N := by push_cast [Nat.cast_sub h]; field_simp
    rw [e, Real.div_rpow (by positivity) hn0.le]
  have k3 : (a : ℝ) * (a - 1) * (a - 2) * ((a : ℝ) / N - 3 * (1 / N)) ^ p = a * (a - 1) * (a - 2) * ((a - 3 : ℕ) : ℝ) ^ p / N ^ p := by
    rcases lt_or_ge a 3 with h | h
    · have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num
    · have := sh a 3 h
      push_cast at this
      rw [this]; ring
  have k2 : (b : ℝ) * (b - 1) * ((b : ℝ) / N - 2 * (1 / N)) ^ p = b * (b - 1) * ((b - 2 : ℕ) : ℝ) ^ p / N ^ p := by
    rcases lt_or_ge b 2 with h | h
    · have : b = 0 ∨ b = 1 := by omega
      rcases this with rfl | rfl <;> simp
    · have := sh b 2 h
      push_cast at this
      rw [this]; ring
  have k1 : (a : ℝ) * ((a : ℝ) / N - 1 / N) ^ p = a * ((a - 1 : ℕ) : ℝ) ^ p / N ^ p := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp
    · have := sh a 1 h
      rw [Nat.cast_one, one_mul] at this
      rw [this]; ring
  unfold val Hp
  rw [hnp, ← hN, hv, cast_choose_four, cast_choose_three, cast_choose_three, Nat.cast_choose_two, Nat.cast_choose_two,
    Real.div_rpow (by positivity) hn0.le]
  have e1 : 4 * ((a : ℝ) / N * ((a : ℝ) / N - 1 / N) * ((a : ℝ) / N - 2 * (1 / N))) * (b / N) * ((a : ℝ) / N - 3 * (1 / N)) ^ p =
      4 * b * (a * (a - 1) * (a - 2) * ((a : ℝ) / N - 3 * (1 / N)) ^ p) / N ^ 4 := by field_simp
  have e2 : 6 * ((a : ℝ) / N * ((a : ℝ) / N - 1 / N)) * (b / N * ((b : ℝ) / N - 1 / N)) * ((b : ℝ) / N - 2 * (1 / N)) ^ p =
      6 * (a * (a - 1)) * (b * (b - 1) * ((b : ℝ) / N - 2 * (1 / N)) ^ p) / N ^ 4 := by field_simp
  have e3 : 4 * ((a : ℝ) / N) * (b / N * ((b : ℝ) / N - 1 / N) * ((b : ℝ) / N - 2 * (1 / N))) * ((a : ℝ) / N - 1 / N) ^ p =
      4 * (b * (b - 1) * (b - 2)) * (a * ((a : ℝ) / N - 1 / N) ^ p) / N ^ 4 := by field_simp
  rw [e1, e2, e3, k1, k2, k3]
  field_simp
  ring

lemma S_le_iff {n : ℕ} (hn : 0 < n) (A A' : Finset (Fin n)) {p : ℝ} (hp : 1 ≤ p) :
    (odd 5 A').S p ≤ (odd 5 A).S p ↔ val p n A'.card ≤ val p n A.card := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [S_eq_val hn A hp, S_eq_val hn A' hp]
  exact mul_le_mul_iff_right₀ (by positivity)

lemma isMax_iff {n : ℕ} (hn : 0 < n) (A : Finset (Fin n)) {p : ℝ} (hp : 1 ≤ p) :
    (∀ A' : Finset (Fin n), (odd 5 A').S p ≤ (odd 5 A).S p) ↔ ∀ k ≤ n, val p n k ≤ val p n A.card := by
  constructor
  · intro h k hk
    obtain ⟨A', rfl⟩ := exists_card hk
    exact (S_le_iff hn A A' hp).1 (h A')
  · intro h A'
    exact (S_le_iff hn A A' hp).2 (h _ (card_le' A'))

lemma bestSize_iff {p : ℝ} {n m : ℕ} (hn : 0 < n) (hp : 1 ≤ p) : BestSize p n m ↔ m ≤ n ∧ ∀ k ≤ n, val p n k ≤ val p n m := by
  constructor
  · rintro ⟨A, rfl, h⟩
    exact ⟨card_le' A, (isMax_iff hn A hp).1 h⟩
  · rintro ⟨hm, h⟩
    obtain ⟨A, rfl⟩ := exists_card hm
    exact ⟨A, rfl, (isMax_iff hn A hp).2 h⟩

lemma exists_best {p : ℝ} {n : ℕ} (hn : 0 < n) (hp : 1 ≤ p) : ∃ m, BestSize p n m := by
  obtain ⟨m, hm, h⟩ := Finset.exists_max_image (Finset.range (n + 1)) (val p n) ⟨0, by simp⟩
  have hm' : m ≤ n := by simpa [Nat.lt_succ_iff] using hm
  exact ⟨m, (bestSize_iff hn hp).2 ⟨hm', fun k hk => h k (by simpa [Nat.lt_succ_iff] using hk)⟩⟩

/-- Comparison of two consecutive sizes. -/
lemma step_rule {p a r z : ℝ} {n : ℕ} (hn : 0 < n) (hr : 1 / (n : ℝ) < r / 16) (hwin : ∀ u, |u - a| < r → 1 / 2 < u ∧ u < 1)
    (hanti : StrictAntiOn (fun u => Dp p u (1 / n)) {u | |u - a| < r}) (hz : |z - a| < r) (hz0 : Dp p z (1 / n) = 0)
    {m : ℕ} (h1 : |(m : ℝ) / n - a| < 3 * r / 4) (h2 : |((m + 1 : ℕ) : ℝ) / n - a| < 3 * r / 4) :
    (val p n m ≤ val p n (m + 1) ↔ (m : ℝ) + 1 / 2 ≤ n * z) ∧ (val p n (m + 1) ≤ val p n m ↔ n * z ≤ (m : ℝ) + 1 / 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold val
  set h : ℝ := 1 / n with hh
  have hh0 : 0 < h := by positivity
  set u : ℝ := ((m : ℝ) + 1 / 2) / n with hu
  have e1 : u - h / 2 = m / n := by rw [hu, hh]; field_simp; ring
  have e2 : u + h / 2 = ((m + 1 : ℕ) : ℝ) / n := by rw [hu, hh]; push_cast; field_simp; ring
  rw [← e1] at h1
  rw [← e2] at h2
  rw [abs_lt] at h1 h2
  have hur : |u - a| < r := by rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hlow : |u - 7 * h / 2 - a| < r := by rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hupp : |u + 7 * h / 2 - a| < r := by rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hD : h * Dp p u h = Hp p (((m + 1 : ℕ) : ℝ) / n) h - Hp p (m / n) h := by
    rw [← e1, ← e2]
    exact Dp_mul (by rw [abs_of_pos hh0]; linarith [(hwin _ hlow).1]) (by rw [abs_of_pos hh0]; linarith [(hwin _ hupp).2])
  have hle : u ≤ z ↔ (m : ℝ) + 1 / 2 ≤ n * z := by rw [hu, div_le_iff₀ hn0, mul_comm]
  have hge : z ≤ u ↔ n * z ≤ (m : ℝ) + 1 / 2 := by rw [hu, le_div_iff₀ hn0, mul_comm]
  rw [← hle, ← hge]
  constructor
  · rw [← sub_nonneg, ← hD]
    refine Iff.trans ?_ (hanti.le_iff_ge hz hur)
    simp only [hz0]
    exact mul_nonneg_iff_of_pos_left hh0
  · rw [← sub_nonpos, ← hD]
    refine Iff.trans ?_ (hanti.le_iff_ge hur hz)
    simp only [hz0]
    exact ⟨fun h' => nonpos_of_mul_nonpos_right h' hh0, fun h' => mul_nonpos_of_nonneg_of_nonpos hh0.le h'⟩

/-- The best sizes are the integers nearest to `n z`. -/
lemma nearest_rule {p a r z : ℝ} {n : ℕ} (hn : 0 < n) (hp : 1 ≤ p) (hr : 1 / (n : ℝ) < r / 16)
    (hwin : ∀ u, |u - a| < r → 1 / 2 < u ∧ u < 1)
    (hanti : StrictAntiOn (fun u => Dp p u (1 / n)) {u | |u - a| < r}) (hz : |z - a| < r) (hz0 : Dp p z (1 / n) = 0)
    (hconc : ∀ m, BestSize p n m → |(m : ℝ) / n - a| < r / 2) (m : ℕ) : BestSize p n m ↔ Nearest m (n * z) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < 1 / (n : ℝ) := by positivity
  -- the neighbours of a best size
  have near : ∀ m, BestSize p n m → 1 ≤ m ∧ m + 1 ≤ n ∧ |(m : ℝ) / n - a| < 3 * r / 4 ∧
      |((m + 1 : ℕ) : ℝ) / n - a| < 3 * r / 4 ∧ |((m - 1 : ℕ) : ℝ) / n - a| < 3 * r / 4 := by
    intro m hm
    have h0 := hconc m hm
    have h1 := abs_lt.1 h0
    have hm1 : 1 ≤ m := by
      by_contra hc
      have : m = 0 := by omega
      subst this
      have := (hwin _ (h0.trans (by linarith))).1
      norm_num at this
    have hp : ((m + 1 : ℕ) : ℝ) / n = m / n + 1 / n := by push_cast; field_simp
    have hq : ((m - 1 : ℕ) : ℝ) / n = m / n - 1 / n := by push_cast [Nat.cast_sub hm1]; field_simp
    have h2 : |(m : ℝ) / n - a| < 3 * r / 4 := by rw [abs_lt]; constructor <;> linarith [h1.1, h1.2]
    have h3 : |((m + 1 : ℕ) : ℝ) / n - a| < 3 * r / 4 := by rw [hp, abs_lt]; constructor <;> linarith [h1.1, h1.2]
    have h4 : |((m - 1 : ℕ) : ℝ) / n - a| < 3 * r / 4 := by rw [hq, abs_lt]; constructor <;> linarith [h1.1, h1.2]
    refine ⟨hm1, ?_, h2, h3, h4⟩
    have := (hwin _ (h3.trans (by linarith))).2
    rw [div_lt_one hn0] at this
    exact_mod_cast this.le
  have fwd : ∀ m, BestSize p n m → Nearest m (n * z) := by
    intro m hm
    obtain ⟨h1, h2, h3, h4, h5⟩ := near m hm
    have hv := ((bestSize_iff hn hp).1 hm).2
    have s1 := (step_rule hn hr hwin hanti hz hz0 h3 h4).2.1 (hv (m + 1) h2)
    have h6 : m - 1 + 1 = m := by omega
    have s2 := (step_rule hn hr hwin hanti hz hz0 h5 (by rwa [h6])).1.1 (by rw [h6]; exact hv (m - 1) (by omega))
    push_cast [Nat.cast_sub h1] at s2
    unfold Nearest
    rw [abs_le]
    constructor <;> linarith
  refine ⟨fwd m, fun hm => ?_⟩
  obtain ⟨k, hk⟩ := exists_best hn hp
  have hk' := fwd k hk
  obtain ⟨h1, h2, h3, h4, h5⟩ := near k hk
  have hm' := hm
  unfold Nearest at hk' hm'
  rw [abs_le] at hk' hm'
  have c1 : (m : ℝ) ≤ k + 1 := by linarith [hk'.1, hm'.2]
  have c2 : (k : ℝ) ≤ m + 1 := by linarith [hk'.2, hm'.1]
  have c1' : m ≤ k + 1 := by exact_mod_cast c1
  have c2' : k ≤ m + 1 := by exact_mod_cast c2
  have trans : val p n k ≤ val p n m → m ≤ n → BestSize p n m := fun h b =>
    (bestSize_iff hn hp).2 ⟨b, fun j hj => (((bestSize_iff hn hp).1 hk).2 j hj).trans h⟩
  rcases (by omega : m = k ∨ m = k + 1 ∨ m = k - 1) with rfl | rfl | rfl
  · exact hk
  · refine trans ?_ h2
    refine (step_rule hn hr hwin hanti hz hz0 h3 h4).1.2 ?_
    push_cast at hm'
    linarith [hm'.2]
  · refine trans ?_ (by omega)
    have h6 : k - 1 + 1 = k := by omega
    have := (step_rule hn hr hwin hanti hz hz0 h5 (by rwa [h6])).2.2
    rw [h6] at this
    refine this ?_
    linarith [hm'.1]

end PowersFive.Sz
