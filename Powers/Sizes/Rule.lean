import Powers.Base
import Powers.Sizes.Diff

/-!
# The value of an odd 4-graph, and the rule for the best sizes for one `n` and one `p`
-/

namespace Powers.Sz

open Set Filter Topology

/-- `m` is an integer nearest to `x`. -/
def Nearest (m : ℕ) (x : ℝ) : Prop := |(m : ℝ) - x| ≤ 1 / 2

lemma cast_choose_three (a : ℕ) : (a.choose 3 : ℝ) = a * (a - 1) * (a - 2) / 6 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.choose_succ_succ' a 2, Nat.cast_add, ih, Nat.cast_choose_two]
    push_cast
    ring

lemma card_compl' {n : ℕ} (A : Finset (Fin n)) : (Finset.univ \ A).card = n - A.card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_fin]

lemma card_le' {n : ℕ} (A : Finset (Fin n)) : A.card ≤ n := by simpa using Finset.card_le_univ A

/-- `S_p` of an odd 4-graph; the subtractions are in `ℕ`. -/
lemma S_odd_four {n : ℕ} (A : Finset (Fin n)) (p : ℝ) :
    (odd 4 A).S p = (A.card.choose 3 : ℝ) * ((n - A.card : ℕ) : ℝ) ^ p + ((n - A.card : ℕ) : ℝ) * A.card.choose 2 * ((A.card - 2 : ℕ) : ℝ) ^ p +
      ((n - A.card).choose 2 : ℝ) * A.card * ((n - A.card - 2 : ℕ) : ℝ) ^ p + ((n - A.card).choose 3 : ℝ) * (A.card : ℝ) ^ p := by
  rw [S_odd (by norm_num) A p, card_compl']
  have h1 : Odd 1 := odd_one
  have h2 : ¬ Odd 2 := by decide
  have h3 : Odd 3 := by decide
  simp [Finset.sum_range_succ, oddCodeg, h2, h3]

/-- `6 S_p / n ^ (3 + p)` for the odd 4-graph with `|A| = m`. -/
noncomputable def val (p : ℝ) (n m : ℕ) : ℝ := Hp p (m / n) (1 / n)

/-- The identity before `thm:sizes`: `6 S_p(O(A, B)) = n ^ (3 + p) H_p(m / n, 1 / n)`, for all sizes `m` (also for `n - m ≤ 1`). -/
lemma S_eq_val {n : ℕ} (hn : 0 < n) (A : Finset (Fin n)) (p : ℝ) :
    (odd 4 A).S p = (n : ℝ) ^ (3 + p) / 6 * val p n A.card := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hle := card_le' A
  rw [S_odd_four]
  generalize A.card = a at hle ⊢
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hle
  simp only [Nat.add_sub_cancel_left]
  have hnp : (((a + b : ℕ) : ℝ)) ^ (3 + p) = ((a + b : ℕ) : ℝ) ^ 3 * ((a + b : ℕ) : ℝ) ^ p := by
    rw [Real.rpow_add hn0]
    norm_cast
  set N : ℝ := ((a + b : ℕ) : ℝ) with hN
  have hNp : 0 < N ^ p := Real.rpow_pos_of_pos hn0 _
  have hv : 1 - (a : ℝ) / N = b / N := by
    rw [eq_div_iff hn0.ne', sub_mul, div_mul_cancel₀ _ hn0.ne', hN]; push_cast; ring
  have key : ∀ c : ℕ, (c : ℝ) * (c - 1) * ((c : ℝ) / N - 2 * (1 / N)) ^ p = c * (c - 1) * ((c - 2 : ℕ) : ℝ) ^ p / N ^ p := by
    intro c
    rcases lt_or_ge c 2 with h | h
    · have : c = 0 ∨ c = 1 := by omega
      rcases this with rfl | rfl <;> simp
    · have e : (c : ℝ) / N - 2 * (1 / N) = ((c - 2 : ℕ) : ℝ) / N := by push_cast [Nat.cast_sub h]; field_simp
      rw [e, Real.div_rpow (by positivity) hn0.le]
      ring
  have ka := key a
  have kb := key b
  unfold val Hp
  rw [hnp, ← hN, hv, cast_choose_three, cast_choose_three, Nat.cast_choose_two, Nat.cast_choose_two,
    Real.div_rpow (by positivity) hn0.le, Real.div_rpow (by positivity) hn0.le]
  have e1 : 3 * ((a : ℝ) / N) * ((a : ℝ) / N - 1 / N) * (b / N) * ((a : ℝ) / N - 2 * (1 / N)) ^ p =
      3 * b * (a * (a - 1) * ((a : ℝ) / N - 2 * (1 / N)) ^ p) / N ^ 3 := by field_simp
  have e2 : 3 * ((a : ℝ) / N) * (b / N) * ((b : ℝ) / N - 1 / N) * ((b : ℝ) / N - 2 * (1 / N)) ^ p =
      3 * a * (b * (b - 1) * ((b : ℝ) / N - 2 * (1 / N)) ^ p) / N ^ 3 := by field_simp
  rw [e1, e2, ka, kb]
  field_simp
  ring

lemma S_le_iff {n : ℕ} (hn : 0 < n) (A A' : Finset (Fin n)) (p : ℝ) :
    (odd 4 A').S p ≤ (odd 4 A).S p ↔ val p n A'.card ≤ val p n A.card := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [S_eq_val hn, S_eq_val hn]
  exact mul_le_mul_iff_right₀ (by positivity)

lemma exists_card {n k : ℕ} (hk : k ≤ n) : ∃ A : Finset (Fin n), A.card = k := by
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := k) (by simpa using hk)
  exact ⟨A, hA⟩

lemma isMax_iff {n : ℕ} (hn : 0 < n) (A : Finset (Fin n)) (p : ℝ) :
    (∀ A' : Finset (Fin n), (odd 4 A').S p ≤ (odd 4 A).S p) ↔ ∀ k ≤ n, val p n k ≤ val p n A.card := by
  constructor
  · intro h k hk
    obtain ⟨A', rfl⟩ := exists_card hk
    exact (S_le_iff hn A A' p).1 (h A')
  · intro h A'
    exact (S_le_iff hn A A' p).2 (h _ (card_le' A'))

lemma bestSize_iff {p : ℝ} {n m : ℕ} (hn : 0 < n) :
    BestSize p n m ↔ n ≤ 2 * m ∧ m ≤ n ∧ ∀ k ≤ n, val p n k ≤ val p n m := by
  refine and_congr_right fun _ => and_congr_right fun hm => ?_
  constructor
  · rintro ⟨A, rfl, h⟩
    exact (isMax_iff hn A p).1 h
  · intro h
    obtain ⟨A, rfl⟩ := exists_card hm
    exact ⟨A, rfl, (isMax_iff hn A p).2 h⟩

lemma Hp_symm (p u h : ℝ) : Hp p (1 - u) h = Hp p u h := by
  unfold Hp
  rw [sub_sub_cancel]
  ring

lemma val_symm {p : ℝ} {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) : val p n (n - m) = val p n m := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  unfold val
  rw [← Hp_symm]
  congr 1
  push_cast [Nat.cast_sub hm]
  field_simp
  ring

lemma exists_best (p : ℝ) {n : ℕ} (hn : 0 < n) : ∃ m, BestSize p n m := by
  obtain ⟨m, hm, h⟩ := Finset.exists_max_image (Finset.range (n + 1)) (val p n) ⟨0, by simp⟩
  have hm' : m ≤ n := by simpa [Nat.lt_succ_iff] using hm
  have h' : ∀ k ≤ n, val p n k ≤ val p n m := fun k hk => h k (by simpa [Nat.lt_succ_iff] using hk)
  rcases le_total n (2 * m) with h2 | h2
  · exact ⟨m, (bestSize_iff hn).2 ⟨h2, hm', h'⟩⟩
  · exact ⟨n - m, (bestSize_iff hn).2 ⟨by omega, by omega, fun k hk => by rw [val_symm hn hm']; exact h' k hk⟩⟩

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
  have hlow : |u - 5 * h / 2 - a| < r := by rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hupp : |u + 5 * h / 2 - a| < r := by rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hD : h * Dp p u h = Hp p (((m + 1 : ℕ) : ℝ) / n) h - Hp p (m / n) h := by
    rw [← e1, ← e2]
    exact Dp_mul hh0.le (by linarith [(hwin _ hlow).1]) (by linarith [(hwin _ hupp).2])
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
lemma nearest_rule {p a r z : ℝ} {n : ℕ} (hn : 0 < n) (hr : 1 / (n : ℝ) < r / 16) (hwin : ∀ u, |u - a| < r → 1 / 2 < u ∧ u < 1)
    (hanti : StrictAntiOn (fun u => Dp p u (1 / n)) {u | |u - a| < r}) (hz : |z - a| < r) (hz0 : Dp p z (1 / n) = 0)
    (hconc : ∀ m, BestSize p n m → |(m : ℝ) / n - a| < r / 2) (m : ℕ) : BestSize p n m ↔ Nearest m (n * z) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < 1 / (n : ℝ) := by positivity
  -- the neighbours of a best size
  have near : ∀ m, BestSize p n m → 1 ≤ m ∧ m + 1 ≤ n ∧ |(m : ℝ) / n - a| < 3 * r / 4 ∧
      |((m + 1 : ℕ) : ℝ) / n - a| < 3 * r / 4 ∧ |((m - 1 : ℕ) : ℝ) / n - a| < 3 * r / 4 := by
    intro m hm
    have h1 := abs_lt.1 (hconc m hm)
    have hm1 : 1 ≤ m := by have := hm.1; omega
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
    have hv := ((bestSize_iff hn).1 hm).2.2
    have s1 := (step_rule hn hr hwin hanti hz hz0 h3 h4).2.1 (hv (m + 1) h2)
    have h6 : m - 1 + 1 = m := by omega
    have s2 := (step_rule hn hr hwin hanti hz hz0 h5 (by rwa [h6])).1.1 (by rw [h6]; exact hv (m - 1) (by omega))
    push_cast [Nat.cast_sub h1] at s2
    unfold Nearest
    rw [abs_le]
    constructor <;> linarith
  refine ⟨fwd m, fun hm => ?_⟩
  obtain ⟨k, hk⟩ := exists_best p hn
  have hk' := fwd k hk
  obtain ⟨h1, h2, h3, h4, h5⟩ := near k hk
  have hm' := hm
  unfold Nearest at hk' hm'
  rw [abs_le] at hk' hm'
  have c1 : (m : ℝ) ≤ k + 1 := by linarith [hk'.1, hm'.2]
  have c2 : (k : ℝ) ≤ m + 1 := by linarith [hk'.2, hm'.1]
  have c1' : m ≤ k + 1 := by exact_mod_cast c1
  have c2' : k ≤ m + 1 := by exact_mod_cast c2
  have trans : val p n k ≤ val p n m → |(m : ℝ) / n - a| < 3 * r / 4 → m ≤ n → BestSize p n m := by
    intro h a b
    refine (bestSize_iff hn).2 ⟨?_, b, fun j hj => (((bestSize_iff hn).1 hk).2.2 j hj).trans h⟩
    have := (hwin _ (a.trans (by linarith))).1
    rw [lt_div_iff₀ hn0] at this
    have : (n : ℝ) < 2 * m := by linarith
    exact_mod_cast this.le
  rcases (by omega : m = k ∨ m = k + 1 ∨ m = k - 1) with rfl | rfl | rfl
  · exact hk
  · refine trans ?_ h4 h2
    refine (step_rule hn hr hwin hanti hz hz0 h3 h4).1.2 ?_
    push_cast at hm'
    linarith [hm'.2]
  · refine trans ?_ h5 (by omega)
    have h6 : k - 1 + 1 = k := by omega
    have := (step_rule hn hr hwin hanti hz hz0 h5 (by rwa [h6])).2.2
    rw [h6] at this
    refine this ?_
    linarith [hm'.1]

/-- The number of `p` in `[a, b]` for which `g p` is a half-integer, for a strictly increasing continuous `g`. -/
lemma count_half {g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hg : StrictMonoOn g (Icc a b)) (hc : ContinuousOn g (Icc a b)) (h0 : 1 / 2 ≤ g a) :
    {p ∈ Icc a b | ∃ k : ℕ, g p = k + 1 / 2}.Finite ∧
      |({p ∈ Icc a b | ∃ k : ℕ, g p = k + 1 / 2}.ncard : ℝ) - (g b - g a)| ≤ 1 := by
  set T := {p ∈ Icc a b | ∃ k : ℕ, g p = k + 1 / 2} with hT
  have hfl : ∀ p ∈ T, g p = (⌊g p⌋₊ : ℝ) + 1 / 2 := by
    rintro p ⟨-, k, hk⟩
    have : ⌊g p⌋₊ = k := by
      rw [hk]
      exact (Nat.floor_eq_iff (by positivity)).2 ⟨by linarith, by linarith⟩
    rw [this, hk]
  have hinj : InjOn (fun p => ⌊g p⌋₊) T := by
    intro p hp q hq h
    refine hg.injOn hp.1 hq.1 ?_
    rw [hfl p hp, hfl q hq]
    simp only at h
    rw [h]
  have hgab : g a ≤ g b := (hg (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab).le
  have himg : (fun p => ⌊g p⌋₊) '' T = ↑(Finset.Icc ⌈g a - 1 / 2⌉₊ ⌊g b - 1 / 2⌋₊) := by
    ext k
    rw [Finset.coe_Icc]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h1 := hfl p hp
      refine ⟨Nat.ceil_le.2 ?_, Nat.le_floor ?_⟩
      · have := hg.monotoneOn (left_mem_Icc.2 hab.le) hp.1 hp.1.1
        simp only; linarith
      · have := hg.monotoneOn hp.1 (right_mem_Icc.2 hab.le) hp.1.2
        simp only; linarith
    · rintro ⟨h1, h2⟩
      have h1' := Nat.ceil_le.1 h1
      have h2' := (Nat.le_floor_iff (by linarith)).1 h2
      obtain ⟨p, hp, hpk⟩ := intermediate_value_Icc hab.le hc (show (k : ℝ) + 1 / 2 ∈ Icc (g a) (g b) from ⟨by linarith, by linarith⟩)
      have hpT : p ∈ T := ⟨hp, k, hpk⟩
      refine ⟨p, hpT, ?_⟩
      have := hfl p hpT
      rw [hpk] at this
      simp only
      rw [hpk]
      exact_mod_cast (add_right_cancel this).symm
  have hfin : T.Finite := Set.Finite.of_finite_image (by rw [himg]; exact Finset.finite_toSet _) hinj
  refine ⟨hfin, ?_⟩
  have hcard : T.ncard = ⌊g b - 1 / 2⌋₊ + 1 - ⌈g a - 1 / 2⌉₊ := by
    rw [← hinj.ncard_image, himg, Set.ncard_coe_finset, Nat.card_Icc]
  have f1 := Nat.floor_le (by linarith : 0 ≤ g b - 1 / 2)
  have f2 := Nat.lt_floor_add_one (g b - 1 / 2)
  have c1 := Nat.le_ceil (g a - 1 / 2)
  have c2 := Nat.ceil_lt_add_one (by linarith : 0 ≤ g a - 1 / 2)
  have hle : ⌈g a - 1 / 2⌉₊ ≤ ⌊g b - 1 / 2⌋₊ + 1 := by
    have : (⌈g a - 1 / 2⌉₊ : ℝ) < ⌊g b - 1 / 2⌋₊ + 1 + 1 := by linarith
    have : ⌈g a - 1 / 2⌉₊ < ⌊g b - 1 / 2⌋₊ + 1 + 1 := by exact_mod_cast this
    omega
  rw [hcard, Nat.cast_sub hle]
  push_cast
  rw [abs_le]
  constructor <;> linarith

lemma two_nearest_iff (x : ℝ) (hx : 0 ≤ x) : (∃ m₁ m₂ : ℕ, m₁ ≠ m₂ ∧ Nearest m₁ x ∧ Nearest m₂ x) ↔ ∃ k : ℕ, x = k + 1 / 2 := by
  have key : ∀ m₁ m₂ : ℕ, m₁ < m₂ → Nearest m₁ x → Nearest m₂ x → x = m₁ + 1 / 2 := by
    intro m₁ m₂ h h1 h2
    unfold Nearest at h1 h2
    rw [abs_le] at h1 h2
    have : (m₁ : ℝ) + 1 ≤ m₂ := by exact_mod_cast h
    linarith [h1.1, h2.2]
  constructor
  · rintro ⟨m₁, m₂, hne, h1, h2⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨m₁, key _ _ h h1 h2⟩
    · exact ⟨m₂, key _ _ h h2 h1⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, k + 1, by omega, ?_, ?_⟩ <;> unfold Nearest <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith

end Powers.Sz
