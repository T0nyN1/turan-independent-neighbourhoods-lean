import Three.Defs

/-!
# Proposition 6.2: ties for the sum of squares

Instead of the strict log-concavity used in the paper we use the exact difference
`g (t + 1) - g t = (t + 1) (2 ν² - (4 t² + 5 t + 2))` for `g t = t (t + 1) (ν² - t²)`.
-/

namespace Three

/-- `4 t² + 5 t + 2` -/
def tieQ (t : ℕ) : ℕ := 4 * t ^ 2 + 5 * t + 2

lemma tieQ_strictMono : StrictMono tieQ := by
  intro a b h
  unfold tieQ
  have : a ^ 2 < b ^ 2 := Nat.pow_lt_pow_left h (by norm_num)
  omega

lemma f_sq (n t : ℕ) (hn : 0 < n) :
    f (fun t => t ^ 2) n (t + 1) = ((t : ℝ) * (t + 1) * (((n : ℝ) - 1) ^ 2 - t ^ 2)) / (2 * n ^ 2) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold f
  rw [Nat.cast_choose_two]
  push_cast
  field_simp
  ring

lemma f_sq_step (n t : ℕ) (hn : 1 ≤ n) :
    f (fun t => t ^ 2) n (t + 2) - f (fun t => t ^ 2) n (t + 1) =
      ((t : ℝ) + 1) / (2 * n ^ 2) * (((2 * (n - 1) ^ 2 : ℕ) : ℝ) - (tieQ t : ℝ)) := by
  have h1 := f_sq n (t + 1) (by omega)
  have h2 := f_sq n t (by omega)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [show t + 2 = t + 1 + 1 from rfl, h1, h2]
  unfold tieQ
  push_cast [Nat.cast_sub hn]
  field_simp
  ring

/-- The best sizes from the first `t` with `2 ν² ≤ 4 t² + 5 t + 2`. -/
lemma bestSize_sq_iff {n T : ℕ} (hn : 1 ≤ n) (hT : T + 1 ≤ n) (h1 : ∀ k < T, tieQ k < 2 * (n - 1) ^ 2)
    (h2 : 2 * (n - 1) ^ 2 ≤ tieQ T) (m : ℕ) :
    BestSize (fun t => t ^ 2) n m ↔ m = T + 1 ∨ (2 * (n - 1) ^ 2 = tieQ T ∧ T + 2 ≤ n ∧ m = T + 2) := by
  set g : ℕ → ℝ := fun k => f (fun t => t ^ 2) n (k + 1) with hg
  have hc : ∀ t : ℕ, (0 : ℝ) < ((t : ℝ) + 1) / (2 * n ^ 2) := fun t => by positivity
  have step : ∀ t, g (t + 1) - g t = ((t : ℝ) + 1) / (2 * n ^ 2) * (((2 * (n - 1) ^ 2 : ℕ) : ℝ) - (tieQ t : ℝ)) :=
    fun t => f_sq_step n t hn
  have up : ∀ t < T, g t < g (t + 1) := by
    intro t ht
    have := mul_pos (hc t) (sub_pos.2 (Nat.cast_lt (α := ℝ).2 (h1 t ht)))
    rw [← step] at this
    linarith
  have down : ∀ t, T < t → g (t + 1) < g t := by
    intro t ht
    have h3 : 2 * (n - 1) ^ 2 < tieQ t := lt_of_le_of_lt h2 (tieQ_strictMono ht)
    have := mul_neg_of_pos_of_neg (hc t) (sub_neg.2 (Nat.cast_lt (α := ℝ).2 h3))
    rw [← step] at this
    linarith
  have mid : g (T + 1) ≤ g T ∧ (g (T + 1) = g T ↔ 2 * (n - 1) ^ 2 = tieQ T) := by
    have h3 := step T
    have h4 : ((2 * (n - 1) ^ 2 : ℕ) : ℝ) ≤ tieQ T := by exact_mod_cast h2
    refine ⟨by nlinarith [hc T], ?_, ?_⟩
    · intro h
      rw [h, sub_self] at h3
      have := (mul_eq_zero.1 h3.symm).resolve_left (hc T).ne'
      exact_mod_cast sub_eq_zero.1 this
    · intro h
      rw [h, sub_self, mul_zero] at h3
      linarith
  have left : ∀ d k, k + d + 1 = T → g k < g T := by
    intro d
    induction d with
    | zero => intro k hk; have := up k (by omega); rwa [show k + 1 = T by omega] at this
    | succ d ih => intro k hk; exact (up k (by omega)).trans (ih (k + 1) (by omega))
  have right : ∀ d, g (T + 1 + (d + 1)) < g (T + 1) := by
    intro d
    induction d with
    | zero => exact down (T + 1) (by omega)
    | succ d ih => exact (down (T + 1 + (d + 1)) (by omega)).trans ih
  have all : ∀ k, k ≠ T → (k = T + 1 ∧ 2 * (n - 1) ^ 2 = tieQ T) ∨ g k < g T := by
    intro k hk
    rcases lt_trichotomy k T with h | h | h
    · exact Or.inr (left (T - k - 1) k (by omega))
    · exact absurd h hk
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
      · by_cases he : 2 * (n - 1) ^ 2 = tieQ T
        · exact Or.inl ⟨h'.symm, he⟩
        · right
          rw [← h']
          exact lt_of_le_of_ne mid.1 fun h => he (mid.2.1 h)
      · right
        have := right (k - T - 2)
        rw [show T + 1 + (k - T - 2 + 1) = k by omega] at this
        exact this.trans_le mid.1
  constructor
  · rintro ⟨hm1, hm2, hm3⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    by_cases hk : k = T
    · left; omega
    · rcases all k hk with ⟨h, he⟩ | h
      · right; exact ⟨he, by omega, by omega⟩
      · exact absurd (hm3 (T + 1) (by omega) hT) (not_le.2 h)
  · have hTb : ∀ k, 1 ≤ k → k ≤ n → f (fun t => t ^ 2) n k ≤ g T := by
      intro k hk1 _
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      by_cases hk : k = T
      · rw [hk]
      · rcases all k hk with ⟨h, _⟩ | h
        · rw [h]; exact mid.1
        · exact h.le
    rintro (rfl | ⟨he, hle, rfl⟩)
    · exact ⟨by omega, hT, hTb⟩
    · refine ⟨by omega, hle, fun k h1 h2 => (hTb k h1 h2).trans (mid.2.2 he).ge⟩

lemma exists_first (n : ℕ) (hn : 3 ≤ n) :
    ∃ T, 1 ≤ T ∧ T + 2 ≤ n ∧ (∀ k < T, tieQ k < 2 * (n - 1) ^ 2) ∧ 2 * (n - 1) ^ 2 ≤ tieQ T := by
  obtain ⟨ν, rfl⟩ : ∃ ν, n = ν + 3 := ⟨n - 3, by omega⟩
  have hex : ∃ T, 2 * (ν + 3 - 1) ^ 2 ≤ tieQ T := ⟨ν + 1, by unfold tieQ; rw [show ν + 3 - 1 = ν + 2 by omega]; nlinarith⟩
  refine ⟨Nat.find hex, ?_, ?_, fun k hk => not_le.1 (Nat.find_min hex hk), Nat.find_spec hex⟩
  · rw [Nat.one_le_iff_ne_zero]
    intro h
    have := Nat.find_spec hex
    rw [h, show ν + 3 - 1 = ν + 2 by omega] at this
    unfold tieQ at this
    nlinarith
  · have : Nat.find hex ≤ ν + 1 :=
      Nat.find_min' hex (by unfold tieQ; rw [show ν + 3 - 1 = ν + 2 by omega]; nlinarith)
    omega

/-- The Pell descent for `2 ν² = 4 t² + 5 t + 2`. -/
lemma pell_descent {t ν : ℕ} (h : 2 * ν ^ 2 = tieQ t) (hν : 8 ≤ ν) :
    ∃ t' ν', 2 * ν' ^ 2 = tieQ t' ∧ t = 17 * t' + 12 * ν' + 10 ∧ ν = 24 * t' + 17 * ν' + 15 := by
  unfold tieQ at h ⊢
  zify at h hν
  have h1 : 12 * (ν : ℤ) ≤ 17 * t + 10 := by
    by_contra hc
    push Not at hc
    have h0 : 17 * (8 * (t : ℤ) + 5) + 1 ≤ 96 * ν + 6 := by omega
    nlinarith
  have h2 : 24 * (t : ℤ) + 15 ≤ 17 * ν := by nlinarith
  obtain ⟨t', ht'⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h1)
  obtain ⟨ν', hν'⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h2)
  refine ⟨t', ν', ?_, ?_, ?_⟩
  · zify
    rw [← ht', ← hν']
    linear_combination h
  · zify; rw [← ht', ← hν']; ring
  · zify; rw [← ht', ← hν']; ring

lemma pell_small {t ν : ℕ} (h : 2 * ν ^ 2 = tieQ t) (hν : ν < 8) : t = 0 ∧ ν = 1 := by
  have ht : t < 8 := by
    by_contra hc
    unfold tieQ at h
    push Not at hc
    nlinarith
  unfold tieQ at h
  interval_cases ν <;> interval_cases t <;> simp_all

lemma pell_up {t ν : ℕ} (h : 2 * ν ^ 2 = tieQ t) :
    2 * (24 * t + 17 * ν + 15) ^ 2 = tieQ (17 * t + 12 * ν + 10) := by
  unfold tieQ at *
  zify at *
  linear_combination h

lemma pell_list {t ν : ℕ} (h : 2 * ν ^ 2 = tieQ t) (hν : ν ≤ 36926) :
    ν = 1 ∨ ν = 32 ∨ ν = 1087 ∨ ν = 36926 := by
  rcases lt_or_ge ν 8 with h8 | h8
  · exact Or.inl (pell_small h h8).2
  obtain ⟨t1, ν1, e1, rfl, rfl⟩ := pell_descent h h8
  rcases lt_or_ge ν1 8 with h8 | h8
  · obtain ⟨rfl, rfl⟩ := pell_small e1 h8; simp
  obtain ⟨t2, ν2, e2, rfl, rfl⟩ := pell_descent e1 h8
  rcases lt_or_ge ν2 8 with h8 | h8
  · obtain ⟨rfl, rfl⟩ := pell_small e2 h8; simp
  obtain ⟨t3, ν3, e3, rfl, rfl⟩ := pell_descent e2 h8
  rcases lt_or_ge ν3 8 with h8 | h8
  · obtain ⟨rfl, rfl⟩ := pell_small e3 h8; simp
  omega

/-- Proposition 6.2. -/
theorem ties : Ties := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨T, -, hT, h1, h2⟩ := exists_first n hn
    have key := bestSize_sq_iff (by omega) (by omega) h1 h2
    refine ⟨T + 1, (key _).2 (Or.inl rfl), fun k hk => ?_⟩
    rcases (key k).1 hk with h | h
    · exact Or.inl h
    · exact Or.inr h.2.2
  · intro n hn
    obtain ⟨T, hT1, hT, h1, h2⟩ := exists_first n hn
    have key := bestSize_sq_iff (by omega) (by omega) h1 h2
    constructor
    · rintro ⟨m, hm, hm'⟩
      refine ⟨T, hT1, by omega, ?_⟩
      rcases (key m).1 hm with h | h
      · rcases (key (m + 1)).1 hm' with h' | h'
        · omega
        · exact h'.1
      · exact h.1
    · rintro ⟨t, -, -, h⟩
      have ht : t = T := by
        rcases lt_trichotomy t T with h' | h' | h'
        · exact absurd h (h1 t h').ne'
        · exact h'
        · exact absurd h (lt_of_le_of_lt h2 (tieQ_strictMono h')).ne
      exact ⟨T + 1, (key _).2 (Or.inl rfl), (key _).2 (Or.inr ⟨ht ▸ h, hT, rfl⟩)⟩
  · ext n
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hn, t, -, h1, h⟩
      have := pell_list (t := t) h (by omega)
      omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨by norm_num, 22, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨by norm_num, 768, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨by norm_num, 26110, by norm_num, by norm_num, by norm_num⟩
  · refine Set.infinite_of_forall_exists_gt fun N => ?_
    have : ∃ t ν : ℕ, 1 ≤ t ∧ N + 1 < ν ∧ 2 * ν ^ 2 = tieQ t := by
      induction N with
      | zero => exact ⟨22, 32, by norm_num, by norm_num, by norm_num [tieQ]⟩
      | succ N ih =>
        obtain ⟨t, ν, h1, h2, h3⟩ := ih
        exact ⟨_, _, by omega, by omega, pell_up h3⟩
    obtain ⟨t, ν, h1, h2, h3⟩ := this
    exact ⟨ν + 1, ⟨t, h1, by omega, h3⟩, by omega⟩
  · intro k
    have key := bestSize_sq_iff (n := 33) (T := 22) (by norm_num) (by norm_num)
      (fun k hk => lt_of_lt_of_eq (tieQ_strictMono hk) (by norm_num [tieQ])) (by norm_num [tieQ]) k
    rw [key]
    have : 2 * (33 - 1) ^ 2 = tieQ 22 := by norm_num [tieQ]
    omega

end Three
