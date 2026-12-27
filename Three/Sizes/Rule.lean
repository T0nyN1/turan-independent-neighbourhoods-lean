import Three.Sizes.Diff

/-!
# The rule for the best sizes, for one `n` and one `p`
-/

namespace Three

open Set Filter Topology

lemma f_eq_Hp (p : ℝ) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    f (fun t => t ^ p) n m = (n : ℝ) ^ 2 / 2 * Hp p (m / n) (1 / n) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold f Hp
  rw [Nat.cast_choose_two]
  have e1 : ((n : ℝ) - m) / n = 1 - m / n := by field_simp
  have e2 : ((m : ℝ) - 1) / n = m / n - 1 / n := by field_simp
  simp only [e1, e2]
  field_simp

lemma f_le_iff (p : ℝ) {n : ℕ} (hn : 0 < n) (k m : ℕ) :
    f (fun t => t ^ p) n k ≤ f (fun t => t ^ p) n m ↔ Hp p (k / n) (1 / n) ≤ Hp p (m / n) (1 / n) := by
  rw [f_eq_Hp p hn, f_eq_Hp p hn]
  exact mul_le_mul_iff_right₀ (by positivity)

lemma exists_best (φ : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) : ∃ m, BestSize φ n m := by
  obtain ⟨m, hm, h⟩ := Finset.exists_max_image (Finset.Icc 1 n) (f φ n) ⟨1, by simp [hn]⟩
  rw [Finset.mem_Icc] at hm
  exact ⟨m, hm.1, hm.2, fun k h1 h2 => h k (Finset.mem_Icc.2 ⟨h1, h2⟩)⟩

/-- Comparison of two consecutive sizes. -/
lemma step_rule {p a r z : ℝ} {n : ℕ} (hn : 4 ≤ n) (hwin : ∀ u, |u - a| < r → 1 / 2 < u ∧ u < 1)
    (hanti : StrictAntiOn (fun u => Dp p u (1 / n)) {u | |u - a| < r}) (hz : |z - a| < r) (hz0 : Dp p z (1 / n) = 0)
    {m : ℕ} (h1 : |(m : ℝ) / n - a| < r) (h2 : |((m + 1 : ℕ) : ℝ) / n - a| < r) :
    (f (fun t => t ^ p) n m ≤ f (fun t => t ^ p) n (m + 1) ↔ (m : ℝ) + 1 / 2 ≤ n * z) ∧
    (f (fun t => t ^ p) n (m + 1) ≤ f (fun t => t ^ p) n m ↔ n * z ≤ (m : ℝ) + 1 / 2) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  set h : ℝ := 1 / n with hh
  have hh0 : 0 < h := by positivity
  have hh4 : h ≤ 1 / 4 := by rw [hh]; gcongr
  set u : ℝ := ((m : ℝ) + 1 / 2) / n with hu
  have e1 : u - h / 2 = m / n := by rw [hu, hh]; field_simp; ring
  have e2 : u + h / 2 = ((m + 1 : ℕ) : ℝ) / n := by rw [hu, hh]; push_cast; field_simp; ring
  have hur : |u - a| < r := by
    rw [← e1] at h1
    rw [← e2] at h2
    rw [abs_lt] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hD : h * Dp p u h = Hp p (((m + 1 : ℕ) : ℝ) / n) h - Hp p (m / n) h := by
    rw [← e1, ← e2]
    refine Dp_mul hh0.le (by linarith [(hwin u hur).1]) ?_
    have := (hwin _ h2).2
    rw [← e2] at this
    linarith
  have hle : u ≤ z ↔ (m : ℝ) + 1 / 2 ≤ n * z := by rw [hu, div_le_iff₀ hn0, mul_comm]
  have hge : z ≤ u ↔ n * z ≤ (m : ℝ) + 1 / 2 := by rw [hu, le_div_iff₀ hn0, mul_comm]
  rw [f_le_iff p (by omega), f_le_iff p (by omega), ← hle, ← hge]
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
lemma nearest_rule {p a r z : ℝ} {n : ℕ} (hn : 4 ≤ n) (hr : 1 / (n : ℝ) < r / 2) (hwin : ∀ u, |u - a| < r → 1 / 2 < u ∧ u < 1)
    (hanti : StrictAntiOn (fun u => Dp p u (1 / n)) {u | |u - a| < r}) (hz : |z - a| < r) (hz0 : Dp p z (1 / n) = 0)
    (hconc : ∀ m, BestSize (fun t => t ^ p) n m → |(m : ℝ) / n - a| < r / 2) (m : ℕ) :
    BestSize (fun t => t ^ p) n m ↔ Nearest m (n * z) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hh4 : 1 / (n : ℝ) ≤ 1 / 4 := by gcongr
  -- the neighbours of a best size
  have near : ∀ m, BestSize (fun t => t ^ p) n m → 2 ≤ m ∧ m + 1 ≤ n ∧ |(m : ℝ) / n - a| < r ∧
      |((m + 1 : ℕ) : ℝ) / n - a| < r ∧ |((m - 1 : ℕ) : ℝ) / n - a| < r := by
    intro m hm
    have h1 := abs_lt.1 (hconc m hm)
    have hp : ((m + 1 : ℕ) : ℝ) / n = m / n + 1 / n := by push_cast; field_simp
    have hq : ((m - 1 : ℕ) : ℝ) / n = m / n - 1 / n := by push_cast [Nat.cast_sub hm.1]; field_simp
    have hpos : 0 < 1 / (n : ℝ) := by positivity
    have h2 : |(m : ℝ) / n - a| < r := by rw [abs_lt]; constructor <;> linarith [h1.1, h1.2]
    have h3 : |((m + 1 : ℕ) : ℝ) / n - a| < r := by rw [hp, abs_lt]; constructor <;> linarith [h1.1, h1.2]
    have h4 : |((m - 1 : ℕ) : ℝ) / n - a| < r := by rw [hq, abs_lt]; constructor <;> linarith [h1.1, h1.2]
    refine ⟨?_, ?_, h2, h3, h4⟩
    · have := (hwin _ h2).1
      rw [lt_div_iff₀ hn0] at this
      have : (1 : ℝ) < m := by linarith
      exact_mod_cast this
    · have := (hwin _ h3).2
      rw [div_lt_one hn0] at this
      exact_mod_cast this.le
  have fwd : ∀ m, BestSize (fun t => t ^ p) n m → Nearest m (n * z) := by
    intro m hm
    obtain ⟨h1, h2, h3, h4, h5⟩ := near m hm
    have s1 := (step_rule hn hwin hanti hz hz0 h3 h4).2.1 (hm.2.2 (m + 1) (by omega) h2)
    have h6 : m - 1 + 1 = m := by omega
    have s2 := (step_rule hn hwin hanti hz hz0 h5 (by rwa [h6])).1.1 (by rw [h6]; exact hm.2.2 (m - 1) (by omega) (by omega))
    push_cast [Nat.cast_sub hm.1] at s2
    unfold Nearest
    rw [abs_le]
    constructor <;> linarith
  refine ⟨fwd m, fun hm => ?_⟩
  obtain ⟨k, hk⟩ := exists_best (fun t => t ^ p) (by omega : 1 ≤ n)
  have hk' := fwd k hk
  obtain ⟨h1, h2, h3, h4, h5⟩ := near k hk
  have hm' := hm
  unfold Nearest at hk' hm'
  rw [abs_le] at hk' hm'
  have c1 : (m : ℝ) ≤ k + 1 := by linarith [hk'.1, hm'.2]
  have c2 : (k : ℝ) ≤ m + 1 := by linarith [hk'.2, hm'.1]
  have c1' : m ≤ k + 1 := by exact_mod_cast c1
  have c2' : k ≤ m + 1 := by exact_mod_cast c2
  have trans : f (fun t => t ^ p) n k ≤ f (fun t => t ^ p) n m → 1 ≤ m → m ≤ n → BestSize (fun t => t ^ p) n m :=
    fun h a b => ⟨a, b, fun j h1 h2 => (hk.2.2 j h1 h2).trans h⟩
  rcases (by omega : m = k ∨ m = k + 1 ∨ m = k - 1) with rfl | rfl | rfl
  · exact hk
  · refine trans ?_ (by omega) h2
    refine (step_rule hn hwin hanti hz hz0 h3 h4).1.2 ?_
    push_cast at hm'
    linarith [hm'.2]
  · refine trans ?_ (by omega) (by omega)
    have h6 : k - 1 + 1 = k := by omega
    have := (step_rule hn hwin hanti hz hz0 h5 (by rwa [h6])).2.2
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

end Three
