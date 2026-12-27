import Three.Exact.Basic

/-! # Strictly convex functions with `φ(0) = 0`, and the function `F φ` -/

namespace Three.Exact

open Finset

variable {φ : ℝ → ℝ}

/-- `φ(t) / t` is nondecreasing. -/
theorem superlinear (h : StrictAdmissible φ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    φ s * t ≤ φ t * s := by
  rcases hs.eq_or_lt with rfl | hs0
  · simp [h.zero]
  have ht0 : 0 < t := hs0.trans_le hst
  have := h.convex.convexOn.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    (⟨ht0.le, ht⟩ : t ∈ Set.Icc (0 : ℝ) 1)
    (by rw [sub_nonneg, div_le_one ht0]; exact hst : 0 ≤ 1 - s / t) (by positivity : 0 ≤ s / t)
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, h.zero, div_mul_cancel₀ _ ht0.ne'] at this
  calc φ s * t ≤ s / t * φ t * t := mul_le_mul_of_nonneg_right this ht0.le
    _ = φ t * s := by field_simp

theorem pos (h : StrictAdmissible φ) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : 0 < φ t := by
  have := h.convex.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    (⟨h0.le, h1⟩ : t ∈ Set.Icc (0 : ℝ) 1) h0.ne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, h.zero] at this
  have h2 := h.nonneg (1 / 2 * t) ⟨by positivity, by linarith⟩
  linarith

theorem strictMono (h : StrictAdmissible φ) : StrictMonoOn φ (Set.Icc 0 1) := by
  intro s hs t ht hst
  have ht0 : 0 < t := hs.1.trans_lt hst
  have h1 := superlinear h hs.1 hst.le ht.2
  have h2 := pos h ht0 ht.2
  by_contra hc
  nlinarith

theorem admissible (h : StrictAdmissible φ) : Admissible φ :=
  ⟨h.convex.convexOn, (strictMono h).monotoneOn, h.zero⟩

theorem mono (h : StrictAdmissible φ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    φ s ≤ φ t := (admissible h).mono ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst

theorem F_le (h : StrictAdmissible φ) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    F φ a ≤ 3 * (1 - a) * φ 1 := by
  unfold F
  have e1 := superlinear h (sub_nonneg.2 h1) (by linarith) le_rfl
  have e2 := mono h h0 h1 le_rfl
  have p1 := (pos h one_pos le_rfl).le
  have e3 : a ^ 2 * φ (1 - a) ≤ 1 * (φ 1 * (1 - a)) :=
    mul_le_mul (by nlinarith) (by linarith) (h.nonneg _ ⟨by linarith, by linarith⟩) one_pos.le
  have e4 : 2 * a * (1 - a) * φ a ≤ 2 * (1 - a) * φ 1 := by
    have : a * φ a ≤ 1 * φ 1 := mul_le_mul h1 e2 (h.nonneg _ ⟨h0, h1⟩) one_pos.le
    nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 h1)]
  linarith

theorem F_bddAbove (h : StrictAdmissible φ) : BddAbove (F φ '' Set.Icc 0 1) := by
  refine ⟨3 * φ 1, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  have := F_le h ha.1 ha.2
  have p1 := (pos h one_pos le_rfl).le
  nlinarith [mul_nonneg ha.1 p1]

theorem F_le_M (h : StrictAdmissible φ) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : F φ a ≤ M φ :=
  le_csSup (F_bddAbove h) ⟨a, ⟨h0, h1⟩, rfl⟩

theorem M_pos (h : StrictAdmissible φ) : 0 < M φ := by
  refine lt_of_lt_of_le ?_ (F_le_M h (a := 1 / 2) (by norm_num) (by norm_num))
  have := pos h (t := 1 / 2) (by norm_num) (by norm_num)
  unfold F
  norm_num
  linarith

/-- `F φ` comes close to `M φ`. -/
theorem exists_near {e : ℝ} (he : 0 < e) :
    ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ M φ - e < F φ a := by
  obtain ⟨_, ⟨a, ha, rfl⟩, h1⟩ := exists_lt_of_lt_csSup
    ((Set.nonempty_Icc.2 zero_le_one).image (F φ)) (sub_lt_self (M φ) he)
  exact ⟨a, ha.1, ha.2, h1⟩

/-- The slopes on `[0, 1 - c]` are at most `φ(1) / c`. -/
theorem slope_le (h : StrictAdmissible φ) {c s t : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1 - c) : φ t - φ s ≤ φ 1 / c * (t - s) := by
  rcases hst.eq_or_lt with rfl | hst'
  · simp
  have h1 := h.convex.convexOn.slope_mono_adjacent (x := s) (y := t) (z := 1)
    ⟨hs, by linarith⟩ ⟨zero_le_one, le_rfl⟩ hst' (by linarith)
  have h2 : (φ 1 - φ t) / (1 - t) ≤ φ 1 / c := by
    have := h.nonneg t ⟨by linarith, by linarith⟩
    exact div_le_div₀ (pos h one_pos le_rfl).le (by linarith) hc (by linarith)
  have h3 := h1.trans h2
  rwa [div_le_iff₀ (by linarith)] at h3

/-- `φ` has slopes at most `p` on `[0, ρ]`. -/
def Slope (φ : ℝ → ℝ) (ρ p : ℝ) : Prop :=
  ∀ s t, 0 ≤ s → s ≤ t → t ≤ ρ → φ t - φ s ≤ p * (t - s)

/-- A slope to the right bounds the slopes on `[0, u]`. -/
theorem slope_of (h : StrictAdmissible φ) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    Slope φ u ((φ v - φ u) / (v - u)) := by
  intro s t hs hst ht
  rcases hst.eq_or_lt with rfl | hst'
  · simp
  have h1 := h.convex.convexOn.slope_mono_adjacent (x := s) (y := t) (z := v)
    ⟨hs, by linarith⟩ ⟨by linarith, hv⟩ hst' (by linarith)
  have h2 : (φ v - φ t) / (v - t) ≤ (φ v - φ u) / (v - u) := by
    rcases ht.eq_or_lt with rfl | ht'
    · exact le_rfl
    have := h.convex.convexOn.secant_mono_aux3 (x := t) (y := u) (z := v)
      ⟨by linarith, by linarith⟩ ⟨by linarith, hv⟩ ht' huv
    exact this
  have h3 := h1.trans h2
  rwa [div_le_iff₀ (by linarith)] at h3

/-- A slope to the left bounds the slopes on `[v, 1]` from below. -/
theorem slope_ge (h : StrictAdmissible φ) {u v s t : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ s)
    (hst : s ≤ t) (ht : t ≤ 1) : (φ v - φ u) / (v - u) * (t - s) ≤ φ t - φ s := by
  rcases hst.eq_or_lt with rfl | hst'
  · simp
  have h1 := h.convex.convexOn.slope_mono_adjacent (x := u) (y := s) (z := t)
    ⟨hu, by linarith⟩ ⟨by linarith, ht⟩ (by linarith) hst'
  have h2 : (φ v - φ u) / (v - u) ≤ (φ s - φ u) / (s - u) := by
    rcases hv.eq_or_lt with rfl | hv'
    · exact le_rfl
    exact h.convex.convexOn.secant_mono_aux2 (x := u) (y := v) (z := s)
      ⟨hu, by linarith⟩ ⟨by linarith, by linarith⟩ huv hv'
  have h3 := h2.trans h1
  rwa [le_div_iff₀ (by linarith)] at h3

end Three.Exact
