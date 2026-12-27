import Mathlib

/-!
# Boxes of parameters: statements about real numbers (Sections 3.4 to 3.7 of the paper)

`pt a d y` is the vector `(d, a - d, b - y, y)` of an independent set, `b = 1 - a`. It is affine in `(a, d, y)`, so
all statements on convex hulls are interpolations between points `(a, d, y)`. The convex set `C` is arbitrary here.
-/

namespace Turan5.Boxes

/-- The vector `(d, a - d, 1 - a - y, y)`. -/
def pt (a d y : ℝ) : Fin 4 → ℝ := ![d, a - d, 1 - a - y, y]

variable {C : Set (Fin 4 → ℝ)}

/-! ### Interpolation -/

/-- Interpolation between two points. -/
theorem ends (hC : Convex ℝ C) {a₀ d₀ y₀ a₁ d₁ y₁ a d y s : ℝ} (h₀ : pt a₀ d₀ y₀ ∈ C) (h₁ : pt a₁ d₁ y₁ ∈ C)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ha : a = (1 - s) * a₀ + s * a₁) (hd : d = (1 - s) * d₀ + s * d₁)
    (hy : y = (1 - s) * y₀ + s * y₁) : pt a d y ∈ C := by
  have h := hC h₀ h₁ (sub_nonneg.2 hs') hs (by ring)
  convert h using 1
  subst ha hd hy
  funext i
  fin_cases i <;> simp [pt] <;> ring

/-- A number of an interval is a mixture of the two ends. -/
theorem exists_mix {x₀ x₁ x : ℝ} (h₀ : x₀ ≤ x) (h₁ : x ≤ x₁) : ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ x = (1 - s) * x₀ + s * x₁ := by
  rcases eq_or_lt_of_le (h₀.trans h₁) with h | h
  · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  · have hp : 0 < x₁ - x₀ := by linarith
    refine ⟨(x - x₀) / (x₁ - x₀), div_nonneg (by linarith) hp.le, (div_le_one hp).2 (by linarith), ?_⟩
    have : (x - x₀) / (x₁ - x₀) * (x₁ - x₀) = x - x₀ := div_mul_cancel₀ _ hp.ne'
    linear_combination -this

/-- Interpolation in the height. -/
theorem strip (hC : Convex ℝ C) {a d y₀ y₁ y : ℝ} (h₀ : pt a d y₀ ∈ C) (h₁ : pt a d y₁ ∈ C) (h : y₀ ≤ y)
    (h' : y ≤ y₁) : pt a d y ∈ C := by
  obtain ⟨s, hs, hs', e⟩ := exists_mix h h'
  exact ends hC h₀ h₁ hs hs' (by ring) (by ring) e

/-- Interpolation along the supporting line. -/
theorem segment (hC : Convex ℝ C) {a κ c d₀ d₁ d y₀ y₁ y : ℝ} (h₀ : pt a d₀ y₀ ∈ C) (h₁ : pt a d₁ y₁ ∈ C)
    (e₀ : y₀ = κ * d₀ + c) (e₁ : y₁ = κ * d₁ + c) (e : y = κ * d + c) (h : d₀ ≤ d) (h' : d ≤ d₁) : pt a d y ∈ C := by
  obtain ⟨s, hs, hs', hd⟩ := exists_mix h h'
  exact ends hC h₀ h₁ hs hs' (by ring) hd (by rw [e, e₀, e₁, hd]; ring)

/-- The height `v` lies between the two affine functions of `a` with the values `y₀, Y₀` and `y₁, Y₁` at the ends. -/
def Between (a₀ a₁ y₀ y₁ Y₀ Y₁ a v : ℝ) : Prop :=
  ∀ s, 0 ≤ s → s ≤ 1 → a = (1 - s) * a₀ + s * a₁ → (1 - s) * y₀ + s * Y₀ ≤ v ∧ v ≤ (1 - s) * y₁ + s * Y₁

/-- Lines with a smaller slope and a smaller `r` give a lower bound for the height at the distance `d ≥ r`. -/
theorem height_le {κ κ' r r' d : ℝ} (h : κ' ≤ κ) (hκ : κ' ≤ 1) (hr : r' ≤ r) (hd : r ≤ d) :
    κ' * d + (1 - κ') * r' ≤ κ * d + (1 - κ) * r := by
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hd), mul_nonneg (sub_nonneg.2 hκ) (sub_nonneg.2 hr)]

/-- The same as an upper bound; here the larger slope is at most `1`. -/
theorem le_height {κ κ' r r' d : ℝ} (h : κ ≤ κ') (hκ : κ' ≤ 1) (hr : r ≤ r') (hd : r ≤ d) :
    κ * d + (1 - κ) * r ≤ κ' * d + (1 - κ') * r' := by
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hd), mul_nonneg (sub_nonneg.2 hκ) (sub_nonneg.2 hr)]

/-- Bounds for the height at a distance `d` that is an affine function of `a`. -/
theorem between_line {a₀ a₁ y₀ y₁ Y₀ Y₁ a r d₀ d₁ d κ κ₀ κ₁ r₀ r₁ : ℝ}
    (hd : ∀ s, a = (1 - s) * a₀ + s * a₁ → d = (1 - s) * d₀ + s * d₁)
    (hκ₀ : κ₀ ≤ κ) (hκ₁ : κ ≤ κ₁) (hκ : κ₁ ≤ 1) (hr₀ : r₀ ≤ r) (hr₁ : r ≤ r₁) (hrd : r ≤ d)
    (h1 : y₀ ≤ κ₀ * d₀ + (1 - κ₀) * r₀) (h2 : Y₀ ≤ κ₀ * d₁ + (1 - κ₀) * r₀)
    (h3 : κ₁ * d₀ + (1 - κ₁) * r₁ ≤ y₁) (h4 : κ₁ * d₁ + (1 - κ₁) * r₁ ≤ Y₁) :
    Between a₀ a₁ y₀ y₁ Y₀ Y₁ a (κ * d + (1 - κ) * r) := by
  intro s hs hs' ha
  have hs1 : 0 ≤ 1 - s := sub_nonneg.2 hs'
  have e := hd s ha
  constructor
  · refine le_trans ?_ (height_le hκ₀ (hκ₀.trans (hκ₁.trans hκ)) hr₀ hrd)
    rw [e]
    linarith [mul_le_mul_of_nonneg_left h1 hs1, mul_le_mul_of_nonneg_left h2 hs]
  · refine le_trans (le_height hκ₁ hκ hr₁ hrd) ?_
    rw [e]
    linarith [mul_le_mul_of_nonneg_left h3 hs1, mul_le_mul_of_nonneg_left h4 hs]

/-- The upper bound may be replaced by `y ≤ d`. -/
theorem Between.of_le {a₀ a₁ y₀ y₁ Y₀ Y₁ y₁' Y₁' a v d : ℝ} (h : Between a₀ a₁ y₀ y₁ Y₀ Y₁ a v)
    (hd : ∀ s, a = (1 - s) * a₀ + s * a₁ → d = (1 - s) * y₁' + s * Y₁') (hv : v ≤ d) :
    Between a₀ a₁ y₀ y₁' Y₀ Y₁' a v :=
  fun s hs hs' ha => ⟨(h s hs hs' ha).1, hv.trans_eq (hd s ha)⟩

/-- The points `(a, d, v)`, where `d` and the bounds for `v` are affine functions of `a`. -/
theorem band (hC : Convex ℝ C) {a₀ a₁ d₀ d₁ y₀ y₁ Y₀ Y₁ a d v : ℝ} (ha : a₀ ≤ a) (ha' : a ≤ a₁)
    (hd : ∀ s, a = (1 - s) * a₀ + s * a₁ → d = (1 - s) * d₀ + s * d₁)
    (hv : Between a₀ a₁ y₀ y₁ Y₀ Y₁ a v)
    (p₀ : pt a₀ d₀ y₀ ∈ C) (p₁ : pt a₀ d₀ y₁ ∈ C) (q₀ : pt a₁ d₁ Y₀ ∈ C) (q₁ : pt a₁ d₁ Y₁ ∈ C) : pt a d v ∈ C := by
  obtain ⟨s, hs, hs', e⟩ := exists_mix ha ha'
  obtain ⟨h, h'⟩ := hv s hs hs' e
  exact strip hC (ends hC p₀ q₀ hs hs' e (hd s e) rfl) (ends hC p₁ q₁ hs hs' e (hd s e) rfl) h h'

/-! ### The left witness -/

/-- Lemma 3.8 for the left witness. -/
theorem left_hull (hC : Convex ℝ C) {a₀ a₁ r₀ r₁ y₀ y₁ Y₀ Y₁ a r κ d : ℝ} (ha : a₀ ≤ a) (ha' : a ≤ a₁)
    (hr : r₀ ≤ r) (hr' : r ≤ r₁)
    (hv : Between a₀ a₁ y₀ y₁ Y₀ Y₁ a (κ * ((1 - a) / 4) + (1 - κ) * r)) (hd : r ≤ d) (hd' : d ≤ (1 - a) / 4)
    (p₁ : pt a₀ r₀ r₀ ∈ C) (p₂ : pt a₀ r₁ r₁ ∈ C) (p₃ : pt a₀ ((1 - a₀) / 4) y₀ ∈ C) (p₄ : pt a₀ ((1 - a₀) / 4) y₁ ∈ C)
    (q₁ : pt a₁ r₀ r₀ ∈ C) (q₂ : pt a₁ r₁ r₁ ∈ C) (q₃ : pt a₁ ((1 - a₁) / 4) Y₀ ∈ C) (q₄ : pt a₁ ((1 - a₁) / 4) Y₁ ∈ C) :
    pt a d (κ * d + (1 - κ) * r) ∈ C := by
  obtain ⟨s, hs, hs', e⟩ := exists_mix ha ha'
  obtain ⟨u, hu, hu', f⟩ := exists_mix hr hr'
  have h1 : pt a r r ∈ C :=
    ends hC (ends hC p₁ p₂ hu hu' (a := a₀) (by ring) f f) (ends hC q₁ q₂ hu hu' (a := a₁) (by ring) f f) hs hs' e
      (by ring) (by ring)
  have h2 : pt a ((1 - a) / 4) (κ * ((1 - a) / 4) + (1 - κ) * r) ∈ C :=
    band hC ha ha' (fun s hs => by rw [hs]; ring) hv p₃ p₄ q₃ q₄
  exact segment hC h1 h2 (by ring) rfl rfl hd hd'

/-- Case (b) in the proof of Lemma 3.15: the left witness if `d₀ ≥ 0.03 a`. -/
theorem left_hull_b (hC : Convex ℝ C) {a₀ a₁ y₀ y₁ Y₀ Y₁ z₀ z₁ Z₀ Z₁ a r κ d : ℝ} (ha : a₀ ≤ a) (ha' : a ≤ a₁)
    (hv : Between a₀ a₁ y₀ y₁ Y₀ Y₁ a (κ * (3 / 100 * a) + (1 - κ) * r))
    (hw : Between a₀ a₁ z₀ z₁ Z₀ Z₁ a (κ * ((1 - a) / 4) + (1 - κ) * r)) (hd : 3 / 100 * a ≤ d) (hd' : d ≤ (1 - a) / 4)
    (p₁ : pt a₀ (3 / 100 * a₀) y₀ ∈ C) (p₂ : pt a₀ (3 / 100 * a₀) y₁ ∈ C)
    (p₃ : pt a₀ ((1 - a₀) / 4) z₀ ∈ C) (p₄ : pt a₀ ((1 - a₀) / 4) z₁ ∈ C)
    (q₁ : pt a₁ (3 / 100 * a₁) Y₀ ∈ C) (q₂ : pt a₁ (3 / 100 * a₁) Y₁ ∈ C)
    (q₃ : pt a₁ ((1 - a₁) / 4) Z₀ ∈ C) (q₄ : pt a₁ ((1 - a₁) / 4) Z₁ ∈ C) :
    pt a d (κ * d + (1 - κ) * r) ∈ C :=
  segment hC (band hC ha ha' (fun s hs => by rw [hs]; ring) hv p₁ p₂ q₁ q₂)
    (band hC ha ha' (fun s hs => by rw [hs]; ring) hw p₃ p₄ q₃ q₄) rfl rfl rfl hd hd'

/-! ### The right witness -/

/-- The point of the right witness for a high intercept. -/
noncomputable def ptH (a e f v : ℝ) : Fin 4 → ℝ := pt a ((1 - f) * ((1 - a) / 4) + f * (a - e)) ((1 - f) * v + f * (1 - a))

/-- The point of the right witness for a low intercept. -/
noncomputable def ptL (a z f v : ℝ) : Fin 4 → ℝ := pt a ((1 - f) * ((1 - a) / 4) + f * a) ((1 - f) * v + f * (1 - a - z))

/-- Lemma 3.8 for the right witness and a high intercept. -/
theorem right_hull_high (hC : Convex ℝ C) {a₀ a₁ e₀ e₁ f₀ f₁ y₀ y₁ Y₀ Y₁ a e f v : ℝ} (ha : a₀ ≤ a) (ha' : a ≤ a₁)
    (he : e₀ ≤ e) (he' : e ≤ e₁) (hf : f₀ ≤ f) (hf' : f ≤ f₁) (h1 : f ≤ 1)
    (hv : Between a₀ a₁ y₀ y₁ Y₀ Y₁ a v)
    (p : ∀ y, y = y₀ ∨ y = y₁ → ∀ e, e = e₀ ∨ e = e₁ → ∀ f, f = f₀ ∨ f = f₁ → ptH a₀ e f y ∈ C)
    (q : ∀ y, y = Y₀ ∨ y = Y₁ → ∀ e, e = e₀ ∨ e = e₁ → ∀ f, f = f₀ ∨ f = f₁ → ptH a₁ e f y ∈ C) :
    ptH a e f v ∈ C := by
  obtain ⟨s, hs, hs', es⟩ := exists_mix ha ha'
  obtain ⟨u, hu, hu', eu⟩ := exists_mix he he'
  obtain ⟨w, hw, hw', ew⟩ := exists_mix hf hf'
  have key : ∀ a' y, (∀ e, e = e₀ ∨ e = e₁ → ∀ f, f = f₀ ∨ f = f₁ → ptH a' e f y ∈ C) → ptH a' e f y ∈ C := by
    intro a' y H
    have h2 : ∀ e, e = e₀ ∨ e = e₁ → ptH a' e f y ∈ C := fun e he =>
      ends hC (H e he f₀ (.inl rfl)) (H e he f₁ (.inr rfl)) hw hw' (by ring) (by rw [ew]; ring) (by rw [ew]; ring)
    exact ends hC (h2 e₀ (.inl rfl)) (h2 e₁ (.inr rfl)) hu hu' (by ring) (by rw [eu]; ring) (by ring)
  obtain ⟨h, h'⟩ := hv s hs hs' es
  have h1' : 0 ≤ 1 - f := sub_nonneg.2 h1
  refine strip hC (ends hC (key a₀ y₀ (p _ (.inl rfl))) (key a₁ Y₀ (q _ (.inl rfl))) hs hs' es (by rw [es]; ring) rfl)
    (ends hC (key a₀ y₁ (p _ (.inr rfl))) (key a₁ Y₁ (q _ (.inr rfl))) hs hs' es (by rw [es]; ring) rfl) ?_ ?_
  · rw [es]; linarith [mul_le_mul_of_nonneg_left h h1']
  · rw [es]; linarith [mul_le_mul_of_nonneg_left h' h1']

/-- Lemma 3.8 for the right witness and a low intercept. -/
theorem right_hull_low (hC : Convex ℝ C) {a₀ a₁ z₀ z₁ f₀ f₁ y₀ y₁ Y₀ Y₁ a z f v : ℝ} (ha : a₀ ≤ a) (ha' : a ≤ a₁)
    (hz : z₀ ≤ z) (hz' : z ≤ z₁) (hf : f₀ ≤ f) (hf' : f ≤ f₁) (h0 : 0 ≤ f) (h1 : f ≤ 1)
    (hv : Between a₀ a₁ y₀ y₁ Y₀ Y₁ a v)
    (p₀ : ∀ f, f = f₀ ∨ f = f₁ → ptL a₀ z₁ f y₀ ∈ C) (p₁ : ∀ f, f = f₀ ∨ f = f₁ → ptL a₀ z₀ f y₁ ∈ C)
    (q₀ : ∀ f, f = f₀ ∨ f = f₁ → ptL a₁ z₁ f Y₀ ∈ C) (q₁ : ∀ f, f = f₀ ∨ f = f₁ → ptL a₁ z₀ f Y₁ ∈ C) :
    ptL a z f v ∈ C := by
  obtain ⟨s, hs, hs', es⟩ := exists_mix ha ha'
  obtain ⟨w, hw, hw', ew⟩ := exists_mix hf hf'
  have key : ∀ a' z' y, (∀ f, f = f₀ ∨ f = f₁ → ptL a' z' f y ∈ C) → ptL a' z' f y ∈ C := fun a' z' y H =>
    ends hC (H f₀ (.inl rfl)) (H f₁ (.inr rfl)) hw hw' (by ring) (by rw [ew]; ring) (by rw [ew]; ring)
  obtain ⟨h, h'⟩ := hv s hs hs' es
  have h1' : 0 ≤ 1 - f := sub_nonneg.2 h1
  refine strip hC (ends hC (key _ _ _ p₀) (key _ _ _ q₀) hs hs' es (by rw [es]; ring) rfl)
    (ends hC (key _ _ _ p₁) (key _ _ _ q₁) hs hs' es (by rw [es]; ring) rfl) ?_ ?_
  · rw [es]; linarith [mul_le_mul_of_nonneg_left h h1', mul_le_mul_of_nonneg_left hz' h0]
  · rw [es]; linarith [mul_le_mul_of_nonneg_left h' h1', mul_le_mul_of_nonneg_left hz h0]

/-! ### The slope (Lemma 3.7)

Both cases have the form `κ (a - e - r) = 1 - a - z - r` with `z = 0` or `e = 0`. Only `0 ≤ κ ≤ 1` is used, and no
monotonicity of the quotient. -/

/-- Lower bound for the slope. -/
theorem slope_ge {κ k a e z r a₁ e₀ z₁ r₁ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (ha : a ≤ a₁) (he : e₀ ≤ e) (hz : z ≤ z₁)
    (hr : r ≤ r₁) (h : κ * (a - e - r) = 1 - a - z - r) (hM : 0 < a₁ - e₀ - r₁)
    (hk : k * (a₁ - e₀ - r₁) ≤ 1 - a₁ - z₁ - r₁) : k ≤ κ := by
  refine le_of_mul_le_mul_right (hk.trans ?_) hM
  linarith [mul_nonneg h0 (sub_nonneg.2 ha), mul_nonneg h0 (sub_nonneg.2 he),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hr)]

/-- Upper bound for the slope. -/
theorem slope_le {κ k a e z r a₀ e₁ z₀ r₀ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (ha : a₀ ≤ a) (he : e ≤ e₁) (hz : z₀ ≤ z)
    (hr : r₀ ≤ r) (h : κ * (a - e - r) = 1 - a - z - r) (hM : 0 < a₀ - e₁ - r₀)
    (hk : 1 - a₀ - z₀ - r₀ ≤ k * (a₀ - e₁ - r₀)) : κ ≤ k := by
  refine le_of_mul_le_mul_right (le_trans ?_ hk) hM
  linarith [mul_nonneg h0 (sub_nonneg.2 ha), mul_nonneg h0 (sub_nonneg.2 he),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hr)]

/-! ### The rows (Lemma 3.6) -/

/-- The second row. -/
theorem row_two {κ k r r₁ d y : ℝ} (h : κ ≤ k) (hk : k ≤ 1) (hr : r ≤ r₁) (hy : y ≤ d)
    (hl : y ≤ κ * d + (1 - κ) * r) : y ≤ k * d + (1 - k) * r₁ := by
  have h1 := mul_le_mul_of_nonneg_left hr (sub_nonneg.2 hk)
  rcases le_total r d with hd | hd
  · linarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hd)]
  · linarith [mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 hd)]

/-- The third row for a high intercept. -/
theorem row_three_high {κ k r e e₁ a d y : ℝ} (h0 : 0 ≤ k) (h : k ≤ κ) (he : e ≤ e₁) (hy : y ≤ 1 - a)
    (hl : y ≤ κ * d + (1 - κ) * r) (hκ : κ * (a - e) + (1 - κ) * r = 1 - a) :
    k * (a - d) + y ≤ 1 - a + k * e₁ := by
  have h1 := mul_le_mul_of_nonneg_left he h0
  rcases le_total e (a - d) with hd | hd
  · linarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hd)]
  · linarith [mul_nonneg h0 (sub_nonneg.2 hd)]

/-- The third row for a low intercept. -/
theorem row_three_low {κ k r z z₀ a d y : ℝ} (h : k ≤ κ) (hz : z₀ ≤ z) (hd : d ≤ a)
    (hl : y ≤ κ * d + (1 - κ) * r) (hκ : κ * a + (1 - κ) * r = 1 - a - z) :
    k * (a - d) + y ≤ 1 - a - z₀ := by
  linarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hd)]

end Turan5.Boxes
