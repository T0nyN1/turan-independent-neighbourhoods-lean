import Powers.High.Defs

/-!
# The scalar inequalities: reduction to polynomials on boxes

`b = 1 - a`, `c = 2 a - 1`. In `one` the bound is concave in `a - X - Z`, in `two` it is monotone in `Z`; `three` is written in the
variables `v = (a - X - Z) / c` and `Z`, multiplied by `3 (a - y₁)`, so that there is no denominator.
-/

namespace Powers.Band

open Powers.High

/-- `m c = a - b B` -/
noncomputable def qq (a B : ℝ) : ℝ := a - (1 - a) * B

/-- `(a - y₁) (q + l₁ a - l₂ b)` -/
noncomputable def DK (a B y₁ : ℝ) : ℝ := (a - y₁) * (qq a B + 33 / 100 * B * a) - qq a B * (1 - a)

/-- `(a - y₁) (γ₁ - ω₁)` -/
noncomputable def DG (a B y₁ v Z : ℝ) : ℝ := qq a B * Z - (a - y₁) * (33 / 100 * B * (Z + (2 * a - 1) * v) + qq a B * v)

/-- `three`, multiplied by `3 (a - y₁)` -/
noncomputable def E3 (a B y₁ v Z : ℝ) : ℝ :=
  3 * ((a - Z - (2 * a - 1) * v) * (a - Z - (2 * a - 1) * v) * Z * (DK a B y₁ + 2 * DG a B y₁ v Z) - a * a * (1 - a) * DG a B y₁ v Z) +
    qq a B * Z * Z * Z * (1 - v) * (a - y₁)

/-- the inner factor of `one` for `X + Z = a` -/
def T1 (a δ Z : ℝ) : ℝ := 2 * a - 1 + δ * (a - 2 * (a - Z))

/-- `one` for `X + Z = a` -/
def V0 (a δ Z : ℝ) : ℝ :=
  3 * a * (1 - a) * (a - δ * (a - Z)) - 3 * (a - Z) * Z * T1 a δ Z + (1 - a) * (1 - a) * (1 - a) - Z * Z * Z

/-- its derivative -/
def V1 (a δ Z : ℝ) : ℝ := 3 * Z * T1 a δ Z + 6 * (a - Z) * Z * (1 - δ) - 3 * a * (1 - a) * (1 - δ)

/-- `two` for `Z = b - u (b - y₁)`, `X = u (a - y₁)`; here `M = a - δ (a - y₀)` -/
def V2 (a δ M y₁ u : ℝ) : ℝ :=
  3 * a * (1 - a) * M - 3 * (u * (a - y₁)) * (1 - a - u * (1 - a - y₁)) *
      (M - (1 - δ) * (1 - u * (a - y₁) - (1 - a - u * (1 - a - y₁))) - δ * (1 - a - (1 - a - u * (1 - a - y₁)))) +
    (1 - a) * (1 - a) * (1 - a) - (1 - a - u * (1 - a - y₁)) * (1 - a - u * (1 - a - y₁)) * (1 - a - u * (1 - a - y₁))

theorem vee_eq (a δ X Z : ℝ) :
    vee a δ (X + Z - δ * X) X Z = V0 a δ Z + (a - X - Z) * V1 a δ Z - 6 * Z * (1 - δ) * (a - X - Z) ^ 2 := by
  unfold vee V0 V1 T1; ring

theorem one_of {a δ Λ' y₀ X Z : ℝ} (hδ1 : δ < 1) (hZ : 0 ≤ Z) (ht : X + Z ≤ a)
    (h : a - δ * (a - y₀) ≤ X + Z - δ * X) (h0 : V0 a δ Z ≤ Λ')
    (h1 : 0 ≤ (1 - δ) * (Λ' - V0 a δ Z) - δ * (Z - y₀) * V1 a δ Z) : vee a δ (X + Z - δ * X) X Z ≤ Λ' := by
  rw [vee_eq]
  have ht0 : 0 ≤ a - X - Z := by linarith
  have hd : 0 < 1 - δ := by linarith
  have h2 : (1 - δ) * (a - X - Z) ≤ δ * (Z - y₀) := by linarith
  have h3 : 0 ≤ 6 * Z * (1 - δ) * (a - X - Z) ^ 2 := by positivity
  rcases le_or_gt (V1 a δ Z) 0 with h4 | h4
  · have := mul_nonpos_of_nonneg_of_nonpos ht0 h4
    linarith
  · have h5 := mul_le_mul_of_nonneg_right h2 h4.le
    have h6 : 0 ≤ (1 - δ) * (Λ' - V0 a δ Z - (a - X - Z) * V1 a δ Z) := by linarith
    have h7 := nonneg_of_mul_nonneg_right h6 hd
    linarith

theorem two_of {a δ Λ' y₀ y₁ X Z : ℝ} (hc : 0 < 2 * a - 1) (hδ0 : 0 ≤ δ) (hy₀ : 0 ≤ y₀) (hy₁ : 0 ≤ y₁) (hy₁b : y₁ < 1 - a)
    (small : δ * (a - y₀) ≤ 2 * a - 1) (hX : 0 ≤ X) (hs : X + Z ≤ a) (h : (2 * a - 1) * X ≤ (X + Z - (1 - a)) * (a - y₁))
    (h2 : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → V2 a δ (a - δ * (a - y₀)) y₁ u ≤ Λ') : vee a δ (a - δ * (a - y₀)) X Z ≤ Λ' := by
  have hD : 0 < a - y₁ := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u * (a - y₁) = X := ⟨X / (a - y₁), div_mul_cancel₀ _ hD.ne'⟩
  have hu0 : 0 ≤ u := nonneg_of_mul_nonneg_left (by rw [hu]; exact hX) hD
  have hu1 : u ≤ 1 := by
    have h3 : (2 * a - 1) * X ≤ (2 * a - 1) * (a - y₁) := h.trans (mul_le_mul_of_nonneg_right (by linarith) hD.le)
    have h4 := le_of_mul_le_mul_left h3 hc
    rw [← hu] at h4
    exact le_of_mul_le_mul_right (by linarith) hD
  obtain ⟨W, hW⟩ : ∃ W, W = 1 - a - u * (1 - a - y₁) := ⟨_, rfl⟩
  have hWZ : W ≤ Z := by
    have h3 : (a - y₁) * W ≤ (a - y₁) * Z := by
      rw [hW]
      have : u * (a - y₁) * (1 - a - y₁) = X * (1 - a - y₁) := by rw [hu]
      linarith
    exact le_of_mul_le_mul_left h3 hD
  have hWy : y₁ ≤ W := by
    have := mul_le_mul_of_nonneg_right hu1 (show 0 ≤ 1 - a - y₁ by linarith)
    rw [hW]; linarith
  have key : 0 ≤ (1 - δ) * (X - (1 - a)) - δ * (1 - a - y₀) + Z + W := by
    have h3 : (1 - δ) * (X - (1 - a)) - δ * (1 - a - y₀) + W = u * (2 * a - 1 - δ * (a - y₀)) + δ * y₀ * (1 - u) + δ * u * y₁ := by
      rw [hW, ← hu]; ring
    have h4 : 0 ≤ u * (2 * a - 1 - δ * (a - y₀)) := mul_nonneg hu0 (by linarith)
    have h5 : 0 ≤ δ * y₀ * (1 - u) := mul_nonneg (mul_nonneg hδ0 hy₀) (by linarith)
    have h6 : 0 ≤ δ * u * y₁ := by positivity
    linarith
  have h7 := h2 u hu0 hu1
  have h8 : V2 a δ (a - δ * (a - y₀)) y₁ u = vee a δ (a - δ * (a - y₀)) X W := by
    rw [← hu, hW]; unfold V2 vee; ring
  have h9 : vee a δ (a - δ * (a - y₀)) X W - vee a δ (a - δ * (a - y₀)) X Z =
      3 * X * ((Z - W) * ((1 - δ) * (X - (1 - a)) - δ * (1 - a - y₀) + Z + W)) + (Z - W) * (Z ^ 2 + Z * W + W ^ 2) := by
    unfold vee; ring
  have h10 : 0 ≤ 3 * X * ((Z - W) * ((1 - δ) * (X - (1 - a)) - δ * (1 - a - y₀) + Z + W)) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) key)
  have hW0 : 0 ≤ W := hy₁.trans hWy
  have hZ0 : 0 ≤ Z := hW0.trans hWZ
  have h11 : 0 ≤ (Z - W) * (Z ^ 2 + Z * W + W ^ 2) := mul_nonneg (by linarith) (by positivity)
  linarith

theorem three_of {a B y₁ X Z v m l₂ : ℝ} (hD : 0 < a - y₁) (hv : (2 * a - 1) * v = a - X - Z) (hm : m * (2 * a - 1) = qq a B)
    (hl : l₂ * (a - y₁) = qq a B) (h : 0 ≤ E3 a B y₁ v Z) :
    a ^ 2 * (1 - a) * gee a m (33 / 100 * B) l₂ X Z ≤
      X ^ 2 * Z * (m * (2 * a - 1) + 33 / 100 * B * a - l₂ * (1 - a) + 2 * gee a m (33 / 100 * B) l₂ X Z) +
        m / 3 * Z ^ 3 * (X + Z - (1 - a)) := by
  have hX : X = a - Z - (2 * a - 1) * v := by linarith
  have hG : DG a B y₁ v Z = (a - y₁) * gee a m (33 / 100 * B) l₂ X Z := by
    unfold DG gee
    have h1 : m * (a - X - Z) = qq a B * v := by rw [← hv, ← hm]; ring
    rw [h1, ← hl, hX]; ring
  have hK : DK a B y₁ = (a - y₁) * (m * (2 * a - 1) + 33 / 100 * B * a - l₂ * (1 - a)) := by
    unfold DK; rw [hm]
    have : qq a B * (1 - a) = l₂ * (a - y₁) * (1 - a) := by rw [hl]
    rw [this]; ring
  have h3 : qq a B * (1 - v) = m * (X + Z - (1 - a)) := by
    rw [← hm]
    have : m * (2 * a - 1) * (1 - v) = m * ((2 * a - 1) - (2 * a - 1) * v) := by ring
    rw [this, hv]; ring
  have h4 : E3 a B y₁ v Z = (a - y₁) * (3 * (X ^ 2 * Z * (m * (2 * a - 1) + 33 / 100 * B * a - l₂ * (1 - a) +
      2 * gee a m (33 / 100 * B) l₂ X Z) + m / 3 * Z ^ 3 * (X + Z - (1 - a)) - a ^ 2 * (1 - a) * gee a m (33 / 100 * B) l₂ X Z)) := by
    have h5 : qq a B * Z * Z * Z * (1 - v) * (a - y₁) = Z * Z * Z * (a - y₁) * (qq a B * (1 - v)) := by ring
    unfold E3
    rw [h5, h3, hG, hK, ← hX]; ring
  rw [h4] at h
  have := nonneg_of_mul_nonneg_right h hD
  linarith

/-- The scalar inequalities from polynomial inequalities on boxes. -/
theorem good_of {a B δ Λ y₀ y₁ η : ℝ} (ha : 1 / 2 ≤ a) (ha1 : a < 1) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hB : 1 - B ≤ 4 * (2 * a - 1))
    (hδ1 : δ < 1) (hδ0 : 0 ≤ δ) (hδ : 1 / 2 < a → 0 < δ) (hΛ : a = 1 / 2 → 1 / 2 + η ≤ Λ) (hy₀ : 0 ≤ y₀) (hy₀b : y₀ < 1 - a) (hy₁ : 0 ≤ y₁)
    (hy₁b : y₁ < 1 - a) (hl : 10 * y₁ ≤ 9 * a) (small : 0 ≤ 2 * a - 1 - δ * (a - y₀)) (corner : 0 ≤ DK a B y₁)
    (one : ∀ Z : ℝ, y₀ ≤ Z → Z ≤ 1 - a → 0 ≤ Λ - η - V0 a δ Z ∧ 0 ≤ (1 - δ) * (Λ - η - V0 a δ Z) - δ * (Z - y₀) * V1 a δ Z)
    (two : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ Λ - η - V2 a δ (a - δ * (a - y₀)) y₁ u)
    (three : ∀ v Z : ℝ, 0 ≤ v → v ≤ 1 → 0 ≤ Z → Z ≤ y₁ + v * (1 - a - y₁) → 0 ≤ E3 a B y₁ v Z) :
    ∃ m l₁ l₂ : ℝ, 0 ≤ l₁ ∧ 3 * l₁ ≤ (1 - 1 / 100) * B ∧ m ≤ 10 ∧ 0 ≤ l₂ ∧ l₂ ≤ 10 ∧ Good a B δ Λ y₀ y₁ m l₁ l₂ η := by
  have hD : 0 < a - y₁ := by linarith
  have hq0 : 0 ≤ qq a B := by
    unfold qq
    have := mul_le_mul_of_nonneg_left hB1 (show 0 ≤ 1 - a by linarith)
    linarith
  have hqa : qq a B ≤ a := by
    unfold qq
    have : 0 ≤ (1 - a) * B := mul_nonneg (by linarith) hB0
    linarith
  obtain ⟨m, hm, hm0, hm1⟩ : ∃ m, m * (2 * a - 1) = qq a B ∧ 0 ≤ m ∧ m ≤ 10 := by
    rcases ha.eq_or_lt with h | h
    · refine ⟨1, ?_, by norm_num, by norm_num⟩
      have : B = 1 := le_antisymm hB1 (by rw [← h] at hB; linarith)
      unfold qq; rw [this, ← h]; norm_num
    · have hc : 0 < 2 * a - 1 := by linarith
      refine ⟨qq a B / (2 * a - 1), div_mul_cancel₀ _ hc.ne', div_nonneg hq0 hc.le, ?_⟩
      rw [div_le_iff₀ hc]
      unfold qq
      have h1 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 1 - a by linarith)
      have h2 := mul_le_mul_of_nonneg_right (show 1 - a ≤ 1 by linarith) (show 0 ≤ 4 * (2 * a - 1) by linarith)
      linarith
  obtain ⟨l₂, hl₂⟩ : ∃ l₂, l₂ * (a - y₁) = qq a B := ⟨qq a B / (a - y₁), div_mul_cancel₀ _ hD.ne'⟩
  have hl0 : 0 ≤ l₂ := nonneg_of_mul_nonneg_left (by rw [hl₂]; exact hq0) hD
  have hl1 : l₂ ≤ 10 := le_of_mul_le_mul_right (by rw [hl₂]; linarith) hD
  refine ⟨m, 33 / 100 * B, l₂, by positivity, by linarith, hm1, hl0, hl1, hδ0, hy₀, hy₁, hy₁b.le, hm, hm0, by rw [hm, hl₂], by linarith, ?_,
    ?_, ?_, ?_⟩
  · have h1 : DK a B y₁ = (a - y₁) * (m * (2 * a - 1) + 33 / 100 * B * a - l₂ * (1 - a)) := by
      unfold DK; rw [hm]
      have : qq a B * (1 - a) = l₂ * (a - y₁) * (1 - a) := by rw [hl₂]
      rw [this]; ring
    rw [h1] at corner
    have := nonneg_of_mul_nonneg_right corner hD
    linarith
  · intro X Z hX hZ hZb hs h
    rcases ha.eq_or_lt with ha2 | ha2
    · have hδz : δ = 0 := by
        have h1 : δ * (a - y₀) ≤ 0 := by rw [← ha2] at small ⊢; linarith
        by_contra h2
        have h3 : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm h2)
        have := mul_pos h3 (show 0 < a - y₀ by linarith)
        linarith
      have h1 := hΛ ha2.symm
      subst hδz
      have h2 : X + Z = a := by linarith
      have h3 : X = a - Z := by linarith
      have h4 : vee a 0 (X + Z - 0 * X) X Z = 1 / 2 - Z ^ 3 := by
        rw [h3, ← ha2]; unfold vee; ring
      rw [h4]
      have : 0 ≤ Z ^ 3 := by positivity
      linarith
    · have h0 := hδ ha2
      have h1 : δ * y₀ ≤ δ * Z := by
        have : 0 ≤ (1 - δ) * (a - X - Z) := mul_nonneg (by linarith) (by linarith)
        linarith
      have h2 : y₀ ≤ Z := le_of_mul_le_mul_left h1 h0
      obtain ⟨h3, h4⟩ := one Z h2 hZb
      exact one_of hδ1 hZ hs h (by linarith) h4
  · intro X Z hX hZ hZb hs h
    rcases ha.eq_or_lt with ha2 | ha2
    · have hδz : δ = 0 := by
        have h1 : δ * (a - y₀) ≤ 0 := by rw [← ha2] at small ⊢; linarith
        by_contra h2
        have h3 : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm h2)
        have := mul_pos h3 (show 0 < a - y₀ by linarith)
        linarith
      have h1 := hΛ ha2.symm
      subst hδz
      have h2 : 0 ≤ X + Z - (1 - a) := by
        have h5 : (2 * a - 1) * X = 0 := by rw [← ha2]; ring
        rw [h5] at h
        exact nonneg_of_mul_nonneg_left h hD
      have h4 : vee a 0 (a - 0 * (a - y₀)) X Z = 1 / 2 - 3 * X * Z * (X + Z - (1 - a)) - Z ^ 3 := by
        rw [← ha2]; unfold vee; ring
      rw [h4]
      have h5 : 0 ≤ Z ^ 3 := by positivity
      have h6 : 0 ≤ 3 * X * Z * (X + Z - (1 - a)) := by positivity
      linarith
    · exact two_of (by linarith) hδ0 hy₀ hy₁ hy₁b (by linarith) hX hs h fun u h0 h1 => by linarith [two u h0 h1]
  · intro X Z hX hZ hZb hs hbs h _
    obtain ⟨v, hv0, hv1, hv, hvZ⟩ : ∃ v, 0 ≤ v ∧ v ≤ 1 ∧ (2 * a - 1) * v = a - X - Z ∧ Z ≤ y₁ + v * (1 - a - y₁) := by
      rcases ha.eq_or_lt with ha2 | ha2
      · exact ⟨1, by norm_num, le_rfl, by rw [← ha2] at hs hbs ⊢; linarith, by linarith⟩
      · have hc : 0 < 2 * a - 1 := by linarith
        have h1 : (2 * a - 1) * ((a - X - Z) / (2 * a - 1)) = a - X - Z := mul_div_cancel₀ _ hc.ne'
        refine ⟨(a - X - Z) / (2 * a - 1), div_nonneg (by linarith) hc.le, (div_le_one hc).2 (by linarith), h1, ?_⟩
        generalize (a - X - Z) / (2 * a - 1) = v at h1
        have h2 : (2 * a - 1) * ((1 - v) * (a - y₁)) ≤ (2 * a - 1) * X := by
          refine le_trans (le_of_eq ?_) h
          have : (2 * a - 1) * (1 - v) = X + Z - (1 - a) := by linarith
          rw [← mul_assoc, this]
        have h3 := le_of_mul_le_mul_left h2 hc
        have h4 : X = a - Z - (2 * a - 1) * v := by linarith
        rw [h4] at h3
        linarith
    exact three_of hD hv hm hl₂ (three v Z hv0 hv1 hZ hvZ)

/-- `E3` is affine in `B`. -/
theorem E3_affine {a B B₀ B₁ y₁ v Z : ℝ} (h0 : B₀ ≤ B) (h1 : B ≤ B₁) (h2 : 0 ≤ E3 a B₀ y₁ v Z) (h3 : 0 ≤ E3 a B₁ y₁ v Z) : 0 ≤ E3 a B y₁ v Z := by
  rcases (h0.trans h1).eq_or_lt with h | h
  · rwa [le_antisymm h1 (h ▸ h0)]
  · have h4 : (B₁ - B₀) * E3 a B y₁ v Z = (B - B₀) * E3 a B₁ y₁ v Z + (B₁ - B) * E3 a B₀ y₁ v Z := by
      unfold E3 DK DG qq; ring
    have h5 : 0 ≤ (B₁ - B₀) * E3 a B y₁ v Z := by
      rw [h4]; exact add_nonneg (mul_nonneg (by linarith) h3) (mul_nonneg (by linarith) h2)
    exact nonneg_of_mul_nonneg_right h5 (by linarith)

theorem DK_affine {a B B₀ B₁ y₁ : ℝ} (h0 : B₀ ≤ B) (h1 : B ≤ B₁) (h2 : 0 ≤ DK a B₀ y₁) (h3 : 0 ≤ DK a B₁ y₁) : 0 ≤ DK a B y₁ := by
  rcases (h0.trans h1).eq_or_lt with h | h
  · rwa [le_antisymm h1 (h ▸ h0)]
  · have h4 : (B₁ - B₀) * DK a B y₁ = (B - B₀) * DK a B₁ y₁ + (B₁ - B) * DK a B₀ y₁ := by
      unfold DK qq; ring
    have h5 : 0 ≤ (B₁ - B₀) * DK a B y₁ := by
      rw [h4]; exact add_nonneg (mul_nonneg (by linarith) h3) (mul_nonneg (by linarith) h2)
    exact nonneg_of_mul_nonneg_right h5 (by linarith)

end Powers.Band
