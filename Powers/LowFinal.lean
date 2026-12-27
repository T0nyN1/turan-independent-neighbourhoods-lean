import Powers.LowReal

/-!
# The two inequalities in the form in which the counts give them
-/

namespace Powers.Low

/-- `6 F_p(a) / a ^ (p - 1)` -/
noncomputable def Fn (c τ : ℝ) : ℝ :=
  (3 * ((1 + c) / 2) ^ 2 * ((1 - c) / 2) + ((1 - c) / 2) ^ 3) * ((1 + c) / 2) +
    (((1 + c) / 2) ^ 3 + 3 * ((1 + c) / 2) * ((1 - c) / 2) ^ 2) * ((1 - c) / 2 * (1 - c * τ))

/-- The bound for the vertices of `N(S) ∩ A`, for a triple `S` with `b ≤ κ X + Z`. -/
theorem first_real {p c τ X Z ε₁ ε₂ ε₃ : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 8 / 5) (c0 : 0 ≤ c) (c1 : c ≤ 1 / 2) (t0 : 0 ≤ τ) (t1 : τ ≤ tm c)
    (r0 : 0 ≤ 1 - c * τ) (hX : 0 ≤ X) (hZb : Z ≤ (1 - c) / 2) (hXZ : X + Z ≤ (1 + c) / 2) (hS : (1 - c) / 2 ≤ kk c * X + Z)
    (h1 : ε₁ + ε₂ ≤ (1 + c) / 2 * ((1 - c) / 2) * ((1 + c) / 2) - X * Z * (X + Z - (1 - c) / 2))
    (h2 : ε₂ ≤ (1 + c) / 2 * ((1 - c) / 2) * ((1 - c) / 2) - X * Z * Z)
    (h3 : ε₃ ≤ (1 - c) / 2 * ((1 - c) / 2) * ((1 - c) / 2) - Z * Z * Z) :
    (3 + p) * (3 * ε₁ + 3 * ε₂ + ε₃) - 3 * (c * τ) * ε₁ ≤ (3 + p) * (Fn c τ - 1 / 1000) := by
  have hP := P_ge c0 c1 t0 t1 hX (by linarith)
  obtain ⟨b, hb⟩ : ∃ b, b = (1 - c) / 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (1 + c) / 2 := ⟨_, rfl⟩
  have hk := kk_lt c0
  have hk0 := kk_pos c1
  have hab : a = b + c := by linarith
  have hka : kk c * a ≤ b := by rw [ha, hb]; unfold kk; nlinarith [sq_nonneg (c - 37 / 300)]
  unfold P at hP
  unfold Fn
  dsimp only at hP
  simp only [← ha, ← hb] at hP hZb hXZ hS h1 h2 h3 ⊢
  generalize kk c = k at *
  have b0 : 0 ≤ b := by linarith
  have hct : 0 ≤ c * τ := mul_nonneg c0 t0
  obtain ⟨Y, hY⟩ : ∃ Y, Y = b - k * X := ⟨_, rfl⟩
  rw [← hY] at hP
  have hkX : 0 ≤ k * X := mul_nonneg hk0.le hX
  have hYZ : Y ≤ Z := by linarith
  have hYb : Y ≤ b := by linarith
  have hY0 : 0 ≤ Y := by
    have h4 : (1 - k) * X ≤ c := by linarith
    have h5 : 0 ≤ (1 - k) * Y := by
      have := mul_le_mul_of_nonneg_left h4 hk0.le
      have e : (1 - k) * Y = (1 - k) * b - k * ((1 - k) * X) := by rw [hY]; ring
      rw [e]
      rw [hab] at hka
      linarith
    exact nonneg_of_mul_nonneg_right h5 hk
  have hZ0 : 0 ≤ Z := hY0.trans hYZ
  have hXY : 0 ≤ X + Y - b := by
    have : X + Y - b = (1 - k) * X := by rw [hY]; ring
    rw [this]; exact mul_nonneg hk.le hX
  have m1 : X * Y * (X + Y - b) ≤ X * Z * (X + Z - b) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hYZ hX) (by linarith) hXY (mul_nonneg hX hZ0)
  have m2 : X * Y ^ 2 ≤ X * Z * Z := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY0 hYZ 2) hX
    linarith
  have m3 : Y ^ 3 ≤ Z * Z * Z := by
    have := pow_le_pow_left₀ hY0 hYZ 3
    linarith
  have m4 : X * Y * (X - b) ≤ a * b * c := by
    rcases le_total X b with h | h
    · have := mul_nonneg (mul_nonneg hX hY0) (sub_nonneg.2 h)
      have := mul_nonneg (mul_nonneg (show 0 ≤ a by linarith) b0) c0
      linarith
    · exact mul_le_mul (mul_le_mul (by linarith) hYb hY0 (by linarith)) (by linarith) (by linarith) (mul_nonneg (by linarith) b0)
  obtain ⟨E, hE⟩ : ∃ E, E = 3 * a ^ 2 * b - 3 * X * Y * (X + Y - b) := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E', E' = 3 * a * b ^ 2 - 3 * X * Y ^ 2 := ⟨_, rfl⟩
  rw [← hE, ← hE'] at hP
  have hEE : 0 ≤ E - E' := by
    have : E - E' = 3 * (a * b * (a - b) - X * Y * (X - b)) := by rw [hE, hE']; ring
    rw [this]
    have : a - b = c := by linarith
    rw [this]
    linarith
  have g1 : 3 * (ε₁ + ε₂) ≤ E := by rw [hE]; linarith
  have g2 : 3 * ε₂ ≤ E' := by rw [hE']; linarith
  have g3 : ε₃ ≤ b ^ 3 - Y ^ 3 := by linarith
  have s1 := mul_le_mul_of_nonneg_left g1 (show 0 ≤ 3 + p - c * τ by linarith)
  have s2 := mul_le_mul_of_nonneg_left g2 hct
  have s3 := mul_le_mul_of_nonneg_left g3 (show 0 ≤ 3 + p by linarith)
  have s4 := mul_le_mul_of_nonneg_left hP (show 0 ≤ 3 + p by linarith)
  have s5 := mul_nonneg (mul_nonneg hct hEE) (show 0 ≤ 1 - (3 + p) * (5 / 23) by linarith)
  linarith

/-- The sum over all triples, with the losses in `N(S)`. -/
theorem second_real {c τ μ X Z u G η : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1 / 2) (t0 : 0 ≤ τ) (t1 : τ ≤ tm c)
    (r0 : 0 ≤ 1 - c * τ) (hμ : μ = 1 - c * τ ∨ μ = l2 c τ) (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hZb : Z ≤ (1 - c) / 2) (hu : 0 ≤ u) (hη : 0 ≤ η)
    (hXu : X = (1 + c) / 2 - Z - u) (hG : 0 < G) (hG2 : G ≤ (l2 c τ - l1 c τ) * Z - (1 + l1 c τ) * u) :
    ((1 + c) / 2) ^ 3 * ((1 - c * τ) / 1000 * ((1 - c) / 2)) +
      3 * ((((1 + c) / 2) ^ 2 * ((1 - c) / 2) - X ^ 2 * Z) * ((1 + c) / 2 + l1 c τ * ((1 + c) / 2) + G) +
        X ^ 2 * Z * ((1 - c * τ) * ((1 - c) / 2) + (1 + (1 - c) / 2 * τ) * u + l1 c τ * ((1 + c) / 2 - X) + l2 c τ * ((1 - c) / 2 - Z))) +
      3 * (((1 + c) / 2 * ((1 - c) / 2) ^ 2 - X * Z ^ 2) * ((1 - c * τ) * ((1 - c) / 2) + η) +
        X * Z ^ 2 * ((1 - c * τ) * ((1 - c) / 2) - μ * Z + kk c * (1 + (1 - c) / 2 * τ) * u)) +
      ((((1 - c) / 2) ^ 3 - Z ^ 3) * ((1 + c) / 2) + Z ^ 3 * ((1 - c * τ) * ((1 - c) / 2) + (1 + (1 - c) / 2 * τ) * u)) ≤
    Fn c τ + 3 * ((1 + c) / 2 * ((1 - c) / 2) ^ 2) * η := by
  have hl : 0 ≤ l1 c τ := by unfold l1; linarith
  have hZ0 : 0 < Z := by
    rcases hZ.eq_or_lt with h | h
    · rw [← h, mul_zero, zero_sub] at hG2
      have := mul_nonneg (show 0 ≤ 1 + l1 c τ by linarith) hu
      linarith
    · exact h
  have hH := mul_nonneg hZ (H_ge c0 c1 t0 t1 hμ hZ hZb hu (by linarith) hl hZ0)
  have hXa : X ^ 2 * Z ≤ ((1 + c) / 2) ^ 2 * ((1 - c) / 2) :=
    mul_le_mul (pow_le_pow_left₀ hX (by linarith) 2) hZb hZ (by positivity)
  have h1 := mul_le_mul_of_nonneg_left hG2 (sub_nonneg.2 hXa)
  have h2 := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg ((1 + c) / 2)) (show 0 ≤ 1 + l1 c τ by linarith)) hu) (sub_nonneg.2 hZb)
  have h3 := mul_nonneg (mul_nonneg hX (sq_nonneg Z)) hη
  have e1 : l1 c τ = 333 / 1000 * (1 - c * τ) := rfl
  unfold H at hH
  dsimp only at hH
  rw [← hXu] at hH
  unfold Fn
  rw [e1] at h1 h2 hH ⊢
  generalize l2 c τ = L at h1 hH ⊢
  generalize kk c = k at hH ⊢
  clear hμ hG hG2 hXu hXa e1 hl t1 r0
  linear_combination 3 * h1 + 3 * h2 + 3 * h3 + hH

end Powers.Low
