import Three.Exact.Fun

/-! # Slopes of `φ` near the maximum of `F φ`

Instead of one-sided derivatives at a maximiser we use difference quotients with a step `h` at a point `a` with `F φ a ≥ M φ - h²`.
The two expressions for `q₀` in (4.4) then agree up to a constant times `h`, for the upper and for the lower slopes. No compactness is needed. -/

namespace Three.Exact

variable {φ : ℝ → ℝ}

/-- The first expression in (4.4), for the slope `p`. -/
noncomputable def qA (φ : ℝ → ℝ) (a p : ℝ) : ℝ := a * φ (1 - a) + (1 - a) * φ a + a * (1 - a) * p

/-- The second expression in (4.4), for the slope `p`. -/
noncomputable def qB (φ : ℝ → ℝ) (a p : ℝ) : ℝ := a * φ a + 1 / 2 * a ^ 2 * p

/-- The slopes near a point `t`: `P'`, `P` over intervals of length `h` to the left and to the right, `l` and `p` for the
numbers that are at most `2 h²`, respectively `h²`, away from `t`. -/
theorem near (hφ : StrictAdmissible φ) {t h ρ Λ : ℝ} (hρ : ρ ≤ 1) (hs : Slope φ ρ Λ) (hh0 : 0 < h)
    (hh1 : h ≤ 1 / 8) (ht0 : h ≤ t) (ht1 : t + h ≤ ρ) :
    ∃ P P' p l : ℝ, φ (t + h) = φ t + h * P ∧ φ (t - h) = φ t - h * P' ∧ 0 ≤ P' ∧ P' ≤ P ∧ P ≤ Λ ∧
      0 ≤ l ∧ l ≤ p ∧ p ≤ Λ ∧ p ≤ P + h * Λ ∧ P' - 2 * (h * Λ) ≤ l ∧ Slope φ (t + h ^ 2) p ∧
      (∀ s r, t - 2 * h ^ 2 ≤ s → s ≤ r → r ≤ 1 → l * (r - s) ≤ φ r - φ s) ∧
      ∀ s, 2 * h ≤ s → s ≤ t + h → (φ h - φ (h ^ 2)) / (h - h ^ 2) ≤ p := by
  have hh2 : h ^ 2 ≤ h / 8 := by nlinarith
  have hh20 : 0 < h ^ 2 := by positivity
  have cancel : ∀ x y : ℝ, h * x ≤ h * y → x ≤ y := fun x y hxy => le_of_mul_le_mul_left hxy hh0
  have sq : ∀ x, h ^ 2 * x = h * (h * x) := fun x => by ring
  have hr := slope_ge hφ (u := t - h) (v := t) (s := t) (t := t + h) (by linarith) (by linarith) le_rfl
    (by linarith) (by linarith)
  have hu := hs t (t + h) (by linarith) (by linarith) ht1
  have hl := mono hφ (s := t - h) (t := t) (by linarith) (by linarith) (by linarith)
  obtain ⟨P, hP⟩ : ∃ P, φ (t + h) = φ t + h * P := ⟨(φ (t + h) - φ t) / h, by field_simp; ring⟩
  obtain ⟨P', hP'⟩ : ∃ P, φ (t - h) = φ t - h * P := ⟨(φ t - φ (t - h)) / h, by field_simp; ring⟩
  obtain ⟨p, hp⟩ : ∃ p, p = (φ (t + h) - φ (t + h ^ 2)) / (t + h - (t + h ^ 2)) := ⟨_, rfl⟩
  obtain ⟨l, hl'⟩ : ∃ l, l = (φ (t - 2 * h ^ 2) - φ (t - h)) / (t - 2 * h ^ 2 - (t - h)) := ⟨_, rfl⟩
  have dp : p * (h - h ^ 2) = φ (t + h) - φ (t + h ^ 2) := by
    rw [hp, show t + h - (t + h ^ 2) = h - h ^ 2 by ring]; exact div_mul_cancel₀ _ (by linarith)
  have dl : l * (h - 2 * h ^ 2) = φ (t - 2 * h ^ 2) - φ (t - h) := by
    rw [hl', show t - 2 * h ^ 2 - (t - h) = h - 2 * h ^ 2 by ring]
    exact div_mul_cancel₀ _ (by linarith)
  have g1 : 0 < h - h ^ 2 := by linarith
  have g2 : 0 < h - 2 * h ^ 2 := by linarith
  have p1 : p ≤ Λ := by
    have := hs (t + h ^ 2) (t + h) (by linarith) (by linarith) ht1
    rw [← dp, show t + h - (t + h ^ 2) = h - h ^ 2 by ring] at this
    exact le_of_mul_le_mul_right this g1
  have l0 : 0 ≤ l := by
    have := mono hφ (s := t - h) (t := t - 2 * h ^ 2) (by linarith) (by linarith) (by linarith)
    exact nonneg_of_mul_nonneg_left (by rw [dl]; linarith) g2
  have lp : l ≤ p := by
    have := slope_ge hφ (u := t - h) (v := t - 2 * h ^ 2) (s := t + h ^ 2) (t := t + h) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    rw [← dp, ← hl', show t + h - (t + h ^ 2) = h - h ^ 2 by ring] at this
    exact le_of_mul_le_mul_right this g1
  have hΛ : 0 ≤ Λ := l0.trans (lp.trans p1)
  refine ⟨P, P', p, l, hP, hP', ?_, ?_, ?_, l0, lp, p1, ?_, ?_, ?_, ?_, ?_⟩
  · exact cancel _ _ (by linarith)
  · rw [hP, hP', show (φ t - (φ t - h * P')) / (t - (t - h)) = P' by
      rw [sub_sub_cancel, sub_sub_cancel, mul_div_cancel_left₀ _ hh0.ne']] at hr
    exact cancel _ _ (by linarith)
  · exact cancel _ _ (by linarith)
  · refine cancel _ _ ?_
    have h1 := mono hφ (s := t) (t := t + h ^ 2) (by linarith) (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left p1 hh20.le
    rw [hP] at dp
    linarith [sq Λ]
  · refine cancel _ _ ?_
    have h1 := hs (t - 2 * h ^ 2) t (by linarith) (by linarith) (by linarith)
    have h2 := mul_nonneg hh20.le l0
    rw [hP'] at dl
    linarith [sq Λ]
  · rw [hp]; exact slope_of hφ (by linarith) (by linarith) (by linarith)
  · intro s r h1 h2 h3
    rw [hl']; exact slope_ge hφ (by linarith) (by linarith) h1 h2 h3
  · intro s h1 h2
    have := slope_ge hφ (u := h ^ 2) (v := h) (s := t + h ^ 2) (t := t + h) hh20.le
      (by linarith) (by linarith) (by linarith) (by linarith)
    rw [← dp, show t + h - (t + h ^ 2) = h - h ^ 2 by ring] at this
    exact le_of_mul_le_mul_right this g1

/-- The maximum gives an upper bound for the first expression in terms of the second one. -/
theorem max_right {a b h Λ P R : ℝ} (hb : b = 1 - a) (hh0 : 0 < h) (hh1 : h ≤ 1 / 8)
    (ha1 : a ≤ 1) (hF : F φ (a + h) ≤ F φ a + h ^ 2) (hP : φ (a + h) = φ a + h * P)
    (hR : φ (b - h) = φ b - h * R) (P0 : 0 ≤ P) (P1 : P ≤ Λ) (R0 : 0 ≤ R) (R1 : R ≤ Λ)
    (φa : φ a ≤ Λ) (φb : 0 ≤ φ b) : qA φ a P - qB φ a R ≤ h * (1 + 9 * Λ) / 2 := by
  have e : F φ (a + h) - F φ a = h * (2 * (qA φ a P - qB φ a R)
      - h * (-φ b + (2 * a + h) * R + 2 * φ a + 2 * (a - b) * P + 2 * h * P)) := by
    unfold F qA qB
    rw [show 1 - (a + h) = b - h by rw [hb]; ring, hP, hR, ← hb, show a = 1 - b by rw [hb]; ring]
    ring
  have e1 : 2 * (qA φ a P - qB φ a R)
      - h * (-φ b + (2 * a + h) * R + 2 * φ a + 2 * (a - b) * P + 2 * h * P) ≤ h :=
    le_of_mul_le_mul_left (by rw [← e]; linarith) hh0
  have t1 : (2 * a + h) * R ≤ 3 * Λ := mul_le_mul (by linarith) R1 R0 (by norm_num)
  have t2 : (a - b) * P ≤ 1 * Λ := mul_le_mul (by linarith) P1 P0 (by norm_num)
  have t3 : h * P ≤ 1 * Λ := mul_le_mul (by linarith) P1 P0 (by norm_num)
  have := mul_le_mul_of_nonneg_left (by linarith : -φ b + (2 * a + h) * R + 2 * φ a
    + 2 * (a - b) * P + 2 * h * P ≤ 9 * Λ) hh0.le
  linarith

/-- The maximum gives an upper bound for the second expression in terms of the first one. -/
theorem max_left {a b h Λ P R : ℝ} (hb : b = 1 - a) (hh0 : 0 < h) (hh1 : h ≤ 1 / 8)
    (ha1 : a ≤ 1) (hF : F φ (a - h) ≤ F φ a + h ^ 2) (hP : φ (a - h) = φ a - h * P)
    (hR : φ (b + h) = φ b + h * R) (P0 : 0 ≤ P) (P1 : P ≤ Λ) (R0 : 0 ≤ R) (R1 : R ≤ Λ)
    (φa : φ a ≤ Λ) (φb : 0 ≤ φ b) : qB φ a R - qA φ a P ≤ h * (1 + 9 * Λ) / 2 := by
  have e : F φ (a - h) - F φ a = h * (2 * (qB φ a R - qA φ a P)
      - h * (-φ b + (2 * a - h) * R + 2 * φ a + 2 * (a - b) * P - 2 * h * P)) := by
    unfold F qA qB
    rw [show 1 - (a - h) = b + h by rw [hb]; ring, hP, hR, ← hb, show a = 1 - b by rw [hb]; ring]
    ring
  have e1 : 2 * (qB φ a R - qA φ a P)
      - h * (-φ b + (2 * a - h) * R + 2 * φ a + 2 * (a - b) * P - 2 * h * P) ≤ h :=
    le_of_mul_le_mul_left (by rw [← e]; linarith) hh0
  have t1 : (2 * a - h) * R ≤ 3 * Λ := mul_le_mul (by linarith) R1 R0 (by norm_num)
  have t2 : (a - b) * P ≤ 1 * Λ := mul_le_mul (by linarith) P1 P0 (by norm_num)
  have t3 : 0 ≤ h * P := by positivity
  have := mul_le_mul_of_nonneg_left (by linarith : -φ b + (2 * a - h) * R + 2 * φ a
    + 2 * (a - b) * P - 2 * h * P ≤ 9 * Λ) hh0.le
  linarith

theorem qA_le {a x y z : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (h : x ≤ y + z) (hz : 0 ≤ z) :
    qA φ a x ≤ qA φ a y + z := by
  unfold qA
  have h1 := mul_le_mul_of_nonneg_left h (mul_nonneg ha0 (sub_nonneg.2 ha1))
  have h2 : a * (1 - a) ≤ 1 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 hz
  linarith

theorem qB_le {a x y z : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (h : x ≤ y + z) (hz : 0 ≤ z) :
    qB φ a x ≤ qB φ a y + z := by
  unfold qB
  have h1 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 / 2 * a ^ 2)
  have h2 : 1 / 2 * a ^ 2 ≤ 1 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 hz
  linarith

/-- The slopes that are used in the proof of Theorem 1.3. -/
theorem slopes (hφ : StrictAdmissible φ) {a h c Λ : ℝ} (hc0 : 0 < c) (ha0 : 1 / 2 ≤ a) (ha1 : a ≤ 1 - c)
    (hs : Slope φ (1 - c / 2) Λ) (hh0 : 0 < h) (hh1 : h ≤ 1 / 8) (hhc : h ≤ c / 8)
    (hF1 : F φ (a + h) ≤ F φ a + h ^ 2) (hF2 : F φ (a - h) ≤ F φ a + h ^ 2) :
    ∃ pA pB p0 lA lB : ℝ, Slope φ (a + h ^ 2) pA ∧ Slope φ (1 - a + h ^ 2) pB ∧ Slope φ (h ^ 2) p0 ∧
      (∀ s t, a - 2 * h ^ 2 ≤ s → s ≤ t → t ≤ 1 → lA * (t - s) ≤ φ t - φ s) ∧
      (∀ s t, 1 - a - 2 * h ^ 2 ≤ s → s ≤ t → t ≤ 1 → lB * (t - s) ≤ φ t - φ s) ∧
      (0 ≤ pA ∧ pA ≤ Λ) ∧ (0 ≤ pB ∧ pB ≤ Λ) ∧ (0 ≤ p0 ∧ p0 ≤ Λ) ∧ (0 ≤ lA ∧ lA ≤ Λ) ∧ (0 ≤ lB ∧ lB ≤ Λ) ∧
      qA φ a pA ≤ F φ a + a ^ 2 * (1 - a) * lA + 1 / 2 * a ^ 2 * (1 - a) * lB + (1 + 12 * Λ) * h ∧
      qB φ a pB ≤ F φ a + a ^ 2 * (1 - a) * lA + 1 / 2 * a ^ 2 * (1 - a) * lB + (1 + 12 * Λ) * h ∧
      (1 - a) * φ (1 - a) + 1 / 2 * (1 - a) ^ 2 * p0 + (1 - a) * φ a ≤ qA φ a pA := by
  obtain ⟨b, hb⟩ : ∃ b, b = 1 - a := ⟨_, rfl⟩
  have hh2 : h ^ 2 ≤ h / 8 := by nlinarith
  have hh20 : 0 < h ^ 2 := by positivity
  obtain ⟨P, P', pA, lA, hP, hP', P0', PP, P1, l0, lp, p1, pAP, lAP, sA, tA, h0A⟩ :=
    near hφ (t := a) (by linarith) hs hh0 hh1 (by linarith) (by linarith)
  obtain ⟨R, R', pB, lB, hR, hR', R0', RR, R1, m0, mp, r1, pBR, lBR, sB, tB, -⟩ :=
    near hφ (t := b) (by linarith) hs hh0 hh1 (by linarith) (by linarith)
  have φb0 : 0 ≤ φ b := hφ.nonneg b ⟨by linarith, by linarith⟩
  have φaΛ : φ a ≤ Λ := by
    have h1 := hs 0 a le_rfl (by linarith) (by linarith)
    rw [hφ.zero] at h1
    have : Λ * a ≤ Λ * 1 := mul_le_mul_of_nonneg_left (by linarith) (P0'.trans (PP.trans P1))
    linarith
  have hhΛ : 0 ≤ h * Λ := mul_nonneg hh0.le (P0'.trans (PP.trans P1))
  have D1 := max_right hb hh0 hh1 (by linarith) hF1 hP hR' (P0'.trans PP) P1 R0' (RR.trans R1) φaΛ φb0
  have D2 := max_left hb hh0 hh1 (by linarith) hF2 hP' hR P0' (PP.trans P1) (R0'.trans RR) R1 φaΛ φb0
  have a0 : 0 ≤ a := by linarith
  have a1 : a ≤ 1 := by linarith
  have q1 := qA_le (φ := φ) a0 a1 pAP hhΛ
  have q2 := qB_le (φ := φ) a0 a1 pBR hhΛ
  have q3 := qA_le (φ := φ) (x := P') (y := lA) (z := 2 * (h * Λ)) a0 a1 (by linarith) (by linarith)
  have q4 := qB_le (φ := φ) (x := R') (y := lB) (z := 2 * (h * Λ)) a0 a1 (by linarith) (by linarith)
  have q5 := qA_le (φ := φ) (x := P') (y := P) (z := 0) a0 a1 (by linarith) le_rfl
  have q6 := qB_le (φ := φ) (x := R') (y := R) (z := 0) a0 a1 (by linarith) le_rfl
  have L : F φ a + a ^ 2 * (1 - a) * lA + 1 / 2 * a ^ 2 * (1 - a) * lB
      = a * qA φ a lA + (1 - a) * qB φ a lB := by
    unfold F qA qB; ring
  have w1 : ∀ x y z : ℝ, z ≤ x → z ≤ y → z ≤ a * x + (1 - a) * y := fun x y z h1 h2 => by
    have h3 := mul_le_mul_of_nonneg_left h1 a0
    have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 a1)
    linarith
  have h0' := h0A (2 * h) le_rfl (by linarith)
  have p0 : 0 ≤ (φ h - φ (h ^ 2)) / (h - h ^ 2) := div_nonneg
    (sub_nonneg.2 (mono hφ hh20.le (by linarith) (by linarith))) (by linarith)
  refine ⟨pA, pB, (φ h - φ (h ^ 2)) / (h - h ^ 2), lA, lB, sA, hb ▸ sB,
    slope_of hφ hh20.le (by linarith) (by linarith), tA, hb ▸ tB, ⟨l0.trans lp, p1⟩, ⟨m0.trans mp, r1⟩,
    ⟨p0, h0'.trans p1⟩, ⟨l0, lp.trans p1⟩, ⟨m0, mp.trans r1⟩, ?_, ?_, ?_⟩
  · rw [L]
    have := w1 (qA φ a lA) (qB φ a lB) (qA φ a pA - (1 + 12 * Λ) * h) (by linarith) (by linarith)
    linarith
  · rw [L]
    have := w1 (qA φ a lA) (qB φ a lB) (qB φ a pB - (1 + 12 * Λ) * h) (by linarith) (by linarith)
    linarith
  · unfold qA
    rw [hb] at φb0
    have h1 := mul_le_mul_of_nonneg_right (by linarith : 1 - a ≤ a) φb0
    have h2 := mul_le_mul_of_nonneg_left h0' (by positivity : 0 ≤ 1 / 2 * (1 - a) ^ 2)
    have h3 : 1 / 2 * (1 - a) ^ 2 * pA ≤ a * (1 - a) * pA :=
      mul_le_mul_of_nonneg_right (by nlinarith) (l0.trans lp)
    linarith

end Three.Exact
