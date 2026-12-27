import Three.Exact.GeneralNums

/-! # Theorem 1.3 for every strictly convex function -/

namespace Three.Exact

open Finset

theorem nontyp_le {V : Type*} [Fintype V] [DecidableEq V] {G H : ThreeGraph V} {D κ γ : ℝ}
    (hn : (0 : ℝ) < Fintype.card V) (hγ : 0 < γ)
    (hdiff : ((diff G H).card : ℝ) ≤ D * (Fintype.card V : ℝ) ^ 3) (hκ : D ≤ κ * γ) :
    ((nontyp G H (γ * Fintype.card V)).card : ℝ) ≤ κ * (Fintype.card V : ℝ) ^ 2 := by
  have h1 := (card_nontyp_mul_le G H (γ * Fintype.card V)).trans hdiff
  have h2 := mul_le_mul_of_nonneg_right hκ (by positivity : 0 ≤ (Fintype.card V : ℝ) ^ 3)
  refine le_of_mul_le_mul_right ?_ (mul_pos hγ hn)
  linarith

/-- The choice of the small number `h`. -/
theorem exists_step {t c K : ℝ} (ht : 0 < t) (hc : 0 < c) (hK : 0 ≤ K) :
    ∃ h, 0 < h ∧ h ≤ 1 / 32 ∧ h ≤ c / 8 ∧ K * h ≤ t := by
  refine ⟨min (1 / 32) (min (c / 8) (t / (K + 1))), by positivity, min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  have h1 : min (1 / 32) (min (c / 8) (t / (K + 1))) ≤ t / (K + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  calc K * min (1 / 32) (min (c / 8) (t / (K + 1))) ≤ K * (t / (K + 1)) :=
        mul_le_mul_of_nonneg_left h1 hK
    _ ≤ (K + 1) * (t / (K + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = t := by field_simp

/-- The conditions of `core` on the sizes, for all `ω` near `a`. -/
theorem size_conditions {φ : ℝ → ℝ} (hφ : StrictAdmissible φ) {a c h i s v Λ ηA ηB : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 4)
    (ha0 : 117 / 200 < a) (ha1 : a ≤ 1 - c) (hhc : h ≤ c / 8)
    (hi0 : 0 ≤ i) (hi1 : i ≤ 1 / 32) (hs : s = φ (1 / 2)) (hs0 : 0 < s) (hv : 8 * (Λ * v) = s) (hv0 : 0 < v)
    (hv1 : v ≤ 1 / 64) (hsl : Slope φ (1 - c / 2) Λ)
    (hA1 : ηA + 2 * h ≤ c / 8) (hA2 : ηA + 2 * h ≤ v ^ 2 / 2) (hB : ηB + 2 * h ≤ v ^ 2 / 2)
    (ω : ℝ) (h1 : a - h ≤ ω) (h2 : ω ≤ a + h) :
    3 * (ηA + 2 * h) < 2 * ω * (1 - ω) ∧ 3 * (ηB + 2 * h) < ω ^ 2 - ω * i ∧ v < ω ∧
      ηA + 2 * h ≤ 2 * (v * (ω - v)) ∧ 0 < 2 * (φ (ω - i) - φ (v + v)) - Λ * v := by
  have hv2 : v ^ 2 ≤ v / 64 := by nlinarith
  refine ⟨?_, ?_, by linarith, ?_, ?_⟩
  · have : 1 * (7 / 8 * c) ≤ 2 * ω * (1 - ω) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  · have : 1 / 2 * (1 / 2) ≤ ω * (ω - i) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    linarith
  · have := mul_le_mul_of_nonneg_left (by linarith : 1 / 4 ≤ ω - v) hv0.le
    linarith
  · have e1 : s ≤ φ (ω - i) := by
      rw [hs]; exact mono hφ (by norm_num) (by linarith) (by linarith)
    have e2 := hsl 0 (v + v) le_rfl (by linarith) (by linarith)
    rw [hφ.zero] at e2
    linarith

theorem sum_q_lower {V : Type*} [Fintype V] [DecidableEq V] {φ : ℝ → ℝ} (hφ : StrictAdmissible φ)
    {G : ThreeGraph V} {a h Λ e lA lB : ℝ} (hΛ : 0 ≤ Λ)
    (h1 : (M φ - e) * (Fintype.card V : ℝ) ^ 2 ≤ 2 * G.sum φ) (h2 : F φ a ≤ M φ) (h3 : e ≤ h)
    (h4 : h ^ 2 ≤ h / 32)
    (h5 : (a ^ 2 * (1 - a) * lB + 2 * a ^ 2 * (1 - a) * lA - Λ * (6 * h ^ 2 + 2 * h)) * (Fintype.card V : ℝ) ^ 2
      ≤ ∑ x, ∑ y, (G.codeg x y : ℝ) * inc φ (Fintype.card V) (G.codeg x y)) :
    (F φ a + a ^ 2 * (1 - a) * lA + 1 / 2 * a ^ 2 * (1 - a) * lB - h - 2 * Λ * h) * (Fintype.card V : ℝ) ^ 2
      ≤ ∑ v, q φ G v := by
  rw [sum_q G hφ.zero]
  have h6 : F φ a + a ^ 2 * (1 - a) * lA + 1 / 2 * a ^ 2 * (1 - a) * lB - h - 2 * Λ * h
      ≤ (M φ - e) + 1 / 2 * (a ^ 2 * (1 - a) * lB
        + 2 * a ^ 2 * (1 - a) * lA - Λ * (6 * h ^ 2 + 2 * h)) := by
    have h7 := mul_le_mul_of_nonneg_left h4 hΛ
    have h8 : 0 ≤ h := by nlinarith [sq_nonneg h]
    have h9 := mul_nonneg hΛ h8
    linarith
  have := mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ (Fintype.card V : ℝ) ^ 2)
  linarith

section Fixed

variable {V : Type*} [Fintype V] [DecidableEq V] {φ : ℝ → ℝ} {G : ThreeGraph V}

local notation "n" => (Fintype.card V : ℝ)

/-- The slopes and the numbers of Step 2 for an extremal `3`-graph. -/
theorem general_nums (hφ : StrictAdmissible φ) (hn : 0 < n) (A : Finset V) {a c g s h Λ K₁ D e : ℝ}
    (hAc : (A.card : ℝ) = a * n) (ha0 : 117 / 200 < a) (hac : a ≤ 1 - c) (hc0 : 0 < c)
    (hsl : Slope φ (1 - c / 2) Λ) (hs : s = φ (1 / 2)) (hs0 : 0 < s) (hΛΦ : φ 1 ≤ Λ) (hg : g = c * s)
    (hK₁ : K₁ = 3 + 25 * Λ) (hh0 : 0 < h) (hh1 : h ≤ 1 / 32) (hhc : h ≤ c / 8) (hKg : K₁ * h < g)
    (hlowG : (M φ - e) * n ^ 2 ≤ 2 * G.sum φ) (hFa : M φ - e ≤ F φ a) (he : e ≤ h ^ 2)
    (hdiff : ((diff G (odd A)).card : ℝ) ≤ D * n ^ 3) (hD : D ≤ h ^ 3) (hγn : 2 / n ≤ h ^ 2)
    (hfrac : (φ 1 + 2 * Λ) / n ≤ h) :
    ∃ pA pB p0 Q, Slope φ (a + h ^ 2) pA ∧ Slope φ (1 - a + h ^ 2) pB ∧ Slope φ (h ^ 2) p0 ∧
      Q * n ^ 2 ≤ ∑ v, q φ G v ∧
      Nums φ a (h ^ 2) h h h Λ pA pB p0 (K₁ * h / g) (Q - (φ 1 + 2 * Λ) / n - 1 / 2 * Λ * h)
        ((4 + K₁ / g + 2 * (K₁ + 2 * Λ * (K₁ / g)) / s) * h) ((4 + K₁ / s) * h) := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (pos hφ one_pos le_rfl) hΛΦ
  have hg0 : 0 < g := by rw [hg]; positivity
  have hK₁0 : 0 < K₁ := by rw [hK₁]; positivity
  have hh2 : h ^ 2 ≤ h / 32 := by nlinarith only [hh0, hh1]
  have hh20 : 0 < h ^ 2 := by positivity
  have hFh : ∀ r, 0 ≤ r → r ≤ 1 → F φ r ≤ F φ a + h ^ 2 := fun r h1 h2 => by
    have := F_le_M hφ h1 h2
    linarith only [this, hFa, he]
  obtain ⟨pA, pB, p0, lA, lB, sA, sB, s0, tA, tB, pA1, pB1, p01, lA1, lB1, q1, q2, q3⟩ :=
    slopes hφ hc0 (by linarith only [ha0]) hac hsl hh0 (by linarith only [hh1]) hhc
      (hFh _ (by linarith only [ha0, hh0]) (by linarith only [hac, hhc, hc0]))
      (hFh _ (by linarith only [ha0, hh1]) (by linarith only [hac, hh0, hc0]))
  have hκ : D ≤ h * h ^ 2 := by
    have : h * h ^ 2 = h ^ 3 := by ring
    linarith only [hD, this]
  have hnt := nontyp_le hn hh20 hdiff hκ
  have hsum := sum_codeg_inc hφ hn G A hAc (by linarith only [ha0]) (by linarith only [hac, hc0]) hγn
    (by linarith only [hac, hh2, hhc, hh0, hc0]) (by linarith only [ha0, hh2, hh1]) tA tB lA1 lB1 hnt
  obtain ⟨L, hL⟩ : ∃ L, L = F φ a + a ^ 2 * (1 - a) * lA + 1 / 2 * a ^ 2 * (1 - a) * lB := ⟨_, rfl⟩
  have hQ : (L - h - 2 * Λ * h) * n ^ 2 ≤ ∑ v, q φ G v := by
    rw [hL]
    exact sum_q_lower hφ hΛ0.le hlowG (F_le_M hφ (by linarith only [ha0]) (by linarith only [hac, hc0]))
      (by linarith only [he, hh2, hh0]) hh2 hsum
  rw [← hL] at q1 q2
  have hsa : s ≤ φ a := hs ▸ mono hφ (by norm_num) (by linarith only [ha0]) (by linarith only [hac, hc0])
  have hb1 : φ (1 - a) ≤ Λ := by
    have := mono hφ (s := 1 - a) (t := 1) (by linarith only [hac, hc0]) (by linarith only [ha0]) le_rfl
    linarith only [this, hΛΦ]
  have hgq : (1 - a) * φ (1 - a) + 1 / 2 * (1 - a) ^ 2 * p0 + g ≤ qA φ a pA := by
    have : c * s ≤ (1 - a) * φ a := mul_le_mul (by linarith only [hac]) hsa hs0.le (by linarith only [hac, hc0])
    linarith only [this, hg, q3]
  have hKh : K₁ * h = 3 * h + 25 * (Λ * h) := by rw [hK₁]; ring
  have hΛh0 : 0 < Λ * h := by positivity
  have hnums := nums_general (φ := φ) (X := K₁ * h) (g := g) (s := s)
    (Q := L - h - 2 * Λ * h - (φ 1 + 2 * Λ) / n - 1 / 2 * Λ * h) hh0 (by linarith only [hh1])
    (by linarith only [ha0] : 1 / 2 ≤ a) (by linarith only [hac, hc0]) pA1 pB1 p01 hs0 hsa
    (hφ.nonneg _ ⟨by linarith only [hac, hc0], by linarith only [ha0]⟩) hb1 hg0
    (by linarith only [q1, hKh, hfrac, hΛh0, hh0]) (by linarith only [q2, hKh, hfrac, hΛh0, hh0]) hgq
    (by positivity) hKg
  have eA : 4 * h + K₁ * h / g + 2 * (K₁ * h + 2 * Λ * (K₁ * h / g)) / s
      = (4 + K₁ / g + 2 * (K₁ + 2 * Λ * (K₁ / g)) / s) * h := by field_simp
  have eB : 4 * h + K₁ * h / s = (4 + K₁ / s) * h := by field_simp
  rw [eA, eB] at hnums
  exact ⟨pA, pB, p0, _, sA, sB, s0, hQ, hnums⟩

/-- The four steps for an extremal `3`-graph with explicit conditions on `h` and `i = 1 / n`. -/
theorem general_core (hφ : StrictAdmissible φ) (hG : G.Free) (hn : 0 < n)
    (hmax : ∀ H : ThreeGraph V, H.Free → H.sum φ ≤ G.sum φ) (A : Finset V) {a c g s v h i Λ K₁ KA' KB D e : ℝ}
    (hAa : (A.card : ℝ) / n = a) (ha0 : 117 / 200 < a) (hac : a ≤ 1 - c) (hc0 : 0 < c) (hc2 : c ≤ 1 / 4)
    (hρ : ∀ x y, (G.codeg x y : ℝ) ≤ (1 - c / 2) * n)
    (hsl : Slope φ (1 - c / 2) Λ) (hs : s = φ (1 / 2)) (hs0 : 0 < s) (hΛΦ : φ 1 ≤ Λ) (hg : g = c * s)
    (hv0 : 0 < v) (hv8 : 8 * (Λ * v) = s) (hv1 : v ≤ 1 / 64) (hK₁ : K₁ = 3 + 25 * Λ)
    (hKA : KA' = 4 + K₁ / g + 2 * (K₁ + 2 * Λ * (K₁ / g)) / s) (hKB : KB = 4 + K₁ / s)
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 32) (hhc : h ≤ c / 8) (t1 : (KA' + KB + K₁ + 2) * h ≤ v ^ 2 / 2)
    (t2 : (KA' + KB + K₁ + 2) * h ≤ c / 8) (t3 : (KA' + KB + K₁ + 2) * h ≤ g / 2)
    (hlowG : (M φ - e) * n ^ 2 ≤ 2 * G.sum φ) (hFa : M φ - e ≤ F φ a) (he : e ≤ h ^ 2)
    (hdiff : ((diff G (odd A)).card : ℝ) ≤ D * n ^ 3) (hi : i = 1 / n) (hi0 : 0 < i) (hD : D + i ≤ h ^ 3 / 2)
    (hi2 : 2 * i ≤ h ^ 2) (hiv : i ≤ v / 4) (hfrac : (φ 1 + 2 * Λ) * i ≤ h) :
    ∃ W : Finset V, W.Nonempty ∧ G.sum φ ≤ f φ (Fintype.card V) W.card ∧
      (G.sum φ = f φ (Fintype.card V) W.card → G = odd W) := by
  have hdivi : ∀ r : ℝ, r / n = r * i := fun r => by rw [hi]; ring
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (pos hφ one_pos le_rfl) hΛΦ
  have hg0 : 0 < g := by rw [hg]; positivity
  have hK₁0 : 0 < K₁ := by rw [hK₁]; positivity
  have hKA0 : 0 < KA' := by rw [hKA]; positivity
  have hKB0 : 0 < KB := by rw [hKB]; positivity
  have z1 : 0 < KA' * h := by positivity
  have z2 : 0 < KB * h := by positivity
  have z3 : 0 < K₁ * h := by positivity
  have hh2 : h ^ 2 ≤ h / 32 := by nlinarith only [hh0, hh1]
  have hh20 : 0 < h ^ 2 := by positivity
  have hh3 : h ^ 3 ≤ h ^ 2 / 32 := by nlinarith only [hh20, hh1]
  have hh30 : 0 < h ^ 3 := by positivity
  obtain ⟨pA, pB, p0, Q, sA, sB, s0, hQ, hnums⟩ := general_nums (G := G) hφ hn A
    (by rw [← hAa, div_mul_cancel₀ _ hn.ne']) ha0 hac hc0 hsl hs hs0 hΛΦ hg hK₁ hh0 hh1 hhc
    (by linarith only [t3, z1, z2, z3, hh0, hg0]) hlowG hFa he hdiff (by linarith only [hD, hi0, hh30])
    (by rw [hdivi]; exact hi2) (by rw [hdivi]; exact hfrac)
  rw [← hKA, ← hKB] at hnums
  have hv2 : v ^ 2 ≤ v / 64 := by nlinarith only [hv0, hv1]
  have hi32 : i ≤ 1 / 32 := by linarith only [hiv, hv1]
  have hai : a * i ≤ 1 * i := mul_le_mul_of_nonneg_right (by linarith only [hac, hc0]) hi0.le
  have ha3 : 1 / 2 ≤ a ^ 2 + 2 * a * (1 - a) - a * i := by nlinarith only [ha0, hac, hc0, hai, hi32]
  have hvi : v * i ≤ v * (v / 4) := mul_le_mul_of_nonneg_left hiv hv0.le
  have hh2i : h ^ 2 * i ≤ 1 * i := mul_le_mul_of_nonneg_right (by linarith only [hh2, hh1]) hi0.le
  have r1 : KA' * h + 2 * h ≤ c / 8 := by linarith only [t2, z2, z3]
  have r2 : KA' * h + 2 * h ≤ v ^ 2 / 2 := by linarith only [t1, z2, z3]
  have r3 : KB * h + 2 * h ≤ v ^ 2 / 2 := by linarith only [t1, z1, z3]
  have hv3 : 0 < v ^ 2 := by positivity
  refine core hφ hG hn hmax hsl hρ A (m := 1 / 4) (μ := h) (u := v) (y := v) hAa
    (by linarith only [ha0]) (by linarith only [hac, hc0]) sA sB s0 hdiff hQ hh20 ?_ ?_ ?_ ?_ hnums ?_ ?_
    (by norm_num) ?_ ?_ ?_ ?_ ?_ (fun ω w1 w2 => ?_)
  · rw [← hi]; linarith only [hh2, hi2, hh0]
  · linarith only [hD, hi0, hh30]
  · rw [← hi]; linarith only [hi2, hh2, hh0]
  · rw [hdivi]; linarith only [hD, hh2i, hh30]
  · rw [hdivi]; linarith only [ha3, r2, hv2, hv1, hh0]
  · rw [hdivi, hdivi]; linarith only [ha3, r3, hv2, hv1, hh0, hi32]
  · linarith only [hD, hi0, hh3, hh2, hh0]
  · linarith only [ha0, hh1]
  · rw [← hi]; linarith only [hiv, hv0]
  · rw [hdivi]; linarith only [r3, hvi, hv3]
  · linarith only [hv1]
  · rw [hdivi, ← hi]
    exact size_conditions hφ hc0 hc2 ha0 hac hhc hi0.le hi32 hs hs0 hv8 hv0 hv1 hsl r1 r2 r3 ω w1 w2

end Fixed

/-- Theorem 1.3. -/
theorem exactMaximum (hSt : Stability) : ExactMaximum := by
  intro φ hφ
  obtain ⟨ε₀, hε₀, c₀, hc₀, C, hC, hst⟩ := hSt φ hφ
  obtain ⟨K, hK, N₀, hlow⟩ := lower hφ
  have hΦ := pos hφ one_pos le_rfl
  obtain ⟨s, hs⟩ : ∃ s, s = φ (1 / 2) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ pos hφ (by norm_num) (by norm_num)
  have hsΦ : s ≤ φ 1 := hs ▸ mono hφ (by norm_num) (by norm_num) le_rfl
  obtain ⟨c, hc⟩ : ∃ c, c = min c₀ (1 / 4) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : c ≤ c₀ := hc ▸ min_le_left _ _
  have hc2 : c ≤ 1 / 4 := hc ▸ min_le_right _ _
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = φ 1 / (c / 2) := ⟨_, rfl⟩
  have hΛΦ : 8 * φ 1 ≤ Λ := by
    rw [hΛ, le_div_iff₀ (by positivity)]; nlinarith only [hΦ, hc2]
  have hΛ0 : 0 < Λ := by linarith only [hΛΦ, hΦ]
  have hsl : Slope φ (1 - c / 2) Λ := fun x y h1 h2 h3 =>
    hΛ ▸ slope_le hφ (by positivity) h1 h2 h3
  obtain ⟨g, hg⟩ : ∃ g, g = c * s := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; positivity
  obtain ⟨v, hv⟩ : ∃ v, v = s / (8 * Λ) := ⟨_, rfl⟩
  have hv0 : 0 < v := by rw [hv]; positivity
  have hv8 : 8 * (Λ * v) = s := by rw [hv]; field_simp
  have hv1 : v ≤ 1 / 64 := by
    rw [hv, div_le_iff₀ (by positivity)]; linarith only [hΛΦ, hsΦ]
  -- the constants in the error terms
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = 3 + 25 * Λ := ⟨_, rfl⟩
  have hK₁0 : 0 < K₁ := by rw [hK₁]; positivity
  obtain ⟨KA', hKA⟩ : ∃ KA', KA' = 4 + K₁ / g + 2 * (K₁ + 2 * Λ * (K₁ / g)) / s := ⟨_, rfl⟩
  have hKA0 : 0 < KA' := by rw [hKA]; positivity
  obtain ⟨KB, hKB⟩ : ∃ KB, KB = 4 + K₁ / s := ⟨_, rfl⟩
  have hKB0 : 0 < KB := by rw [hKB]; positivity
  obtain ⟨h, hh0, hh1, hhc, hht⟩ := exists_step (t := min (v ^ 2 / 2) (min (c / 8) (g / 2))) (c := c)
    (K := KA' + KB + K₁ + 2) (by positivity) hc0 (by positivity)
  have hh2 : h ^ 2 ≤ h / 32 := by nlinarith only [hh0, hh1]
  have hh20 : 0 < h ^ 2 := by positivity
  have hh3 : h ^ 3 ≤ h ^ 2 / 32 := by nlinarith only [hh20, hh1]
  have hh30 : 0 < h ^ 3 := by positivity
  -- the choice of `n₀`
  obtain ⟨B, hB⟩ : ∃ B, B = K + 6 * C * K + (φ 1 + 2 * Λ) + 2 + 1 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  have he0 : 0 < min ε₀ (min (h ^ 3 / 2) (v / 4)) := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (B / min ε₀ (min (h ^ 3 / 2) (v / 4)))
  refine ⟨max N₀ (max N₁ 2), fun N hN => ?_⟩
  have hNN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
  have hNN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN2 : 2 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hcard : (Fintype.card (Fin N) : ℝ) = N := by simp
  obtain ⟨i, hi⟩ : ∃ i : ℝ, i = 1 / N := ⟨_, rfl⟩
  have hi0 : 0 < i := by rw [hi]; positivity
  have hBi : B * i ≤ min ε₀ (min (h ^ 3 / 2) (v / 4)) := by
    have h1 : B / min ε₀ (min (h ^ 3 / 2) (v / 4)) < N := hN₁.trans_le (by exact_mod_cast hNN₁)
    rw [div_lt_iff₀ he0] at h1
    rw [hi, mul_one_div, div_le_iff₀ hN0]; linarith only [h1]
  have u1 := hBi.trans (min_le_left _ _)
  have u2 := (hBi.trans (min_le_right _ _)).trans (min_le_left _ _)
  have u3 := (hBi.trans (min_le_right _ _)).trans (min_le_right _ _)
  have y1 : 0 < K * i := by positivity
  have y2 : 0 < 6 * C * K * i := by positivity
  have y3 : 0 < (φ 1 + 2 * Λ) * i := by positivity
  have hBi' : B * i = K * i + 6 * C * K * i + (φ 1 + 2 * Λ) * i + 2 * i + i := by rw [hB]; ring
  rw [hBi'] at u1 u2 u3
  refine exactFor_of hφ.zero fun G hG hmax => ?_
  have hn : (0 : ℝ) < Fintype.card (Fin N) := by rw [hcard]; exact hN0
  -- the lower bound for the sum
  obtain ⟨m, hm1, hm2, hm3⟩ := hlow N hNN₀
  have hlowG : (M φ - K * i) * (Fintype.card (Fin N) : ℝ) ^ 2 ≤ 2 * G.sum φ := by
    obtain ⟨A', -, hA'⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := m)
      (by simpa using hm2)
    have h1 := hmax _ (odd_free A')
    rw [sum_odd_eq A' hφ.zero, hA', Fintype.card_fin] at h1
    rw [hcard, hi, mul_one_div]; linarith only [h1, hm3]
  -- stability
  obtain ⟨x, y, hxy, hmaxw⟩ := uniform_max G (by simpa using hN2)
  obtain ⟨a, ha⟩ : ∃ a, a = (G.codeg x y : ℝ) / Fintype.card (Fin N) := ⟨_, rfl⟩
  rw [← ha] at hmaxw
  have hSφ : M φ - K * i ≤ G.S (fun _ => 1 / (Fintype.card (Fin N) : ℝ)) φ := by
    rw [uniform_S G hφ.zero]
    rw [show 2 / (Fintype.card (Fin N) : ℝ) ^ 2 * G.sum φ = 2 * G.sum φ / (Fintype.card (Fin N) : ℝ) ^ 2 by ring,
      le_div_iff₀ (by positivity)]
    exact hlowG
  obtain ⟨ha0, ha1, hFa, hdist⟩ := hst (Fin N) G _ a (K * i) (by simpa using hN2) hG (uniform_weight hn)
    hmaxw y1.le (by linarith only [u1, y1, y2, y3, hi0]) hSφ
  have hdist := hdist x y hxy (by rw [uniform_w, ha])
  have hdiff : ((diff G (odd (G.nbhd x y))).card : ℝ) ≤ 6 * C * K * i * (Fintype.card (Fin N) : ℝ) ^ 3 := by
    rw [card_diff]
    have := mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 6 * (Fintype.card (Fin N) : ℝ) ^ 3)
    linarith only [this]
  have hac : a ≤ 1 - c := by linarith only [ha1, hc1]
  have hρ : ∀ x y, (G.codeg x y : ℝ) ≤ (1 - c / 2) * Fintype.card (Fin N) := fun x' y' => by
    by_cases hxy' : x' = y'
    · subst hxy'
      rw [codeg_self, Nat.cast_zero]
      exact mul_nonneg (by linarith only [hc2]) hn.le
    · have h1 := hmaxw.1 x' y' hxy'
      rw [uniform_w, div_le_iff₀ hn] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith only [hac, hc0]) hn.le)
  obtain ⟨W, h1, h2, h3⟩ := general_core hφ hG hn hmax (G.nbhd x y) (a := a) (by rw [ha]; rfl) ha0 hac hc0 hc2 hρ
    hsl hs hs0 (by linarith only [hΛΦ, hΦ]) hg hv0 hv8 hv1 hK₁ hKA hKB hh0 hh1 hhc
    (hht.trans (min_le_left _ _)) ((hht.trans (min_le_right _ _)).trans (min_le_left _ _))
    ((hht.trans (min_le_right _ _)).trans (min_le_right _ _)) hlowG hFa
    (by linarith only [u2, hh3, hh20, y2, y3, hi0]) hdiff (by rw [hcard]; exact hi) hi0
    (by linarith only [u2, y1, y3, hi0]) (by linarith only [u2, hh3, hh20, y1, y2, y3, hi0])
    (by linarith only [u3, y1, y2, y3, hi0]) (by linarith only [u2, hh3, hh2, hh20, hh0, y1, y2, hi0])
  rw [Fintype.card_fin] at h2 h3
  exact ⟨W, h1, h2, h3⟩

/-- Theorem 1.3 for powers. -/
theorem exactPowers (hE : ExactMaximum) : ExactPowers := fun p hp => hE _
  { convex := (strictConvexOn_rpow hp).subset (fun _ hx => hx.1) (convex_Icc 0 1)
    nonneg := fun _ ht => Real.rpow_nonneg ht.1 p
    zero := Real.zero_rpow (by linarith) }

end Three.Exact
