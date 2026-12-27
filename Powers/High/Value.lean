import Powers.High.Cap

/-!
# The bound for `S_p` from one selected triple

`K = a ^ (p - 1)`, and `B K = b ^ (p - 1)`. The multipliers for the edges with one and with two vertices outside `A` are `K l₁` and `K l₂`.
-/

namespace Powers.High

open Finset Powers.Mid

variable {n : ℕ} {G : KGraph 4 (Fin n)} {A : Finset (Fin n)}

/-! ## Powers -/

theorem rpow_split {p x : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) : x ^ p = x ^ (p - 1) * x := by
  conv_rhs => rw [← Real.rpow_one x, ← Real.rpow_mul hx, one_mul, ← Real.rpow_add_of_nonneg hx (by linarith) zero_le_one]
  ring_nf

/-- The three bounds for `s ^ p`. -/
theorem pow_bounds {p a B K m : ℝ} (hp : 1 ≤ p) (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1) (hK : K = a ^ (p - 1)) (hB : B * K = (1 - a) ^ (p - 1))
    (hm : m * (2 * a - 1) = a - (1 - a) * B) {s : ℝ} (hs : 0 ≤ s) (hsa : s ≤ a) :
    s ^ p ≤ K * a ∧ (s ≤ 1 - a → s ^ p ≤ K * (B * s)) ∧ (1 - a ≤ s → s ^ p ≤ K * ((1 - a) * B + m * (s - (1 - a)))) := by
  have ha0 : 0 ≤ a := by linarith
  have hap : a ^ p = K * a := by rw [hK]; exact rpow_split hp ha0
  have hbp : (1 - a) ^ p = K * ((1 - a) * B) := by rw [rpow_split hp (by linarith), ← hB]; ring
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [← hap]; exact Real.rpow_le_rpow hs hsa (by linarith)
  · rw [rpow_split hp hs, show K * (B * s) = B * K * s by ring, hB]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs h (by linarith)) hs
  · rcases (show 1 - a ≤ a by linarith).eq_or_lt with hab | hab
    · obtain rfl : s = 1 - a := by linarith
      rw [hbp, sub_self, mul_zero, add_zero]
    · refine (chord hp (by linarith) h hsa hab).trans (le_of_eq ?_)
      have hc : (a ^ p - (1 - a) ^ p) / (a - (1 - a)) = K * m := by
        rw [div_eq_iff (by linarith), hap, hbp]
        linear_combination (-K) * hm
      rw [hc, hbp]
      ring

/-! ## The four types -/

section types

variable {p B K m l₁ l₂ y₁ ε θ : ℝ}

/-- No vertex outside `A`. -/
theorem type_zero (h : Setup G A) (hp : 1 ≤ p) (ha : 1 / 2 ≤ ratio A) (hK : K = ratio A ^ (p - 1)) (hB : B * K = (1 - ratio A) ^ (p - 1))
    (hm : m * (2 * ratio A - 1) = ratio A - (1 - ratio A) * B) (h₁ : 3 * l₁ ≤ (1 - θ) * B) {T : Finset (Fin n)} (hT : T ∈ trip A 0) :
    (xx G A T + yy G A T) ^ p - 3 * (K * l₁) * yy G A T + θ * B * K * ((1 - ratio A) - yy G A T) ≤ K * ((1 - ratio A) * B - 3 * l₁ * (1 - ratio A)) := by
  obtain ⟨-, h1, h2, h3⟩ := xx_mem h (trip_card hT)
  have hK0 : 0 ≤ K := by rw [hK]; exact Real.rpow_nonneg (by linarith) _
  rw [xx_zero h hT, zero_add] at h3 ⊢
  have h4 := (pow_bounds hp ha (ratio_mem_unit h.one_le A).2 hK hB hm h1 h3).2.1 h2
  have h5 : 0 ≤ K * ((1 - ratio A - yy G A T) * ((1 - θ) * B - 3 * l₁)) :=
    mul_nonneg hK0 (mul_nonneg (by linarith) (by linarith))
  linarith

/-- Two vertices outside `A`. -/
theorem type_two (h : Setup G A) (hp : 1 ≤ p) (ha : 1 / 2 ≤ ratio A) (hK : K = ratio A ^ (p - 1)) (hB : B * K = (1 - ratio A) ^ (p - 1)) (hB0 : 0 ≤ B)
    (hm : m * (2 * ratio A - 1) = ratio A - (1 - ratio A) * B) (hm0 : 0 ≤ m) (hm1 : m ≤ 10) (h₂ : 0 ≤ l₂) (hy : y₁ ≤ 1 - ratio A)
    (hml : m * (2 * ratio A - 1) ≤ l₂ * (ratio A - y₁)) (hε : 0 ≤ ε) {T : Finset (Fin n)} (hT : T.card = 3)
    (hc : xx G A T ≤ ε ∨ (xx G A T + yy G A T - (1 - ratio A)) * (ratio A - y₁) ≤ (2 * ratio A - 1) * xx G A T) :
    (xx G A T + yy G A T) ^ p - K * l₂ * xx G A T ≤ K * ((1 - ratio A) * B + 10 * ε) := by
  obtain ⟨h0, h1, h2, h3⟩ := xx_mem h hT
  have hK0 : 0 ≤ K := by rw [hK]; exact Real.rpow_nonneg (by linarith) _
  obtain ⟨-, b1, b2⟩ := pow_bounds hp ha (ratio_mem_unit h.one_le A).2 hK hB hm (add_nonneg h0 h1) h3
  set a := ratio A
  set x := xx G A T
  set y := yy G A T
  have h5 : 0 ≤ K * (l₂ * x) := by positivity
  have h6 : 0 ≤ K * (10 * ε) := by positivity
  rcases le_total (x + y) (1 - a) with hs | hs
  · have h7 := b1 hs
    have h8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hB0) hK0
    linarith
  · have h7 := b2 hs
    suffices h9 : m * (x + y - (1 - a)) ≤ l₂ * x + 10 * ε by
      have := mul_le_mul_of_nonneg_left h9 hK0
      linarith
    rcases hc with hc | hc
    · have h10 : m * (x + y - (1 - a)) ≤ 10 * ε := by
        have : x + y - (1 - a) ≤ ε := by linarith
        exact (mul_le_mul_of_nonneg_right hm1 (by linarith)).trans (mul_le_mul_of_nonneg_left this (by norm_num))
      have : 0 ≤ l₂ * x := by positivity
      linarith
    · rcases (show 0 ≤ a - y₁ by linarith).eq_or_lt with h10 | h10
      · have : x + y - (1 - a) = 0 := by linarith
        rw [this, mul_zero]; positivity
      · have h11 := mul_le_mul_of_nonneg_left hc hm0
        have h12 := mul_le_mul_of_nonneg_right hml h0
        have h13 : m * (x + y - (1 - a)) * (a - y₁) ≤ l₂ * x * (a - y₁) := by linarith
        have := le_of_mul_le_mul_right h13 h10
        linarith

/-- One vertex outside `A`: the bound for a triple in terms of `gee`, or without loss. -/
theorem type_one (h : Setup G A) (hp : 1 ≤ p) (ha : 1 / 2 ≤ ratio A) (hK : K = ratio A ^ (p - 1)) (hB : B * K = (1 - ratio A) ^ (p - 1)) (hB0 : 0 ≤ B)
    (hm : m * (2 * ratio A - 1) = ratio A - (1 - ratio A) * B) (hm0 : 0 ≤ m) (hm1 : m ≤ 10) (h₁ : 0 ≤ l₁) (h₁' : l₁ ≤ 1) (h₂ : 0 ≤ l₂)
    (hco : l₂ * (1 - ratio A) ≤ m * (2 * ratio A - 1) + l₁ * ratio A) (hε : 0 ≤ ε) {T : Finset (Fin n)} (hT : T.card = 3) :
    (xx G A T + yy G A T) ^ p + K * l₁ * xx G A T + K * l₂ * yy G A T ≤ K * (ratio A + l₁ * ratio A + 11 * ε) ∨
    ε < xx G A T ∧ 1 - ratio A ≤ xx G A T + yy G A T ∧ 0 ≤ gee (ratio A) m l₁ l₂ (xx G A T) (yy G A T) ∧
      (xx G A T + yy G A T) ^ p + K * l₁ * xx G A T + K * l₂ * yy G A T ≤
        K * (ratio A + l₁ * ratio A + gee (ratio A) m l₁ l₂ (xx G A T) (yy G A T)) := by
  obtain ⟨h0, h1, h2, h3⟩ := xx_mem h hT
  have hK0 : 0 ≤ K := by rw [hK]; exact Real.rpow_nonneg (by linarith) _
  obtain ⟨-, b1, b2⟩ := pow_bounds hp ha (ratio_mem_unit h.one_le A).2 hK hB hm (add_nonneg h0 h1) h3
  set a := ratio A
  set x := xx G A T
  set y := yy G A T
  have hmc : 0 ≤ m * (2 * a - 1) := mul_nonneg hm0 (by linarith)
  rcases lt_or_ge (x + y) (1 - a) with hs | hs
  · left
    have h7 := b1 hs.le
    have h8 := mul_le_mul_of_nonneg_left hs.le hB0
    suffices h9 : B * (x + y) + l₁ * x + l₂ * y ≤ a + l₁ * a + 11 * ε by
      have := mul_le_mul_of_nonneg_left h9 hK0
      linarith
    have h10 : l₁ * x + l₂ * y ≤ m * (2 * a - 1) + l₁ * a := by
      rcases le_total l₁ l₂ with hl | hl
      · have h11 := mul_le_mul_of_nonneg_left hs.le h₁
        have h12 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hl)
        linarith
      · have h11 := mul_le_mul_of_nonneg_left (hs.le.trans (show 1 - a ≤ a by linarith)) h₁
        have h12 := mul_nonneg (sub_nonneg.2 hl) h1
        linarith
    linarith
  · have h7 := b2 hs
    have key : (x + y) ^ p + K * l₁ * x + K * l₂ * y ≤ K * (a + l₁ * a + gee a m l₁ l₂ x y) := by
      refine (show _ ≤ K * ((1 - a) * B + m * (x + y - (1 - a))) + K * l₁ * x + K * l₂ * y by linarith).trans (le_of_eq ?_)
      unfold gee
      linear_combination K * hm
    rcases le_or_gt x ε with hx | hx
    · left
      refine key.trans (mul_le_mul_of_nonneg_left ?_ hK0)
      unfold gee
      have h8 : m * (x + y - (1 - a)) ≤ 10 * ε := by
        have : x + y - (1 - a) ≤ ε := by linarith
        exact (mul_le_mul_of_nonneg_right hm1 (by linarith)).trans (mul_le_mul_of_nonneg_left this (by norm_num))
      have h9 : l₁ * x ≤ ε := (mul_le_mul_of_nonneg_right h₁' h0).trans (by linarith)
      have h10 := mul_le_mul_of_nonneg_left h2 h₂
      linarith
    · rcases lt_or_ge (gee a m l₁ l₂ x y) 0 with hg | hg
      · left
        exact key.trans (mul_le_mul_of_nonneg_left (by linarith) hK0)
      · exact Or.inr ⟨hx, hs, hg, key⟩

/-- The arithmetic in the case with a loss: `N₁` and `N₃` are the numbers of triples inside `N(S)`, `D₁` and `D₃` the numbers of all triples. -/
theorem loss_arith {n : ℕ} (hn : 1 ≤ n) {a K m l₁ l₂ ε X Z D₁ D₃ N₁ N₃ S₁ S₃ : ℝ} (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1) (hK0 : 0 ≤ K) (hK1 : K ≤ 1)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 10) (h₁ : 0 ≤ l₁) (h₁' : l₁ ≤ 1) (h₂ : 0 ≤ l₂) (h₂' : l₂ ≤ 10)
    (hco : l₂ * (1 - a) ≤ m * (2 * a - 1) + l₁ * a) (hε : 0 ≤ ε)
    (hX0 : 0 ≤ X) (hZ0 : 0 ≤ Z) (hZb : Z ≤ 1 - a) (hsa : X + Z ≤ a) (hs : 1 - a ≤ X + Z) (hg : 0 ≤ gee a m l₁ l₂ X Z)
    (c1 : D₁ ≤ (n : ℝ) ^ 3 * ((1 - a) * (a ^ 2 / 2))) (c3 : D₃ ≤ (n : ℝ) ^ 3 * ((1 - a) ^ 3 / 6))
    (s1 : S₁ ≤ D₁ * (K * (a + l₁ * a + gee a m l₁ l₂ X Z)) -
      K * (m * (2 * a - 1) + l₁ * a - l₂ * (1 - a) + 2 * gee a m l₁ l₂ X Z) * N₁)
    (s3 : S₃ ≤ D₃ * (K * a) - K * (m * (X + Z - (1 - a))) * N₃)
    (n1 : (n : ℝ) ^ 3 * (X ^ 2 * Z) - (n : ℝ) ^ 2 * (X * Z) ≤ 2 * N₁) (n3 : (n : ℝ) ^ 3 * Z ^ 3 - 9 * (n : ℝ) ^ 2 ≤ 6 * N₃)
    (T3 : a ^ 2 * (1 - a) * gee a m l₁ l₂ X Z ≤ X ^ 2 * Z * (m * (2 * a - 1) + l₁ * a - l₂ * (1 - a) + 2 * gee a m l₁ l₂ X Z) +
      m / 3 * Z ^ 3 * (X + Z - (1 - a))) :
    6 * (S₁ + S₃) ≤ (n : ℝ) ^ 3 * (K * (3 * a ^ 2 * (1 - a) * (a + l₁ * a) + (1 - a) ^ 3 * a) + 33 * ε + 200 / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  have hn3 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
  have e200 : (n : ℝ) ^ 3 * (200 / n) = 200 * (n : ℝ) ^ 2 := by field_simp
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ 1 - a := by linarith
  have hg1 : gee a m l₁ l₂ X Z ≤ 10 := by
    have h4 : l₂ * Z ≤ 10 * 1 := mul_le_mul h₂' (by linarith) hZ0 (by norm_num)
    have h5 : 0 ≤ l₁ * (a - X) := mul_nonneg h₁ (by linarith)
    have h6 : 0 ≤ m * (a - X - Z) := mul_nonneg hm0 (by linarith)
    unfold gee; linarith
  generalize gee a m l₁ l₂ X Z = g at *
  have hk1 : m * (2 * a - 1) + l₁ * a - l₂ * (1 - a) ≤ 11 := by
    have h4 : m * (2 * a - 1) ≤ 10 * 1 := mul_le_mul hm1 (by linarith) (by linarith) (by norm_num)
    have h5 : l₁ * a ≤ 1 * 1 := mul_le_mul h₁' ha1 ha0 (by norm_num)
    have h6 : 0 ≤ l₂ * (1 - a) := mul_nonneg h₂ hb0
    linarith
  have hk0 : 0 ≤ m * (2 * a - 1) + l₁ * a - l₂ * (1 - a) := by linarith
  have r1 := mul_le_mul_of_nonneg_right c1 (show 0 ≤ K * (a + l₁ * a + g) by positivity)
  have r3 := mul_le_mul_of_nonneg_right c3 (show 0 ≤ K * a by positivity)
  have fin := mul_le_mul_of_nonneg_left T3 (mul_nonneg hn3 hK0)
  generalize m * (2 * a - 1) + l₁ * a - l₂ * (1 - a) = k at *
  have q1 : 0 ≤ K * (k + 2 * g) := mul_nonneg hK0 (by linarith)
  have q1' : K * (k + 2 * g) ≤ 1 * 31 := mul_le_mul hK1 (by linarith) (by linarith) (by norm_num)
  have hsb : 0 ≤ X + Z - (1 - a) := by linarith
  have q3 : 0 ≤ K * (m * (X + Z - (1 - a))) := by positivity
  have q3' : K * (m * (X + Z - (1 - a))) ≤ 1 * (10 * 1) :=
    mul_le_mul hK1 (mul_le_mul hm1 (by linarith) hsb (by norm_num)) (by positivity) (by norm_num)
  have hXZ : X * Z ≤ 1 * 1 := mul_le_mul (by linarith) (by linarith) hZ0 (by norm_num)
  have hXZ0 : 0 ≤ X * Z := by positivity
  have u1 : K * (k + 2 * g) * ((n : ℝ) ^ 3 * (X ^ 2 * Z)) - 31 * (n : ℝ) ^ 2 ≤ 2 * (K * (k + 2 * g) * N₁) := by
    have h4 : K * (k + 2 * g) * (X * Z) ≤ (1 * 31) * (1 * 1) := mul_le_mul q1' hXZ hXZ0 (by norm_num)
    have h5 := mul_le_mul_of_nonneg_left h4 hn2
    have h6 := mul_le_mul_of_nonneg_left n1 q1
    linarith
  have u3 : K * (m * (X + Z - (1 - a))) * ((n : ℝ) ^ 3 * Z ^ 3) - 90 * (n : ℝ) ^ 2 ≤ 6 * (K * (m * (X + Z - (1 - a))) * N₃) := by
    have h4 := mul_le_mul_of_nonneg_left n3 q3
    have h5 := mul_le_mul_of_nonneg_right q3' hn2
    linarith
  have h4 : 0 ≤ (n : ℝ) ^ 3 * (33 * ε) := by positivity
  rw [mul_add ((n : ℝ) ^ 3) _ (200 / (n : ℝ)), e200]
  linarith

/-- The triples with one and with three vertices outside `A` together. -/
theorem type_one_three (h : Setup G A) (hp : 1 ≤ p) (ha : 1 / 2 ≤ ratio A) (hK : K = ratio A ^ (p - 1)) (hB : B * K = (1 - ratio A) ^ (p - 1))
    (hB0 : 0 ≤ B) (hm : m * (2 * ratio A - 1) = ratio A - (1 - ratio A) * B) (hm0 : 0 ≤ m) (hm1 : m ≤ 10) (h₁ : 0 ≤ l₁) (h₁' : l₁ ≤ 1)
    (h₂ : 0 ≤ l₂) (h₂' : l₂ ≤ 10) (hco : l₂ * (1 - ratio A) ≤ m * (2 * ratio A - 1) + l₁ * ratio A) (hε : 0 ≤ ε)
    (hc : ∀ T ∈ trip A 1, xx G A T ≤ ε ∨ (xx G A T + yy G A T - (1 - ratio A)) * (ratio A - y₁) ≤ (2 * ratio A - 1) * xx G A T)
    (h3 : ∀ X Z : ℝ, 0 ≤ X → 0 ≤ Z → Z ≤ 1 - ratio A → X + Z ≤ ratio A → 1 - ratio A ≤ X + Z →
      (X + Z - (1 - ratio A)) * (ratio A - y₁) ≤ (2 * ratio A - 1) * X → 0 ≤ gee (ratio A) m l₁ l₂ X Z →
      ratio A ^ 2 * (1 - ratio A) * gee (ratio A) m l₁ l₂ X Z ≤
        X ^ 2 * Z * (m * (2 * ratio A - 1) + l₁ * ratio A - l₂ * (1 - ratio A) + 2 * gee (ratio A) m l₁ l₂ X Z) +
          m / 3 * Z ^ 3 * (X + Z - (1 - ratio A))) :
    6 * (∑ T ∈ trip A 1, ((xx G A T + yy G A T) ^ p + K * l₁ * xx G A T + K * l₂ * yy G A T) + ∑ T ∈ trip A 3, (xx G A T + yy G A T) ^ p) ≤
      (n : ℝ) ^ 3 * (K * (3 * ratio A ^ 2 * (1 - ratio A) * (ratio A + l₁ * ratio A) + (1 - ratio A) ^ 3 * ratio A) + 33 * ε + 200 / n) := by
  have hn := h.one_le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  have hn3 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
  have e200 : (n : ℝ) ^ 3 * (200 / n) = 200 * (n : ℝ) ^ 2 := by field_simp
  have ha1 := (ratio_mem_unit hn A).2
  have ha0 : 0 ≤ ratio A := by linarith
  have hK0 : 0 ≤ K := by rw [hK]; exact Real.rpow_nonneg (by linarith) _
  have hK1 : K ≤ 1 := by rw [hK]; exact Real.rpow_le_one ha0 ha1 (by linarith)
  have hb0 : 0 ≤ 1 - ratio A := by linarith
  have c1 := trip_card_le hn A (j := 1) (by norm_num)
  have c3 := trip_card_le hn A (j := 3) (by norm_num)
  norm_num [Nat.factorial] at c1 c3
  have t3 : ∀ T ∈ trip A 3, (xx G A T + yy G A T) ^ p ≤ K * ratio A := fun T hT => by
    obtain ⟨h0, h1, h2, h3⟩ := xx_mem h (trip_card hT)
    exact (pow_bounds hp ha ha1 hK hB hm (add_nonneg h0 h1) h3).1
  have hω : 0 ≤ K * (ratio A + l₁ * ratio A) := by positivity
  have hKa : 0 ≤ K * ratio A := by positivity
  by_cases hall : ∀ T ∈ trip A 1, (xx G A T + yy G A T) ^ p + K * l₁ * xx G A T + K * l₂ * yy G A T ≤ K * (ratio A + l₁ * ratio A + 11 * ε)
  · have s1 := sum_le_card_nsmul _ _ _ hall
    have s3 := sum_le_card_nsmul _ _ _ t3
    rw [nsmul_eq_mul] at s1 s3
    have s1' := mul_le_mul_of_nonneg_right c1 (show 0 ≤ K * (ratio A + l₁ * ratio A + 11 * ε) by positivity)
    have s3' := mul_le_mul_of_nonneg_right c3 hKa
    have h4 : (n : ℝ) ^ 3 * (3 * (ratio A ^ 2 * (1 - ratio A)) * (K * (11 * ε))) ≤ (n : ℝ) ^ 3 * (33 * ε) := by
      refine mul_le_mul_of_nonneg_left ?_ hn3
      have h5 : ratio A ^ 2 * (1 - ratio A) ≤ 1 := by
        have : ratio A ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have h6 : K * (11 * ε) ≤ 11 * ε := by nlinarith
      have h7 : (ratio A ^ 2 * (1 - ratio A)) * (K * (11 * ε)) ≤ 1 * (11 * ε) := mul_le_mul h5 h6 (by positivity) (by norm_num)
      linarith
    rw [mul_add ((n : ℝ) ^ 3) _ (200 / (n : ℝ)), e200]
    linarith
  · push Not at hall
    obtain ⟨T₀, hT₀, hlt⟩ := hall
    obtain ⟨S, hS, hmax⟩ := exists_max_image (trip A 1) (fun T => (xx G A T + yy G A T) ^ p + K * l₁ * xx G A T + K * l₂ * yy G A T) ⟨T₀, hT₀⟩
    have hS3 := trip_card hS
    have hgt := hlt.trans_le (hmax T₀ hT₀)
    rcases type_one h hp ha hK hB hB0 hm hm0 hm1 h₁ h₁' h₂ hco hε hS3 with hle | ⟨hx, hs, hg, hle⟩
    · exact absurd hle (not_le.2 hgt)
    · obtain ⟨hX0, hZ0, hZb, hsa⟩ := xx_mem h hS3
      have hbel := (hc S hS).resolve_left (not_le.2 hx)
      have T3 := h3 _ _ hX0 hZ0 hZb hsa hs hbel hg
      -- the loss of the triples inside `N(S)`
      have i1 : ∀ T ∈ trip A 1, (xx G A T + yy G A T) ^ p + K * l₁ * xx G A T + K * l₂ * yy G A T ≤
          K * (ratio A + l₁ * ratio A + gee (ratio A) m l₁ l₂ (xx G A S) (yy G A S)) -
          K * (m * (2 * ratio A - 1) + l₁ * ratio A - l₂ * (1 - ratio A) + 2 * gee (ratio A) m l₁ l₂ (xx G A S) (yy G A S)) *
            (if T ⊆ G.nbhd S then 1 else 0) := by
        intro T hT
        split_ifs with hin
        · obtain ⟨g1, g2, g3⟩ := inside_xy h hS3 (trip_card hT) hin
          obtain ⟨h0, h1, -, h3⟩ := xx_mem h (trip_card hT)
          have g4 : (xx G A T + yy G A T) ^ p ≤ (1 - xx G A S - yy G A S) ^ p := Real.rpow_le_rpow (add_nonneg h0 h1) g3 (by linarith)
          have g5 := (pow_bounds hp ha ha1 hK hB hm (s := 1 - xx G A S - yy G A S) (by linarith) (by linarith)).2.2 (by linarith)
          have g6 := mul_le_mul_of_nonneg_left g1 (mul_nonneg hK0 h₁)
          have g7 := mul_le_mul_of_nonneg_left g2 (mul_nonneg hK0 h₂)
          refine (add_le_add (add_le_add (g4.trans g5) g6) g7).trans (le_of_eq ?_)
          unfold gee
          linear_combination K * hm
        · rw [mul_zero, sub_zero]
          exact (hmax T hT).trans hle
      have i3 : ∀ T ∈ trip A 3, (xx G A T + yy G A T) ^ p ≤
          K * ratio A - K * (m * (xx G A S + yy G A S - (1 - ratio A))) * (if T ⊆ G.nbhd S then 1 else 0) := by
        intro T hT
        split_ifs with hin
        · obtain ⟨g1, g2, g3⟩ := inside_xy h hS3 (trip_card hT) hin
          obtain ⟨h0, h1, -, h3⟩ := xx_mem h (trip_card hT)
          have g4 : (xx G A T + yy G A T) ^ p ≤ (1 - xx G A S - yy G A S) ^ p := Real.rpow_le_rpow (add_nonneg h0 h1) g3 (by linarith)
          have g5 := (pow_bounds hp ha ha1 hK hB hm (s := 1 - xx G A S - yy G A S) (by linarith) (by linarith)).2.2 (by linarith)
          refine (g4.trans g5).trans (le_of_eq ?_)
          linear_combination K * hm
        · rw [mul_zero, sub_zero]
          exact t3 T hT
      have s1 := sum_le_sum i1
      have s3 := sum_le_sum i3
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_boole] at s1 s3
      have n1 := card_one_inside (G := G) (A := A) hn S
      have n3 := card_three_inside (G := G) (A := A) hn S
      exact loss_arith hn ha ha1 hK0 hK1 hm0 hm1 h₁ h₁' h₂ h₂' hco hε hX0 hZ0 hZb hsa hs hg c1 c3 s1 s3 n1.ge n3 T3

end types

end Powers.High
