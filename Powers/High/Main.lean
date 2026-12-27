import Powers.High.Value

/-!
# The scalar inequalities imply the bound
-/

namespace Powers.High

open Finset Powers.Mid

variable {n : ℕ} {G : KGraph 4 (Fin n)} {A : Finset (Fin n)}

/-- The bound for `S_p` if every triple with one or two vertices outside `A` has few neighbours in `A` or lies below the segment. -/
theorem value (h : Setup G A) {p B K m l₁ l₂ y₁ ε θ : ℝ} (hp : 1 ≤ p) (ha : 1 / 2 ≤ ratio A) (hK : K = ratio A ^ (p - 1))
    (hB : B * K = (1 - ratio A) ^ (p - 1)) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hθ : 0 ≤ θ)
    (hm : m * (2 * ratio A - 1) = ratio A - (1 - ratio A) * B) (hm0 : 0 ≤ m) (hm1 : m ≤ 10) (h₁ : 0 ≤ l₁) (h₁' : 3 * l₁ ≤ (1 - θ) * B)
    (h₂ : 0 ≤ l₂) (h₂' : l₂ ≤ 10) (hy : y₁ ≤ 1 - ratio A) (hml : m * (2 * ratio A - 1) ≤ l₂ * (ratio A - y₁))
    (hco : l₂ * (1 - ratio A) ≤ m * (2 * ratio A - 1) + l₁ * ratio A) (hε : 0 ≤ ε)
    (hc : ∀ T : Finset (Fin n), T.card = 3 →
      xx G A T ≤ ε ∨ (xx G A T + yy G A T - (1 - ratio A)) * (ratio A - y₁) ≤ (2 * ratio A - 1) * xx G A T)
    (h3 : ∀ X Z : ℝ, 0 ≤ X → 0 ≤ Z → Z ≤ 1 - ratio A → X + Z ≤ ratio A → 1 - ratio A ≤ X + Z →
      (X + Z - (1 - ratio A)) * (ratio A - y₁) ≤ (2 * ratio A - 1) * X → 0 ≤ gee (ratio A) m l₁ l₂ X Z →
      ratio A ^ 2 * (1 - ratio A) * gee (ratio A) m l₁ l₂ X Z ≤
        X ^ 2 * Z * (m * (2 * ratio A - 1) + l₁ * ratio A - l₂ * (1 - ratio A) + 2 * gee (ratio A) m l₁ l₂ X Z) +
          m / 3 * Z ^ 3 * (X + Z - (1 - ratio A))) :
    6 * Sn G p / (n : ℝ) ^ 3 + 6 * (θ * B * K) * (missing G A / (n : ℝ) ^ 4) ≤ 6 * F 4 p (ratio A) + 63 * ε + 200 / n := by
  have hn := h.one_le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  have ha1 := (ratio_mem_unit hn A).2
  have ha0 : 0 ≤ ratio A := by linarith
  have hb0 : 0 ≤ 1 - ratio A := by linarith
  have hK0 : 0 ≤ K := by rw [hK]; exact Real.rpow_nonneg ha0 _
  have hK1 : K ≤ 1 := by rw [hK]; exact Real.rpow_le_one ha0 ha1 (by linarith)
  have hl1 : l₁ ≤ 1 := by nlinarith
  have hap : ratio A ^ p = K * ratio A := by rw [hK]; exact rpow_split hp ha0
  have hbp : (1 - ratio A) ^ p = K * ((1 - ratio A) * B) := by rw [rpow_split hp hb0, ← hB]; ring
  -- the types
  have w₀ : 0 ≤ K * ((1 - ratio A) * B - 3 * l₁ * (1 - ratio A)) := by
    refine mul_nonneg hK0 ?_
    have : 0 ≤ (1 - ratio A) * (B - 3 * l₁) := mul_nonneg hb0 (by nlinarith)
    linarith
  have b₀ := sum_le_card_nsmul _ _ _ (fun T hT => type_zero h hp ha hK hB hm h₁' (T := T) hT)
  have b₂ := sum_le_card_nsmul _ _ _ (fun T (hT : T ∈ trip A 2) =>
    type_two h hp ha hK hB hB0 hm hm0 hm1 h₂ hy hml hε (trip_card hT) (hc T (trip_card hT)))
  have b₁ := type_one_three h hp ha hK hB hB0 hm hm0 hm1 h₁ hl1 h₂ h₂' hco hε (fun T hT => hc T (trip_card hT)) h3
  rw [nsmul_eq_mul, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_missing h hn] at b₀
  rw [nsmul_eq_mul, sum_sub_distrib, ← mul_sum] at b₂
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, edge_one, edge_two] at b₁
  have c₀ := mul_le_mul_of_nonneg_right (trip_card_le hn A (j := 0) (by norm_num)) w₀
  have c₂ := mul_le_mul_of_nonneg_right (trip_card_le hn A (j := 2) (by norm_num)) (show 0 ≤ K * ((1 - ratio A) * B + 10 * ε) by positivity)
  norm_num [Nat.factorial] at c₀ c₂
  have total : Sn G p = ∑ T ∈ trip A 0, (xx G A T + yy G A T) ^ p + ∑ T ∈ trip A 1, (xx G A T + yy G A T) ^ p +
      ∑ T ∈ trip A 2, (xx G A T + yy G A T) ^ p + ∑ T ∈ trip A 3, (xx G A T + yy G A T) ^ p := by
    rw [← sum_trip]
    unfold Sn
    exact sum_congr rfl fun T _ => by rw [xx_add_yy]
  have e2 : (n : ℝ) ^ 3 * (3 * ((1 - ratio A) ^ 2 * ratio A) * (K * (10 * ε))) ≤ (n : ℝ) ^ 3 * (30 * ε) := by
    refine mul_le_mul_of_nonneg_left ?_ hn3.le
    have h5 : (1 - ratio A) ^ 2 * ratio A ≤ 1 * 1 := mul_le_mul (pow_le_one₀ hb0 (by linarith)) ha1 ha0 (by norm_num)
    have h6 : K * (10 * ε) ≤ 1 * (10 * ε) := mul_le_mul_of_nonneg_right hK1 (by positivity)
    have h7 := mul_le_mul h5 h6 (by positivity) (by norm_num)
    linarith
  have hF : 6 * F 4 p (ratio A) = K * (ratio A ^ 3 * ((1 - ratio A) * B) + 3 * ratio A ^ 2 * (1 - ratio A) * ratio A +
      3 * ratio A * (1 - ratio A) ^ 2 * ((1 - ratio A) * B) + (1 - ratio A) ^ 3 * ratio A) := by
    rw [six_F hp, hap, hbp]; ring
  have key : 6 * Sn G p + 6 * (θ * B * K) * (missing G A / n) ≤ (n : ℝ) ^ 3 * (6 * F 4 p (ratio A) + 63 * ε + 200 / n) := by
    rw [total, hF]
    linarith
  rw [show 6 * Sn G p / (n : ℝ) ^ 3 + 6 * (θ * B * K) * (missing G A / (n : ℝ) ^ 4) =
    (6 * Sn G p + 6 * (θ * B * K) * (missing G A / n)) / (n : ℝ) ^ 3 by field_simp, div_le_iff₀ hn3]
  linarith

/-- If `S_p` is near the value `Λ` (times `K`), then a triple with `vee ≤ Λ - 3 η / 4` has few neighbours in `A`. -/
theorem small_of_vee {n : ℕ} {G : KGraph 4 (Fin n)} {A : Finset (Fin n)} (h : Setup G A) {p e K δ M Λ η : ℝ} (hp : 1 ≤ p)
    (hE : ∀ X : Finset (Fin n), |equalErr G p X| ≤ e * (n : ℝ) ^ 3) (he : 0 ≤ e) (hη : 0 < η)
    (hK : K = ratio A ^ (p - 1)) (hK8 : 1 / 8 ≤ K) (hδ₁ : δ ≤ 1) (hδ : (1 - ratio A) ^ (p - 1) ≤ (1 - (3 + p) * δ) * K)
    (hM₀ : 0 ≤ M) (hM₁ : M ≤ 1) (hM : ∀ T ∈ trip A 1, xx G A T + yy G A T - δ * xx G A T ≤ M)
    (hS : K * (Λ - η / 2) ≤ 6 * Sn G p / (n : ℝ) ^ 3) {S : Finset (Fin n)} (hS3 : S.card = 3)
    (hv : vee (ratio A) δ M (xx G A S) (yy G A S) ≤ Λ - 3 * η / 4) : xx G A S ≤ 384 / η * (e + 1 / n) := by
  have h1 := cap h hp hE he hK hδ₁ hδ hM₀ hM₁ hM hS3
  have hX := xx_nonneg (G := G) (A := A) S
  have h2 := mul_le_mul_of_nonneg_left hS hX
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hX) (show 0 ≤ K by linarith)
  have h4 : xx G A S * (K * (η / 4)) ≤ 12 * (e + 1 / n) := by linarith
  have h5 : xx G A S * (1 / 8 * (η / 4)) ≤ xx G A S * (K * (η / 4)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK8 (by linarith)) hX
  have h6 : xx G A S * η ≤ 384 * (e + 1 / n) := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hη]
  exact h6

set_option maxHeartbeats 600000 in
/-- The reduction to the scalar inequalities. -/
theorem rangeOn_of_good {Q : Set (ℝ × ℝ)} {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ)
    (hQ : ∀ q ∈ Q, 1 ≤ q.1 ∧ q.1 ≤ 389 / 100 ∧ 1 / 2 ≤ q.2 ∧ q.2 ≤ 722 / 1000) (h : GoodOn Q η θ) : RangeOn Q := by
  set c := min (6 * θ / 64) (3 * η / 8) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, (1 + c) * (1536 / η ^ 2) + 63 * (384 / η) + 200, hc0, by positivity, 0, fun p n _ G A hs hp e he hE => ?_⟩
  obtain ⟨hp1, hp2, ha, ha'⟩ := hQ _ hp
  obtain ⟨B, δ, Λ, y₀, y₁, m, l₁, l₂, hB, hδ, hΛ, h₁, h₁', hm1, h₂, h₂', g⟩ := h _ hp
  simp only at hp1 hp2 ha ha' hB hδ hΛ g
  have hn := hs.one_le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha0 : 0 < ratio A := by linarith
  have ha1 : ratio A ≤ 1 := by linarith
  have hb0 : 0 ≤ 1 - ratio A := by linarith
  set e' := e + 1 / (n : ℝ) with he'
  have h1n : 0 < 1 / (n : ℝ) := by positivity
  have he0 : 0 < e' := by positivity
  have hmis0 : 0 ≤ missing G A / (n : ℝ) ^ 4 := div_nonneg (missing_nonneg hs) (by positivity)
  have hmis1 : missing G A / (n : ℝ) ^ 4 ≤ 1 / 6 := by
    rw [div_le_iff₀ (by positivity)]
    have := missing_le n G A
    linarith
  have hlam : 0 ≤ 6 * lam 4 p := by
    have := half_le_lam hp1
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
    linarith
  rw [six_S_div hn]
  have hS1 : 6 * Sn G p / (n : ℝ) ^ 3 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := Sn_le hn G hp1
    linarith
  have hC1 : 0 ≤ 63 * (384 / η) * e' := by positivity
  have hC2 : 0 ≤ (1 + c) * (1536 / η ^ 2) * e' := by positivity
  by_cases hbig : η ^ 2 / 1536 ≤ e'
  · -- a large error
    have h4 : 1 + c ≤ (1 + c) * (1536 / η ^ 2) * e' := by
      have : 1 ≤ 1536 / η ^ 2 * e' := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left hmis1 hc0.le
    rw [add_mul, add_mul]
    linarith
  push Not at hbig
  set K := ratio A ^ (p - 1) with hK
  have hK8 : 1 / 8 ≤ K := by
    calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℝ) := by norm_num
      _ ≤ (1 / 2 : ℝ) ^ (p - 1) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      _ ≤ K := Real.rpow_le_rpow (by norm_num) ha (by linarith)
  have hK0 : 0 < K := by linarith
  have hBK : 1 / 64 ≤ B * K := by
    rw [hB]
    calc (1 / 64 : ℝ) = (1 / 4 : ℝ) ^ (3 : ℝ) := by norm_num
      _ ≤ (1 / 4 : ℝ) ^ (p - 1) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      _ ≤ (1 - ratio A) ^ (p - 1) := Real.rpow_le_rpow (by norm_num) (by linarith) (by linarith)
  have hB0 : 0 ≤ B := by
    by_contra hneg
    have : B * K ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hK0.le
    linarith
  have hB1 : B ≤ 1 := by
    have : 0 ≤ δ * (3 + p) := mul_nonneg g.delta (by linarith)
    linarith
  have hδ1 : δ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 3 + p by linarith) g.delta
    linarith
  have hδ' : (1 - ratio A) ^ (p - 1) ≤ (1 - (3 + p) * δ) * K := by
    rw [← hB]
    exact mul_le_mul_of_nonneg_right (by linarith) hK0.le
  by_cases hnear : K * (Λ - η / 2) ≤ 6 * Sn G p / (n : ℝ) ^ 3
  swap
  · -- a strict margin
    push Not at hnear
    have h4 : 1 / 8 * (η / 2) ≤ K * (η / 2) := mul_le_mul_of_nonneg_right hK8 (by linarith)
    have h5 : c * (missing G A / (n : ℝ) ^ 4) ≤ 3 * η / 8 * (1 / 6) := mul_le_mul (min_le_right _ _) hmis1 hmis0 (by positivity)
    rw [add_mul, add_mul]
    linarith
  -- the largest value of `s - δ x`
  set ε := 384 / η * e' with hε
  have hε0 : 0 < ε := by positivity
  have hεη : ε ≤ η / 4 := by
    have := mul_le_mul_of_nonneg_left hbig.le (show 0 ≤ 384 / η by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp; norm_num
  have hyb := g.y₁_le
  have hsm := g.small
  have hle : ∀ T ∈ trip A 1, xx G A T + yy G A T - δ * xx G A T ≤ ratio A - δ * (ratio A - y₀) + ε := by
    intro T hT
    obtain ⟨S, hS, hmax⟩ := exists_max_image (trip A 1) (fun T => xx G A T + yy G A T - δ * xx G A T) ⟨T, hT⟩
    refine (hmax T hT).trans ?_
    have hS3 := trip_card hS
    obtain ⟨hX0, hZ0, hZb, hsa⟩ := xx_mem hs hS3
    rcases le_total (xx G A S + yy G A S - δ * xx G A S) (ratio A - δ * (ratio A - y₀)) with h5 | h5
    · linarith
    · have h6 := g.one _ _ hX0 hZ0 hZb hsa h5
      have h7 : 0 ≤ δ * xx G A S := mul_nonneg g.delta hX0
      have h8 := small_of_vee hs hp1 hE he hη hK hK8 hδ1 hδ' (by linarith) (by linarith) hmax hnear hS3 (by linarith)
      linarith
  -- triples above the segment
  have hcap : ∀ T : Finset (Fin n), T.card = 3 →
      xx G A T ≤ ε ∨ (xx G A T + yy G A T - (1 - ratio A)) * (ratio A - y₁) ≤ (2 * ratio A - 1) * xx G A T := by
    intro T hT
    obtain ⟨hX0, hZ0, hZb, hsa⟩ := xx_mem hs hT
    rcases le_total ((xx G A T + yy G A T - (1 - ratio A)) * (ratio A - y₁)) ((2 * ratio A - 1) * xx G A T) with h5 | h5
    · exact Or.inr h5
    · left
      have h6 := g.two _ _ hX0 hZ0 hZb hsa h5
      refine small_of_vee hs hp1 hE he hη hK hK8 hδ1 hδ' (M := min (ratio A - δ * (ratio A - y₀) + ε) 1) (le_min (by linarith) (by norm_num))
        (min_le_right _ _) (fun T' hT' => le_min (hle T' hT') ?_) hnear hT ?_
      · obtain ⟨hX0', hZ0', hZb', hsa'⟩ := xx_mem hs (trip_card hT')
        have : 0 ≤ δ * xx G A T' := mul_nonneg g.delta hX0'
        linarith
      · have h7 : 0 ≤ ratio A * (1 - ratio A) - xx G A T * yy G A T := by
          have := mul_le_mul (show xx G A T ≤ ratio A by linarith) hZb hZ0 ha0.le
          linarith
        have h8 : 3 * (ratio A * (1 - ratio A) - xx G A T * yy G A T) ≤ 1 := by
          have : 0 ≤ xx G A T * yy G A T := by positivity
          nlinarith [sq_nonneg (ratio A - 1 / 2)]
        have h9 := mul_le_mul_of_nonneg_left (min_le_left (ratio A - δ * (ratio A - y₀) + ε) 1) (show 0 ≤ 3 * (ratio A * (1 - ratio A) - xx G A T * yy G A T) by linarith)
        have h10 := mul_le_mul_of_nonneg_right h8 hε0.le
        unfold vee at h6 ⊢
        generalize min (ratio A - δ * (ratio A - y₀) + ε) 1 = M at *
        linarith
  have fin := value hs hp1 ha hK hB hB0 hB1 hθ.le g.slope g.slope_nonneg hm1 h₁ h₁' h₂ h₂' hyb g.mult g.corner hε0.le hcap g.three
  have hF : 6 * F 4 p (ratio A) ≤ 6 * lam 4 p := by
    have := F_le_lam (k := 4) (show 0 < p by linarith) (ratio_mem_unit hn A)
    linarith
  have hgain : c * (missing G A / (n : ℝ) ^ 4) ≤ 6 * (θ * B * K) * (missing G A / (n : ℝ) ^ 4) := by
    refine mul_le_mul_of_nonneg_right ((min_le_left _ _).trans ?_) hmis0
    have := mul_le_mul_of_nonneg_left hBK hθ.le
    linarith
  have h200 : 200 / (n : ℝ) ≤ 200 * e' := by
    rw [he', mul_add, mul_one_div]
    have : 0 ≤ 200 * e := by positivity
    linarith
  rw [add_mul, add_mul]
  have e63 : 63 * ε = 63 * (384 / η) * e' := by rw [hε]; ring
  linarith

/-- The bound on `8/5 ≤ p ≤ 5/2`, `1/2 ≤ a ≤ 0.722` from the scalar inequalities. -/
theorem high_of {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ)
    (h : GoodOn {q | 8 / 5 ≤ q.1 ∧ q.1 ≤ 5 / 2 ∧ 1 / 2 ≤ q.2 ∧ q.2 ≤ 722 / 1000} η θ) :
    RangeOn {q | 8 / 5 ≤ q.1 ∧ q.1 ≤ 5 / 2 ∧ 1 / 2 ≤ q.2 ∧ q.2 ≤ 722 / 1000} :=
  rangeOn_of_good hη hθ (fun _ hq => ⟨by linarith [hq.1], by linarith [hq.2.1], hq.2.2.1, hq.2.2.2⟩) h

end Powers.High
