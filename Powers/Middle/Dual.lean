import Powers.Stable.Count
import Powers.Stable.Edge
import Powers.Stable.Equal

/-!
# Weak duality without selected triples

`x = |N(T) ∩ A| / n`, `y = |N(T) \ A| / n`, `s = x + y`. The multipliers are: `m` for the equal contributions of the vertices outside `A`
(this is `- μ` of the paper), `l₁, l₂, l₃` for the edges with one, two and three vertices outside `A`, `w` for the number of edges
(this is `- ν`), `h` for the hinge function `(s - b)₊`. The number `κ` is the gain for the missing edges.
-/

namespace Powers.Mid

open Finset

variable {n : ℕ} {G : KGraph 4 (Fin n)} {A : Finset (Fin n)}

/-- `|N(T) ∩ A| / n` -/
noncomputable def xx (G : KGraph 4 (Fin n)) (A T : Finset (Fin n)) : ℝ := ((G.nbhd T ∩ A).card : ℝ) / n

/-- `|N(T) \ A| / n` -/
noncomputable def yy (G : KGraph 4 (Fin n)) (A T : Finset (Fin n)) : ℝ := ((G.nbhd T \ A).card : ℝ) / n

theorem xx_nonneg (T : Finset (Fin n)) : 0 ≤ xx G A T := by unfold xx; positivity
theorem yy_nonneg (T : Finset (Fin n)) : 0 ≤ yy G A T := by unfold yy; positivity

theorem xx_add_yy (T : Finset (Fin n)) : xx G A T + yy G A T = ((G.nbhd T).card : ℝ) / n := by
  unfold xx yy
  rw [← add_div, codeg_split (A := A) T]
  push_cast; ring

theorem card_compl_div (hn : 1 ≤ n) (A : Finset (Fin n)) : ((univ \ A).card : ℝ) / n = 1 - ratio A := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := card_add_card_compl A
  rw [Fintype.card_fin, compl_eq_univ_sdiff] at h
  have h' : (A.card : ℝ) + ((univ \ A).card : ℝ) = n := by exact_mod_cast h
  unfold ratio
  rw [Fintype.card_fin, eq_sub_iff_add_eq, ← add_div, add_comm, h', div_self hn0.ne']

theorem yy_le (hn : 1 ≤ n) (T : Finset (Fin n)) : yy G A T ≤ 1 - ratio A := by
  rw [← card_compl_div hn]
  unfold yy
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card (sdiff_subset_sdiff (subset_univ _) le_rfl))) (Nat.cast_nonneg _)

theorem sum_le (h : Setup G A) {T : Finset (Fin n)} (hT : T.card = 3) : xx G A T + yy G A T ≤ ratio A := by
  rw [xx_add_yy]
  unfold ratio
  rw [Fintype.card_fin]
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 (h.max T (by rw [hT]))) (Nat.cast_nonneg _)

/-- The triples by the number of vertices outside `A`. -/
theorem sum_trip (A : Finset (Fin n)) (f : Finset (Fin n) → ℝ) : ∑ T ∈ (univ : Finset (Fin n)).powersetCard 3, f T =
    ∑ T ∈ trip A 0, f T + ∑ T ∈ trip A 1, f T + ∑ T ∈ trip A 2, f T + ∑ T ∈ trip A 3, f T := by
  have h := sum_fiberwise_of_maps_to (s := (univ : Finset (Fin n)).powersetCard 3) (t := range 4) (g := typ A)
    (fun T hT => mem_range.2 (by
      have := card_le_card (sdiff_subset (s := T) (t := A))
      rw [(mem_powersetCard.1 hT).2] at this
      unfold typ; omega)) f
  rw [← h]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add]
  rfl

theorem trip_card_le (hn : 1 ≤ n) (A : Finset (Fin n)) {j : ℕ} (hj : j ≤ 3) :
    ((trip A j).card : ℝ) ≤ (n : ℝ) ^ 3 * (((1 - ratio A) ^ j / j.factorial) * (ratio A ^ (3 - j) / (3 - j).factorial)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (trip A j).card = (univ \ A).card.choose j * A.card.choose (3 - j) := card_typ A 3 j hj
  have h1 := choose_le (univ \ A).card j
  have h2 := choose_le A.card (3 - j)
  have eB : ((univ \ A).card : ℝ) = n * (1 - ratio A) := by rw [← card_compl_div hn]; field_simp
  have eA : (A.card : ℝ) = n * ratio A := by unfold ratio; rw [Fintype.card_fin]; field_simp
  rw [eB] at h1
  rw [eA] at h2
  rw [hc, Nat.cast_mul]
  refine (mul_le_mul h1 h2 (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) h1)).trans (le_of_eq ?_)
  have : (n : ℝ) ^ 3 = (n : ℝ) ^ j * (n : ℝ) ^ (3 - j) := by rw [← pow_add]; congr 1; omega
  rw [this, mul_pow, mul_pow]
  ring

/-! ## The edges -/

theorem edge_one (G : KGraph 4 (Fin n)) (A : Finset (Fin n)) : ∑ T ∈ trip A 1, xx G A T = 3 * ∑ T ∈ trip A 0, yy G A T := by
  have h1 : ∑ T ∈ trip A 1, (G.nbhd T ∩ A).card = (4 - 1) * G.ne A 1 := sum_codeg_A G (by norm_num) A 1
  have h2 : ∑ T ∈ trip A 0, (G.nbhd T \ A).card = (0 + 1) * G.ne A (0 + 1) := sum_codeg_B G (by norm_num) A 0
  unfold xx yy
  rw [← sum_div, ← sum_div, ← Nat.cast_sum, ← Nat.cast_sum, h1, h2]
  push_cast; ring

theorem edge_two (G : KGraph 4 (Fin n)) (A : Finset (Fin n)) : ∑ T ∈ trip A 1, yy G A T = ∑ T ∈ trip A 2, xx G A T := by
  have h1 : ∑ T ∈ trip A 2, (G.nbhd T ∩ A).card = (4 - 2) * G.ne A 2 := sum_codeg_A G (by norm_num) A 2
  have h2 : ∑ T ∈ trip A 1, (G.nbhd T \ A).card = (1 + 1) * G.ne A (1 + 1) := sum_codeg_B G (by norm_num) A 1
  unfold xx yy
  rw [← sum_div, ← sum_div, ← Nat.cast_sum, ← Nat.cast_sum, h1, h2]

theorem edge_three (G : KGraph 4 (Fin n)) (A : Finset (Fin n)) : ∑ T ∈ trip A 2, yy G A T = 3 * ∑ T ∈ trip A 3, xx G A T := by
  have h1 : ∑ T ∈ trip A 3, (G.nbhd T ∩ A).card = (4 - 3) * G.ne A 3 := sum_codeg_A G (by norm_num) A 3
  have h2 : ∑ T ∈ trip A 2, (G.nbhd T \ A).card = (2 + 1) * G.ne A (2 + 1) := sum_codeg_B G (by norm_num) A 2
  unfold xx yy
  rw [← sum_div, ← sum_div, ← Nat.cast_sum, ← Nat.cast_sum, h1, h2]
  push_cast; ring

theorem xx_zero (h : Setup G A) {T : Finset (Fin n)} (hT : T ∈ trip A 0) : xx G A T = 0 := by
  rw [trip_zero] at hT
  obtain ⟨h1, h2⟩ := mem_powersetCard.1 hT
  have h3 := nbhd_subset_compl h h1 h2
  have : G.nbhd T ∩ A = ∅ := by
    ext v
    simp only [mem_inter, notMem_empty, iff_false, not_and]
    exact fun hv => (mem_sdiff.1 (h3 hv)).2
  unfold xx
  rw [this]; simp

theorem sum_missing (h : Setup G A) (hn : 1 ≤ n) : ∑ T ∈ trip A 0, ((1 - ratio A) - yy G A T) = missing G A / n := by
  rw [trip_zero, missing, sum_div]
  refine sum_congr rfl fun T hT => ?_
  have h1 := xx_zero h (T := T) (by rw [trip_zero]; exact hT)
  have h2 := xx_add_yy (G := G) (A := A) T
  rw [h1, zero_add] at h2
  rw [h2, ← card_compl_div hn, sub_div]

theorem sum_edges (hn : 1 ≤ n) (hG : G.IndepNbhds) :
    ∑ T ∈ (univ : Finset (Fin n)).powersetCard 3, ((G.nbhd T).card : ℝ) / n ≤ (n : ℝ) ^ 3 / 12 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := edgeDensity n G hG
  have h2 := S_one G (by norm_num)
  unfold KGraph.S at h2
  simp only [Real.rpow_one] at h2
  change ∑ T ∈ (univ : Finset (Fin n)).powersetCard 3, ((G.nbhd T).card : ℝ) = _ at h2
  rw [← sum_div, h2, div_le_iff₀ hn0]
  push_cast
  nlinarith

/-! ## Weak duality -/

/-- The bound by the values `M₀, …, M₃` that dominate the four functions. -/
theorem dual (hs : Setup G A) (hn : 1 ≤ n) {p e m w h H κ l₁ l₂ l₃ M₀ M₁ M₂ M₃ : ℝ} (hm : 0 ≤ m) (hw : 0 ≤ w)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hE : |equalErr G p (univ \ A)| ≤ e * (n : ℝ) ^ 3)
    (hH : h * ∑ T ∈ (univ : Finset (Fin n)).powersetCard 3, max 0 (((G.nbhd T).card : ℝ) / n - (1 - ratio A)) ≤ h * (H * ((n : ℝ) ^ 3 / 6)))
    (g₀ : ∀ y : ℝ, 0 ≤ y → y ≤ 1 - ratio A →
      (1 + m * ((3 + p) * (1 - ratio A))) * y ^ p - p * m * (y ^ (p - 1) * y) - 3 * l₁ * y - w * y + κ * (1 - ratio A - y) ≤ M₀)
    (g₁ : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → y ≤ 1 - ratio A → x + y ≤ ratio A →
      (1 + m * ((3 + p) * (1 - ratio A) - 1)) * (x + y) ^ p - p * m * ((x + y) ^ (p - 1) * y) + l₁ * x + l₂ * y - w * (x + y) -
        h * max 0 (x + y - (1 - ratio A)) ≤ M₁)
    (g₂ : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → y ≤ 1 - ratio A → x + y ≤ ratio A →
      (1 + m * ((3 + p) * (1 - ratio A) - 2)) * (x + y) ^ p - p * m * ((x + y) ^ (p - 1) * y) - l₂ * x + l₃ * y - w * (x + y) -
        h * max 0 (x + y - (1 - ratio A)) ≤ M₂)
    (g₃ : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → y ≤ 1 - ratio A → x + y ≤ ratio A →
      (1 + m * ((3 + p) * (1 - ratio A) - 3)) * (x + y) ^ p - p * m * ((x + y) ^ (p - 1) * y) - 3 * l₃ * x - w * (x + y) -
        h * max 0 (x + y - (1 - ratio A)) ≤ M₃) :
    6 * G.S p / (n : ℝ) ^ (3 + p) + 6 * κ * (missing G A / (n : ℝ) ^ 4) ≤
      ratio A ^ 3 * M₀ + 3 * ratio A ^ 2 * (1 - ratio A) * M₁ + 3 * ratio A * (1 - ratio A) ^ 2 * M₂ + (1 - ratio A) ^ 3 * M₃ +
        w / 2 + h * H + 6 * m * e := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [six_S_div hn]
  set a := ratio A with ha
  set b := 1 - a with hb
  have ha0 : 0 ≤ a := by rw [ha]; unfold ratio; positivity
  have hb0 : 0 ≤ b := by rw [hb, ha, ← card_compl_div hn]; positivity
  -- the functions
  let f : ℕ → Finset (Fin n) → ℝ := fun j T => (1 + m * ((3 + p) * b - j)) * (xx G A T + yy G A T) ^ p -
    p * m * ((xx G A T + yy G A T) ^ (p - 1) * yy G A T) - w * (xx G A T + yy G A T) - h * max 0 (xx G A T + yy G A T - b)
  have hf : ∀ j, ∀ T ∈ trip A j, f j T = (((G.nbhd T).card : ℝ) / n) ^ p -
      m * (((T ∩ (univ \ A)).card : ℝ) * (((G.nbhd T).card : ℝ) / n) ^ p +
        p * (((G.nbhd T).card : ℝ) / n) ^ (p - 1) * (((G.nbhd T ∩ (univ \ A)).card : ℝ) / n) -
        (3 + p) * (((univ \ A).card : ℝ) / n) * (((G.nbhd T).card : ℝ) / n) ^ p) -
      w * (((G.nbhd T).card : ℝ) / n) - h * max 0 (((G.nbhd T).card : ℝ) / n - b) := by
    intro j T hT
    have h1 : ((T ∩ (univ \ A)).card : ℝ) = j := by
      have : typ A T = j := (mem_filter.1 hT).2
      rw [← this, typ]
      congr 2
      ext v; simp
    have h2 : G.nbhd T ∩ (univ \ A) = G.nbhd T \ A := by ext v; simp
    simp only [f]
    rw [xx_add_yy, h1, h2, card_compl_div hn, ← ha, ← hb]
    unfold yy
    ring
  have total : ∑ T ∈ trip A 0, f 0 T + ∑ T ∈ trip A 1, f 1 T + ∑ T ∈ trip A 2, f 2 T + ∑ T ∈ trip A 3, f 3 T =
      Sn G p - m * equalErr G p (univ \ A) - w * (∑ T ∈ (univ : Finset (Fin n)).powersetCard 3, ((G.nbhd T).card : ℝ) / n) -
        h * ∑ T ∈ (univ : Finset (Fin n)).powersetCard 3, max 0 (((G.nbhd T).card : ℝ) / n - b) := by
    rw [sum_congr rfl (hf 0), sum_congr rfl (hf 1), sum_congr rfl (hf 2), sum_congr rfl (hf 3), ← sum_trip]
    unfold Sn equalErr
    simp only [sum_sub_distrib, ← mul_sum]
  -- the bounds for the types
  have hin : ∀ {j}, ∀ T ∈ trip A j, 0 ≤ xx G A T ∧ 0 ≤ yy G A T ∧ yy G A T ≤ b ∧ xx G A T + yy G A T ≤ a := fun T hT =>
    ⟨xx_nonneg T, yy_nonneg T, yy_le hn T, sum_le hs (trip_card hT)⟩
  have b₀ : ∑ T ∈ trip A 0, f 0 T - 3 * l₁ * ∑ T ∈ trip A 0, yy G A T + κ * (missing G A / n) ≤ (trip A 0).card * M₀ := by
    rw [← sum_missing hs hn, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun T hT => ?_
    obtain ⟨-, h1, h2, -⟩ := hin T hT
    refine le_trans (le_of_eq ?_) (g₀ _ h1 h2)
    simp only [f]
    rw [xx_zero hs hT, zero_add, max_eq_left (by linarith)]
    push_cast; ring
  have b₁ : ∑ T ∈ trip A 1, f 1 T + l₁ * ∑ T ∈ trip A 1, xx G A T + l₂ * ∑ T ∈ trip A 1, yy G A T ≤ (trip A 1).card * M₁ := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun T hT => ?_
    obtain ⟨h0, h1, h2, h3⟩ := hin T hT
    refine le_trans (le_of_eq ?_) (g₁ _ _ h0 h1 h2 h3)
    simp only [f]; push_cast; ring
  have b₂ : ∑ T ∈ trip A 2, f 2 T - l₂ * ∑ T ∈ trip A 2, xx G A T + l₃ * ∑ T ∈ trip A 2, yy G A T ≤ (trip A 2).card * M₂ := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun T hT => ?_
    obtain ⟨h0, h1, h2, h3⟩ := hin T hT
    refine le_trans (le_of_eq ?_) (g₂ _ _ h0 h1 h2 h3)
    simp only [f]; push_cast; ring
  have b₃ : ∑ T ∈ trip A 3, f 3 T - 3 * l₃ * ∑ T ∈ trip A 3, xx G A T ≤ (trip A 3).card * M₃ := by
    rw [mul_sum, ← sum_sub_distrib, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun T hT => ?_
    obtain ⟨h0, h1, h2, h3⟩ := hin T hT
    refine le_trans (le_of_eq ?_) (g₃ _ _ h0 h1 h2 h3)
    simp only [f]; push_cast; ring
  rw [edge_one, edge_two] at b₁
  rw [edge_three] at b₂
  have c₀ := mul_le_mul_of_nonneg_right (trip_card_le hn A (j := 0) (by norm_num)) hM₀
  have c₁ := mul_le_mul_of_nonneg_right (trip_card_le hn A (j := 1) (by norm_num)) hM₁
  have c₂ := mul_le_mul_of_nonneg_right (trip_card_le hn A (j := 2) (by norm_num)) hM₂
  have c₃ := mul_le_mul_of_nonneg_right (trip_card_le hn A (j := 3) (by norm_num)) hM₃
  norm_num [Nat.factorial, ← ha, ← hb] at c₀ c₁ c₂ c₃
  have hw' := mul_le_mul_of_nonneg_left (sum_edges hn hs.indep) hw
  have he' := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hE) hm
  have key : Sn G p + κ * (missing G A / n) ≤ (n : ℝ) ^ 3 / 6 * (a ^ 3 * M₀ + 3 * a ^ 2 * b * M₁ + 3 * a * b ^ 2 * M₂ + b ^ 3 * M₃ +
      w / 2 + h * H + 6 * m * e) := by
    linarith
  have h3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  rw [show 6 * Sn G p / (n : ℝ) ^ 3 + 6 * κ * (missing G A / (n : ℝ) ^ 4) = (Sn G p + κ * (missing G A / n)) * (6 / (n : ℝ) ^ 3) by
    field_simp]
  refine (mul_le_mul_of_nonneg_right key (by positivity)).trans (le_of_eq ?_)
  field_simp

end Powers.Mid
