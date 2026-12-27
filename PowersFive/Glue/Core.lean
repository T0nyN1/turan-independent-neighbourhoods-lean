import PowersFive.Glue.Bound
import PowersFive.Glue.Count

/-!
# The structure of `G` if almost no 5-set with one vertex outside `A` is missing

Let `x`, `y` be the parts of a codegree inside and outside `A`. As neighbourhoods are independent, `x ^ 4 y ≤ ω` with `ω = 24 missing / n ^ 5 + 16 / n`
for every 4-set. Hence `S_p ≤ F_p(a)` up to `O(ω)`, with a gain that is proportional to the number of missing 5-sets with three vertices outside `A`.
This holds for all `a ≥ 9/20` and all `p ≥ 1`.
-/

namespace PowersFive

open Finset Powers

/-! ## Powers -/

theorem rpow_add_le {p x y : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ 1) : (x + y) ^ p ≤ x ^ p + p * y := by
  have h1 := rpow_sub_le hx (show x ≤ x + y by linarith) hp
  have h2 : (x + y) ^ (p - 1) ≤ 1 := Real.rpow_le_one (by linarith) h (by linarith)
  have h3 : p * (x + y) ^ (p - 1) * (x + y - x) ≤ p * y := by
    rw [add_sub_cancel_left, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    nlinarith
  linarith

theorem rpow_eq_mul {p x : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) : x ^ p = x ^ (p - 1) * x := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero, Real.zero_rpow (by linarith)]
  · rw [← Real.rpow_add_one h0.ne']; congr 1; ring

theorem rpow_le_mul {p x a : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) (hxa : x ≤ a) : x ^ p ≤ a ^ (p - 1) * x := by
  rw [rpow_eq_mul hp hx]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx hxa (by linarith)) hx

/-- `24 F_{5,p}` -/
theorem F_five {p : ℝ} (hp : 1 ≤ p) (a : ℝ) :
    24 * F 5 p a = a ^ 4 * (1 - a) ^ p + 4 * a ^ 3 * (1 - a) * a ^ p + 6 * a ^ 2 * (1 - a) ^ 2 * (1 - a) ^ p + 4 * a * (1 - a) ^ 3 * a ^ p := by
  have h := Base.factorial_mul_F (k := 5) (by norm_num) p a
  have h0 : ¬ Odd 0 := by decide
  have h1 : Odd 1 := by decide
  have h2 : ¬ Odd 2 := by decide
  have h3 : Odd 3 := by decide
  have h4 : ¬ Odd 4 := by decide
  have c2 : Nat.choose 4 2 = 6 := by decide
  have c3 : Nat.choose 4 3 = 4 := by decide
  simp only [sum_range_succ, range_zero, sum_empty, g, h0, h1, h2, h3, h4, ite_true, ite_false] at h
  norm_num [Nat.factorial, Real.zero_rpow (show p ≠ 0 by linarith), c2, c3] at h
  rw [h]

/-! ## One 4-set with three vertices outside `A` -/

/-- `α = a ^ (p - 1)`, `β = b ^ (p - 1)`, `s = (x + y) ^ p`. The left side of the first inequality is the contribution of the 4-set together with its share
of the contributions of the 4-sets with two and with four vertices outside `A`. -/
theorem one_set {a b α β p x y ω s α₀ c₀ K : ℝ} (hp : 1 ≤ p) (ha : 9 / 20 ≤ a) (hab : a + b = 1) (hα₀ : 0 < α₀) (hα₀1 : α₀ ≤ 1) (hα : α₀ ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hxa : x ≤ a) (hyb : y ≤ b) (hsx : s ≤ α * x + p * y) (hsy : s ≤ β * y + p * x)
    (hω : x ^ 4 * y ≤ ω) (hc₀ : 0 < c₀) (hc₀1 : (p + 2) * c₀ ≤ α₀ / 5) (hK : K * c₀ ^ 4 = 1) :
    s + 3 / 2 * β * x + 1 / 4 * α * y ≤ α * a + 3 / 2 * β * a - α₀ / 10 * (a - x) + (p + 1) * (K * ω) ∧ y ≤ 4 * (a - x) + K * ω := by
  have hK0 : 0 < K := by
    by_contra h
    push Not at h
    have : K * c₀ ^ 4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
    linarith
  have hω0 : 0 ≤ ω := le_trans (by positivity) hω
  have hKω : 0 ≤ K * ω := mul_nonneg hK0.le hω0
  have hax : 0 ≤ a - x := by linarith
  rcases le_or_gt c₀ x with h | h
  · have h1 : y ≤ K * ω := by
      have h2 : c₀ ^ 4 * y ≤ ω := (mul_le_mul_of_nonneg_right (by gcongr) hy0).trans hω
      have h3 := mul_le_mul_of_nonneg_left h2 hK0.le
      calc y = K * c₀ ^ 4 * y := by rw [hK, one_mul]
        _ = K * (c₀ ^ 4 * y) := by ring
        _ ≤ _ := h3
    refine ⟨?_, by linarith⟩
    have h4 : α₀ / 10 * (a - x) ≤ (α + 3 / 2 * β) * (a - x) := mul_le_mul_of_nonneg_right (by linarith) hax
    have h5 : (p + 1 / 4 * α) * y ≤ (p + 1) * (K * ω) := mul_le_mul (by linarith) h1 hy0 (by linarith)
    linarith
  · have hc3 : c₀ ≤ 1 / 15 := by nlinarith
    refine ⟨?_, by linarith⟩
    have h1 : (p + 3 / 2 * β) * x ≤ (p + 2) * c₀ := mul_le_mul (by linarith) h.le hx0 (by linarith)
    have h2 : β * y ≤ β * b := mul_le_mul_of_nonneg_left hyb hβ0
    have h3 : 1 / 4 * α * y ≤ 1 / 4 * α * b := mul_le_mul_of_nonneg_left hyb (by linarith)
    have h4 : 0 ≤ β * (3 / 2 * a - b) := mul_nonneg hβ0 (by linarith)
    have h5 : α₀ * (3 / 10) ≤ α * (a - b / 4) := mul_le_mul hα (by linarith) (by norm_num) (by linarith)
    have h6 : α₀ / 10 * (a - x) ≤ α₀ / 10 * 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h7 : 0 ≤ (p + 1) * (K * ω) := mul_nonneg (by linarith) hKω
    linarith

/-! ## The sums over the types -/

variable {n : ℕ} {G : KGraph 5 (Fin n)} {A : Finset (Fin n)}

theorem codeg_le_a (h : Setup G A) {T : Finset (Fin n)} (hT : T.card = 4) : ((G.nbhd T).card : ℝ) / n ≤ ratio A := by
  rw [ratio_eq]
  have := h.max T (by rw [hT])
  gcongr

/-- The parts of the codegree inside and outside `A`. -/
theorem codeg_parts (h : Setup G A) (T : Finset (Fin n)) :
    ((G.nbhd T).card : ℝ) / n = ((G.nbhd T ∩ A).card : ℝ) / n + ((G.nbhd T \ A).card : ℝ) / n ∧ 0 ≤ ((G.nbhd T ∩ A).card : ℝ) / n ∧
      0 ≤ ((G.nbhd T \ A).card : ℝ) / n ∧ ((G.nbhd T ∩ A).card : ℝ) / n ≤ ratio A ∧ ((G.nbhd T \ A).card : ℝ) / n ≤ 1 - ratio A ∧
      ((G.nbhd T ∩ A).card : ℝ) / n + ((G.nbhd T \ A).card : ℝ) / n ≤ 1 := by
  have hn := h.one_le
  have e : ((G.nbhd T).card : ℝ) / n = ((G.nbhd T ∩ A).card : ℝ) / n + ((G.nbhd T \ A).card : ℝ) / n := by
    rw [codeg_split (A := A) T]; push_cast; ring
  refine ⟨e, by positivity, by positivity, ?_, ?_, ?_⟩
  · rw [ratio_eq]
    gcongr
    exact inter_subset_right
  · rw [← compl_div hn A]
    gcongr
    exact subset_univ _
  · rw [← e]
    exact (codeg_div_mem hn _).2

/-- `ω` -/
noncomputable def omega (G : KGraph 5 (Fin n)) (A : Finset (Fin n)) : ℝ := 24 * (missing G A / (n : ℝ) ^ 5) + 16 * (1 / n)

/-- Every neighbourhood is almost contained in `A` or almost disjoint from `A`. -/
theorem parts_small (h : Setup G A) {T : Finset (Fin n)} (hT : T.card = 4) :
    (((G.nbhd T ∩ A).card : ℝ) / n) ^ 4 * (((G.nbhd T \ A).card : ℝ) / n) ≤ omega G A := by
  have hn := h.one_le
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨-, hx0, hy0, -, -, hxy⟩ := codeg_parts h T
  unfold omega
  obtain ⟨x, hx⟩ : ∃ x, x = ((G.nbhd T ∩ A).card : ℝ) / n := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = ((G.nbhd T \ A).card : ℝ) / n := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = missing G A / (n : ℝ) ^ 5 := ⟨_, rfl⟩
  have hxn : ((G.nbhd T ∩ A).card : ℝ) = x * n := by rw [hx, div_mul_cancel₀ _ hnR.ne']
  have hyn : ((G.nbhd T \ A).card : ℝ) = y * n := by rw [hy, div_mul_cancel₀ _ hnR.ne']
  have hmn : missing G A = m * (n : ℝ) ^ 5 := by rw [hm, div_mul_cancel₀ _ (pow_ne_zero 5 hnR.ne')]
  rw [← hx] at hx0 hxy ⊢
  rw [← hy] at hy0 hxy ⊢
  rw [← hm]
  have h3 := inter_mul_le h hT
  have h4 := choose_ge (r := 4) ((card_le_univ (G.nbhd T ∩ A)).trans (Fintype.card_fin n).le) (by norm_num)
  rw [hxn, show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num [Nat.factorial]] at h4
  norm_num at h4
  rw [hyn, hmn] at h3
  have h5 := (mul_le_mul_of_nonneg_right h4 (show 0 ≤ y * n by positivity)).trans h3
  have h6 : (x ^ 4 * y) * (n : ℝ) ^ 5 ≤ (24 * m + 16 * (1 / n) * y) * (n : ℝ) ^ 5 := by
    have e : 16 * (1 / (n : ℝ)) * y * (n : ℝ) ^ 5 = 16 * y * (n : ℝ) ^ 4 := by field_simp
    linarith
  have h7 := le_of_mul_le_mul_right h6 (by positivity)
  have h9 : 16 * (1 / (n : ℝ)) * y ≤ 16 * (1 / (n : ℝ)) := mul_le_of_le_one_right (by positivity) (by linarith)
  linarith

theorem sum_inter (G : KGraph 5 (Fin n)) (A : Finset (Fin n)) {j : ℕ} (hj : j ≤ 5) :
    ∑ T ∈ quad A j, ((G.nbhd T ∩ A).card : ℝ) / n = (5 - j) * (G.ne A j / n) := by
  have h := quad_inter G A j
  have h' : ∑ T ∈ quad A j, ((G.nbhd T ∩ A).card : ℝ) = (5 - j) * G.ne A j := by
    have : (∑ T ∈ quad A j, ((G.nbhd T ∩ A).card : ℝ)) = (((5 - j) * G.ne A j : ℕ) : ℝ) := by exact_mod_cast h
    rw [this, Nat.cast_mul, Nat.cast_sub hj]; norm_num
  rw [← sum_div, h']; ring

theorem sum_sdiff' (G : KGraph 5 (Fin n)) (A : Finset (Fin n)) (j : ℕ) :
    ∑ T ∈ quad A j, ((G.nbhd T \ A).card : ℝ) / n = (j + 1) * (G.ne A (j + 1) / n) := by
  have h := quad_sdiff G A j
  have h' : ∑ T ∈ quad A j, ((G.nbhd T \ A).card : ℝ) = (j + 1) * G.ne A (j + 1) := by exact_mod_cast h
  rw [← sum_div, h']; ring

theorem sum_two (h : Setup G A) {p : ℝ} (hp : 1 ≤ p) :
    ∑ T ∈ quad A 2, (((G.nbhd T).card : ℝ) / n) ^ p ≤ (1 - ratio A) ^ (p - 1) * (3 * (G.ne A 3 / n)) + p * (3 * (G.ne A 2 / n)) := by
  have h1 := sum_inter G A (j := 2) (by norm_num)
  have h2 := sum_sdiff' G A 2
  norm_num at h1 h2
  rw [← h1, ← h2, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun T _ => ?_
  obtain ⟨e, hx0, hy0, hxa, hyb, hxy⟩ := codeg_parts h T
  rw [e, add_comm]
  exact (rpow_add_le hp hy0 hx0 (by linarith)).trans (add_le_add_left (rpow_le_mul hp hy0 hyb) _)

theorem sum_four (h : Setup G A) {p : ℝ} (hp : 1 ≤ p) :
    ∑ T ∈ quad A 4, (((G.nbhd T).card : ℝ) / n) ^ p ≤ ratio A ^ (p - 1) * (G.ne A 4 / n) + p * (5 * (G.ne A 5 / n)) := by
  have h1 := sum_inter G A (j := 4) (by norm_num)
  have h2 := sum_sdiff' G A 4
  norm_num at h1 h2
  rw [← h1, ← h2, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun T _ => ?_
  obtain ⟨e, hx0, hy0, hxa, hyb, hxy⟩ := codeg_parts h T
  rw [e]
  exact (rpow_add_le hp hx0 hy0 hxy).trans (add_le_add_left (rpow_le_mul hp hx0 hxa) _)

/-- The 4-sets with three vertices outside `A`, together with their shares of the others. -/
theorem sum_three (h : Setup G A) {p α₀ c₀ K : ℝ} (hp : 1 ≤ p) (ha : 9 / 20 ≤ ratio A) (hα₀ : 0 < α₀) (hα₀1 : α₀ ≤ 1) (hα : α₀ ≤ ratio A ^ (p - 1))
    (hc₀ : 0 < c₀) (hc₀1 : (p + 2) * c₀ ≤ α₀ / 5) (hK : K * c₀ ^ 4 = 1) :
    ∑ T ∈ quad A 3, (((G.nbhd T).card : ℝ) / n) ^ p + 3 / 2 * (1 - ratio A) ^ (p - 1) * (2 * (G.ne A 3 / n)) +
        1 / 4 * ratio A ^ (p - 1) * (4 * (G.ne A 4 / n)) ≤
      (quad A 3).card * (ratio A ^ (p - 1) * ratio A + 3 / 2 * (1 - ratio A) ^ (p - 1) * ratio A + (p + 1) * (K * omega G A)) -
        α₀ / 10 * ((quad A 3).card * ratio A - 2 * (G.ne A 3 / n)) ∧
    4 * (G.ne A 4 / n) ≤ 4 * ((quad A 3).card * ratio A - 2 * (G.ne A 3 / n)) + (quad A 3).card * (K * omega G A) := by
  have h1 := sum_inter G A (j := 3) (by norm_num)
  have h2 := sum_sdiff' G A 3
  norm_num at h1 h2
  obtain ⟨ha0, ha1⟩ := ratio_mem_unit h.one_le A
  have hb0 : 0 ≤ 1 - ratio A := by linarith
  have hα1 : ratio A ^ (p - 1) ≤ 1 := Real.rpow_le_one ha0 ha1 (by linarith)
  have hβ0 : 0 ≤ (1 - ratio A) ^ (p - 1) := Real.rpow_nonneg hb0 _
  have hβ1 : (1 - ratio A) ^ (p - 1) ≤ 1 := Real.rpow_le_one hb0 (by linarith) (by linarith)
  have hone := fun (T : Finset (Fin n)) (hT : T ∈ quad A 3) =>
    have hc := codeg_parts h T
    one_set (ω := omega G A) (s := (((G.nbhd T).card : ℝ) / n) ^ p) hp ha (show ratio A + (1 - ratio A) = 1 by ring) hα₀ hα₀1 hα hα1 hβ0 hβ1
      hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1
      (by rw [hc.1]; exact (rpow_add_le hp hc.2.1 hc.2.2.1 hc.2.2.2.2.2).trans (add_le_add_left (rpow_le_mul hp hc.2.1 hc.2.2.2.1) _))
      (by
        rw [hc.1, add_comm]
        exact (rpow_add_le hp hc.2.2.1 hc.2.1 (by linarith [hc.2.2.2.2.2])).trans (add_le_add_left (rpow_le_mul hp hc.2.2.1 hc.2.2.2.2.1) _))
      (parts_small h (quad_card hT)) hc₀ hc₀1 hK
  rw [← h1, ← h2]
  constructor
  · have h3 := sum_le_sum fun T hT => (hone T hT).1
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h3
    linarith
  · have h3 := sum_le_sum fun T hT => (hone T hT).2
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h3
    linarith

set_option maxHeartbeats 1000000 in
/-- The value and the distance in terms of `μ`, a bound for the number of missing 5-sets with three vertices outside `A`, divided by `n ^ 5`. -/
theorem core (h : Setup G A) {p α₀ c₀ K : ℝ} (hp : 1 ≤ p) (ha : 9 / 20 ≤ ratio A) (hα₀ : 0 < α₀) (hα₀1 : α₀ ≤ 1) (hα : α₀ ≤ ratio A ^ (p - 1))
    (hc₀ : 0 < c₀) (hc₀1 : (p + 2) * c₀ ≤ α₀ / 5) (hK : K * c₀ ^ 4 = 1) (hnu : 1 / (n : ℝ) ≤ 1 / 800) :
    ∃ μ : ℝ, 0 ≤ μ ∧ Sn G p / (n : ℝ) ^ 4 + α₀ / 5 * μ ≤ F 5 p (ratio A) + ((p + 1) * K + 28 * p) * omega G A ∧
      (dist G (odd 5 A) : ℝ) / (n : ℝ) ^ 5 ≤ (K + 7) * omega G A + 3 * μ := by
  have hn := h.one_le
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn4 : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
  have hn5 : (0 : ℝ) < (n : ℝ) ^ 5 := by positivity
  have hbe := compl_div hn A
  obtain ⟨ha0, ha1⟩ := ratio_mem_unit hn A
  have hAc : (A.card : ℝ) = ratio A * n := by rw [ratio_eq]; field_simp
  have hBc : ((univ \ A).card : ℝ) = (1 - ratio A) * n := by rw [← hbe]; field_simp
  have hK0 : 0 < K := by
    by_contra hc
    push Not at hc
    have : K * c₀ ^ 4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (by positivity)
    linarith
  have hsplit : Sn G p = ∑ j ∈ range 5, ∑ T ∈ quad A j, (((G.nbhd T).card : ℝ) / n) ^ p := by
    unfold Sn quad
    refine (sum_fiberwise_of_maps_to (fun T hT => ?_) _).symm
    have := (card_le_card (sdiff_subset (s := T) (t := A))).trans (mem_powersetCard.1 hT).2.le
    exact mem_range.2 (by unfold typ; omega)
  have h0 : ∑ T ∈ quad A 0, (((G.nbhd T).card : ℝ) / n) ^ p ≤ (quad A 0).card * (1 - ratio A) ^ p := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun T hT => ?_
    rw [quad_zero] at hT
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hT
    refine Real.rpow_le_rpow (codeg_div_mem hn _).1 ?_ (by linarith)
    rw [← hbe]
    gcongr
    exact nbhd_subset_compl h h1 h2
  have h1 : ∑ T ∈ quad A 1, (((G.nbhd T).card : ℝ) / n) ^ p ≤ (quad A 1).card * ratio A ^ p := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun T hT => Real.rpow_le_rpow (codeg_div_mem hn _).1 (codeg_le_a h (quad_card hT)) (by linarith)
  have h2 := sum_two h hp
  obtain ⟨h3, h3'⟩ := sum_three h hp ha hα₀ hα₀1 hα hc₀ hc₀1 hK
  have h4 := sum_four h hp
  -- the numbers of 4-sets
  have q2 := choose_le A.card 2
  have q3 := choose_le A.card 3
  have q4 := choose_le A.card 4
  have r3 := choose_le (univ \ A).card 3
  have s4 := choose_le n 4
  have t4 := choose_ge (r := 4) ((card_le_univ A).trans (Fintype.card_fin n).le) (by norm_num)
  norm_num [Nat.factorial] at q2 q3 q4 r3 s4 t4
  have c0 := card_quad A 0 (by norm_num)
  have c1 := card_quad A 1 (by norm_num)
  have c3 := card_quad A 3 (by norm_num)
  norm_num at c0 c1 c3
  have hM3 := Mthree_nonneg G A
  have hd := dist_le_missing h
  have hE2 := two_ne_two h
  have hE5 := choose_mul_ne_five h
  unfold Mthree at hM3 hd
  -- normalised quantities
  obtain ⟨a, hae⟩ : ∃ a, a = ratio A := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 1 - ratio A := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = missing G A / (n : ℝ) ^ 5 := ⟨_, rfl⟩
  have hmn : missing G A = m * (n : ℝ) ^ 5 := by rw [hm, div_mul_cancel₀ _ (pow_ne_zero 5 hnR.ne')]
  have hm0 : 0 ≤ m := by rw [hm]; exact div_nonneg (missing_nonneg h) hn5.le
  obtain ⟨ω, hω⟩ : ∃ ω, ω = omega G A := ⟨_, rfl⟩
  have hωe : ω = 24 * m + 16 * (1 / n) := by rw [hω, omega, hm]
  have hν0 : 0 < 1 / (n : ℝ) := by positivity
  have hω0 : 0 ≤ ω := by rw [hωe]; positivity
  have hE : ∀ j, ∃ E, 0 ≤ E ∧ (G.ne A j : ℝ) = E * (n : ℝ) ^ 5 ∧ (G.ne A j : ℝ) / n = E * (n : ℝ) ^ 4 :=
    fun j => ⟨(G.ne A j : ℝ) / (n : ℝ) ^ 5, by positivity, by field_simp, by field_simp⟩
  obtain ⟨E2, hE20, e2, e2'⟩ := hE 2
  obtain ⟨E3, hE30, e3, e3'⟩ := hE 3
  obtain ⟨E4, hE40, e4, e4'⟩ := hE 4
  obtain ⟨E5, hE50, e5, e5'⟩ := hE 5
  rw [rpow_eq_mul hp (show 0 ≤ 1 - ratio A by linarith)] at h0
  rw [rpow_eq_mul hp ha0] at h1
  have hFe := F_five hp (ratio A)
  rw [rpow_eq_mul hp (show 0 ≤ 1 - ratio A by linarith), rpow_eq_mul hp ha0] at hFe
  rw [e3', e2'] at h2
  rw [e3', e4', ← hω] at h3
  rw [e3', e4', ← hω] at h3'
  rw [e4', e5'] at h4
  rw [hmn, e2] at hE2
  rw [hmn, e5] at hE5
  rw [e3] at hM3
  rw [hmn, e2, e3, e4, e5] at hd
  have hα0 : 0 ≤ ratio A ^ (p - 1) := Real.rpow_nonneg ha0 _
  have hα1 : ratio A ^ (p - 1) ≤ 1 := Real.rpow_le_one ha0 ha1 (by linarith)
  have hβ0 : 0 ≤ (1 - ratio A) ^ (p - 1) := Real.rpow_nonneg (by linarith) _
  have hβ1 : (1 - ratio A) ^ (p - 1) ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by linarith)
  obtain ⟨α, hαe⟩ : ∃ α, α = ratio A ^ (p - 1) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = (1 - ratio A) ^ (p - 1) := ⟨_, rfl⟩
  rw [← hαe] at hα0 hα1 h1 h3 h4 hFe
  rw [← hβ] at hβ0 hβ1 h0 h2 h3 hFe
  rw [← hω, ← hae]
  rw [← hae] at ha ha0 ha1 hAc h1 h3 h3' hFe
  rw [hae, ← hb] at hFe
  rw [← hae] at hFe
  rw [← hb] at hBc h0
  have hab : a + b = 1 := by rw [hb, hae]; ring
  have hb0 : 0 ≤ b := by linarith
  have hb1 : b ≤ 1 := by linarith
  rw [hAc] at q2 q3 q4 t4
  rw [hBc] at r3
  have hνn : ∀ x : ℝ, x * (n : ℝ) ^ 4 = x * (1 / n) * (n : ℝ) ^ 5 := by intro x; field_simp
  -- few edges with two or five vertices outside `A`
  have hE2' : E2 ≤ ω := by
    have k1 : 2 * E2 * (n : ℝ) ^ 5 ≤ (1 / n + 4 * m) * (n : ℝ) ^ 5 := by
      have := hνn 1
      linarith
    have := le_of_mul_le_mul_right k1 hn5
    linarith
  have hC4 : 1 / 100 * ((n : ℝ) ^ 4 / 24) ≤ (A.card.choose 4 : ℝ) := by
    refine le_trans ?_ t4
    have k1 : (9 / 20 : ℝ) ^ 4 ≤ a ^ 4 := by gcongr
    have k2 := mul_le_mul_of_nonneg_right k1 hn4.le
    have k3 : 16 * (n : ℝ) ^ 3 = 16 * (1 / n) * (n : ℝ) ^ 4 := by field_simp
    have k4 : 16 * (1 / (n : ℝ)) * (n : ℝ) ^ 4 ≤ 1 / 50 * (n : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (by linarith) hn4.le
    norm_num at k2
    rw [mul_pow]
    linarith
  have hE5' : E5 ≤ 5 * ω := by
    have k1 := mul_le_mul_of_nonneg_right hC4 (show 0 ≤ E5 * (n : ℝ) ^ 5 by positivity)
    have k2 := mul_le_mul_of_nonneg_left s4 (show 0 ≤ m * (n : ℝ) ^ 5 by positivity)
    have k3 : 1 / 100 * E5 * ((n : ℝ) ^ 4 / 24 * (n : ℝ) ^ 5) ≤ m * ((n : ℝ) ^ 4 / 24 * (n : ℝ) ^ 5) := by linarith
    have := le_of_mul_le_mul_right k3 (by positivity)
    linarith
  -- the 4-sets of the types 0, 1, 3
  have d0 : ((quad A 0).card : ℝ) ≤ a ^ 4 / 24 * (n : ℝ) ^ 4 := by
    rw [c0]; refine q4.trans (le_of_eq ?_); ring
  have d1 : ((quad A 1).card : ℝ) ≤ a ^ 3 * b / 6 * (n : ℝ) ^ 4 := by
    rw [c1, Nat.cast_mul, hBc]
    refine (mul_le_mul_of_nonneg_left q3 (by positivity)).trans (le_of_eq ?_); ring
  obtain ⟨q, hq⟩ : ∃ q, q = ((quad A 3).card : ℝ) / (n : ℝ) ^ 4 := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; exact div_nonneg (Nat.cast_nonneg _) hn4.le
  have hqn : ((quad A 3).card : ℝ) = q * (n : ℝ) ^ 4 := by rw [hq, div_mul_cancel₀ _ hn4.ne']
  have hq1 : q ≤ a * b ^ 3 / 6 := by
    refine le_of_mul_le_mul_right ?_ hn4
    rw [← hqn, c3, Nat.cast_mul, hAc]
    refine (mul_le_mul_of_nonneg_right r3 (by positivity)).trans (le_of_eq ?_); ring
  have hq2 : q ≤ 1 := by
    have : a * b ^ 3 ≤ 1 * 1 := mul_le_mul ha1 (pow_le_one₀ hb0 hb1) (by positivity) zero_le_one
    linarith
  -- the count of the 5-sets with three vertices outside `A`
  have hQ3 : ((univ \ A).card.choose 3 : ℝ) * (A.card.choose 2 : ℝ) ≤ q * a / 2 * (n : ℝ) ^ 5 := by
    have k1 : ((univ \ A).card.choose 3 : ℝ) * (a * n) = q * (n : ℝ) ^ 4 := by rw [← hqn, c3, Nat.cast_mul, hAc]
    refine (mul_le_mul_of_nonneg_left q2 (by positivity)).trans (le_of_eq ?_)
    calc ((univ \ A).card.choose 3 : ℝ) * ((a * n) ^ 2 / 2) = ((univ \ A).card.choose 3 : ℝ) * (a * n) * (a * n / 2) := by ring
      _ = _ := by rw [k1]; ring
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = q * a / 2 - E3 := ⟨_, rfl⟩
  have hμ0 : 0 ≤ μ := by
    have : E3 * (n : ℝ) ^ 5 ≤ q * a / 2 * (n : ℝ) ^ 5 := by linarith
    linarith [le_of_mul_le_mul_right this hn5]
  have hKω : 0 ≤ K * ω := by positivity
  rw [hqn] at h3 h3'
  have f0 := mul_le_mul_of_nonneg_right d0 (show 0 ≤ β * b by positivity)
  have f1 := mul_le_mul_of_nonneg_right d1 (show 0 ≤ α * a by positivity)
  have hE4' : E4 ≤ 2 * μ + K * ω := by
    have k1 : 4 * E4 * (n : ℝ) ^ 4 ≤ (4 * (q * a - 2 * E3) + q * (K * ω)) * (n : ℝ) ^ 4 := by linarith
    have k2 := le_of_mul_le_mul_right k1 hn4
    have k3 : q * (K * ω) ≤ 1 * (K * ω) := mul_le_mul_of_nonneg_right hq2 hKω
    linarith
  refine ⟨μ, hμ0, ?_, ?_⟩
  · have hS : Sn G p / (n : ℝ) ^ 4 ≤ a ^ 4 / 24 * (β * b) + a ^ 3 * b / 6 * (α * a) + p * (3 * E2) + p * (5 * E5) +
        q * (α * a + 3 / 2 * β * a + (p + 1) * (K * ω)) - α₀ / 10 * (q * a - 2 * E3) := by
      rw [div_le_iff₀ hn4, hsplit]
      simp only [sum_range_succ, range_zero, sum_empty, zero_add]
      linarith
    have k1 := mul_le_mul_of_nonneg_left hE2' (show 0 ≤ p by linarith)
    have k2 := mul_le_mul_of_nonneg_left hE5' (show 0 ≤ p by linarith)
    have k3 : q * ((p + 1) * (K * ω)) ≤ 1 * ((p + 1) * (K * ω)) := mul_le_mul_of_nonneg_right hq2 (by positivity)
    have k4 := mul_le_mul_of_nonneg_right hq1 (show 0 ≤ α * a + 3 / 2 * β * a by positivity)
    rw [hμ]
    linarith
  · rw [div_le_iff₀ hn5]
    refine hd.trans ?_
    have k2 : m + E2 + (q * a / 2 - E3) + E4 + E5 ≤ (K + 7) * ω + 3 * μ := by linarith
    have := mul_le_mul_of_nonneg_right k2 hn5.le
    linarith

end PowersFive
