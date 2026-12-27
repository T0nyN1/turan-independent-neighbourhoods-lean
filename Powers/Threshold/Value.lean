import Powers.Threshold.Limit

/-!
# Values of the construction: the union bound, equal parts, and three equal parts for `k = 6` and `k = 7`
-/

namespace Powers

open Finset

set_option linter.unusedSectionVars false

variable {k h : ℕ} [NeZero h]

theorem sum_tuples (r : ℕ) (w : ZMod h → ℝ) : ∑ y : Fin r → ZMod h, ∏ j, w (y j) = (∑ i, w i) ^ r := by
  rw [← Fintype.piFinset_univ, ← prod_univ_sum, prod_const, card_univ, Fintype.card_fin]

theorem tup_univ_ge (r : ℕ) (w : ZMod h → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    1 - ∑ i, (1 - w i) ^ r ≤ tup r w univ := by
  have h1 : ∀ i, (1 - w i) ^ r = ∑ y : Fin r → ZMod h, ∏ j, (if y j = i then 0 else w (y j)) := by
    intro i
    rw [sum_tuples r (fun a => if a = i then 0 else w a)]
    congr 1
    rw [← hw1, ← add_sum_erase _ w (mem_univ i), ← add_sum_erase _ (fun a => if a = i then 0 else w a) (mem_univ i)]
    simp only [ite_true, zero_add, add_sub_cancel_left]
    exact sum_congr rfl fun a ha => by rw [ite_eq_right (ne_of_mem_erase ha)]
  have h2 : (1 : ℝ) = ∑ y : Fin r → ZMod h, ∏ j, w (y j) := by rw [sum_tuples, hw1, one_pow]
  rw [sub_le_iff_le_add]
  simp only [h1]
  rw [sum_comm, h2]
  unfold tup
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have h3 : ∀ i, 0 ≤ ∏ j, (if y j = i then 0 else w (y j)) := fun i => prod_nonneg fun j _ => by
    split_ifs
    · exact le_refl _
    · exact hw0 _
  by_cases hy : univ.image y = univ
  · rw [ite_eq_left hy]
    have := sum_nonneg fun i (_ : i ∈ (univ : Finset (ZMod h))) => h3 i
    linarith
  · rw [ite_eq_right hy, zero_add]
    have h4 : ∃ i, i ∉ univ.image y := by
      by_contra hcon
      push Not at hcon
      exact hy (eq_univ_iff_forall.2 hcon)
    obtain ⟨i, hi⟩ := h4
    refine le_trans (le_of_eq ?_) (single_le_sum (fun i _ => h3 i) (mem_univ i))
    refine prod_congr rfl fun j _ => ?_
    rw [ite_eq_right]
    intro h
    exact hi (h ▸ mem_image_of_mem y (mem_univ j))

theorem tup_nonneg (r : ℕ) (w : ZMod h → ℝ) (hw0 : ∀ i, 0 ≤ w i) (I : Finset (ZMod h)) : 0 ≤ tup r w I := by
  refine sum_nonneg fun y _ => ?_
  split_ifs
  · exact prod_nonneg fun _ _ => hw0 _
  · exact le_refl _

/-- The union bound. -/
theorem ao_union (hk : 3 ≤ k) {p : ℝ} (hp : 1 ≤ p) (hAO : AsympOptimal k p) (w : ZMod h → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    (∑ i, (1 - w i) ^ p) * (1 - ∑ i, (1 - w i) ^ (k - 1)) ≤ h * (((k - 1).factorial : ℝ) * lam k p) := by
  have hh : (0 : ℝ) ≤ (h : ℝ) - 1 := by
    have : (1 : ℝ) ≤ h := by exact_mod_cast NeZero.one_le (n := h)
    linarith
  have hw2 : ∀ i, 0 ≤ 1 - w i := by
    intro i
    have := single_le_sum (fun j _ => hw0 j) (mem_univ i)
    rw [hw1] at this
    linarith
  refine le_trans ?_ (ao_bound hk hp hAO w hw0 hw1)
  have h1 := mul_le_mul_of_nonneg_left (tup_univ_ge (k - 1) w hw0 hw1) (sum_nonneg fun i (_ : i ∈ (univ : Finset (ZMod h))) => Real.rpow_nonneg (hw2 i) p)
  have h2 : 0 ≤ ∑ m, ((h : ℝ) - 1) * w m ^ p * tup (k - 1) w (univ.erase m) := sum_nonneg fun m _ =>
    mul_nonneg (mul_nonneg hh (Real.rpow_nonneg (hw0 m) _)) (tup_nonneg _ _ hw0 _)
  linarith

/-- `h` equal parts. -/
theorem ao_equal (h : ℕ) (hh : 1 ≤ h) (hk : 3 ≤ k) {p : ℝ} (hp : 1 ≤ p) (hAO : AsympOptimal k p) :
    (1 - 1 / (h : ℝ)) ^ p * (1 - h * (1 - 1 / (h : ℝ)) ^ (k - 1)) ≤ ((k - 1).factorial : ℝ) * lam k p := by
  have : NeZero h := ⟨by omega⟩
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have h1 := ao_union (h := h) hk hp hAO (fun _ => 1 / (h : ℝ)) (fun _ => by positivity)
    (by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; field_simp)
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h1
  refine le_of_mul_le_mul_left ?_ hh'
  linarith

theorem tup_const (r : ℕ) (d : ℝ) (I : Finset (ZMod h)) :
    tup r (fun _ => d) I = ((univ : Finset (Fin r → ZMod h)).filter fun y => univ.image y = I).card * d ^ r := by
  unfold tup
  simp only [prod_const, card_univ, Fintype.card_fin]
  rw [← sum_filter, sum_const, nsmul_eq_mul]

theorem count5 : ((univ : Finset (Fin 5 → ZMod 3)).filter fun y => univ.image y = univ).card = 150 := by decide +kernel
theorem count5' : ∀ m : ZMod 3, ((univ : Finset (Fin 5 → ZMod 3)).filter fun y => univ.image y = univ.erase m).card = 30 := by decide +kernel
theorem count6 : ((univ : Finset (Fin 6 → ZMod 3)).filter fun y => univ.image y = univ).card = 540 := by decide +kernel
theorem count6' : ∀ m : ZMod 3, ((univ : Finset (Fin 6 → ZMod 3)).filter fun y => univ.image y = univ.erase m).card = 62 := by decide +kernel

/-- Three equal parts for `k = 6`. -/
theorem ao_six {p : ℝ} (hp : 1 ≤ p) (hAO : AsympOptimal 6 p) :
    150 / 243 * (2 / 3 : ℝ) ^ p + 60 / 243 * (1 / 3 : ℝ) ^ p ≤ ((6 - 1).factorial : ℝ) * lam 6 p := by
  have h1 := ao_bound (h := 3) (by norm_num) hp hAO (fun _ => 1 / 3) (fun _ => by norm_num)
    (by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; norm_num)
  simp only [tup_const, count5, count5', sum_const, card_univ, ZMod.card, nsmul_eq_mul, show 6 - 1 = 5 from rfl] at h1
  have h2 : (1 - 1 / 3 : ℝ) = 2 / 3 := by norm_num
  rw [h2] at h1
  push_cast at h1 ⊢
  linarith

/-- Three equal parts for `k = 7`. -/
theorem ao_seven {p : ℝ} (hp : 1 ≤ p) (hAO : AsympOptimal 7 p) :
    540 / 729 * (2 / 3 : ℝ) ^ p + 124 / 729 * (1 / 3 : ℝ) ^ p ≤ ((7 - 1).factorial : ℝ) * lam 7 p := by
  have h1 := ao_bound (h := 3) (by norm_num) hp hAO (fun _ => 1 / 3) (fun _ => by norm_num)
    (by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; norm_num)
  simp only [tup_const, count6, count6', sum_const, card_univ, ZMod.card, nsmul_eq_mul, show 7 - 1 = 6 from rfl] at h1
  have h2 : (1 - 1 / 3 : ℝ) = 2 / 3 := by norm_num
  rw [h2] at h1
  push_cast at h1 ⊢
  linarith

end Powers
