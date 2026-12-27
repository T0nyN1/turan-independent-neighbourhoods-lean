import Mathlib

/-!
# Coefficientwise comparison of polynomials in four variables through one large number

Two polynomials with natural coefficients are evaluated at `X i = 2 ^ ((w + 1) e i)`, where `e` are the strides of a box `D` of exponents. If all
coefficients are smaller than `2 ^ w`, then a bit test on the two numbers shows that every coefficient of `P` is at most the coefficient of `Q`.

**What a consumer supplies:** `P`, `Q`, the box `D`, the width `w`, the degree bounds (`inBox_of_degree`), the two size bounds `eval 1 < 2 ^ w`, and the bit test
as a kernel computation. **What comes out:** `coeff_le`, and `real_le` for all nonnegative real points.
-/

namespace PowersFive.Low.Kron

open Finset MvPolynomial

/-- Position of a monomial for the box `D`. -/
def pos (D : Fin 4 → ℕ) (m : Fin 4 → ℕ) : ℕ := m 0 + D 0 * (m 1 + D 1 * (m 2 + D 2 * m 3))

/-- Number of positions. -/
def size (D : Fin 4 → ℕ) : ℕ := D 0 * (D 1 * (D 2 * D 3))

/-- The strides. -/
def stride (D : Fin 4 → ℕ) : Fin 4 → ℕ := ![1, D 0, D 0 * D 1, D 0 * D 1 * D 2]

theorem pos_eq (D m : Fin 4 → ℕ) : pos D m = ∑ i, stride D i * m i := by
  simp only [pos, stride, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

theorem radix {d a a' b b' : ℕ} (h : a < d) (h' : a' < d) (e : a + d * b = a' + d * b') : a = a' ∧ b = b' := by
  have hd : 0 < d := by omega
  have h1 := congrArg (· % d) e
  have h2 := congrArg (· / d) e
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h', Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt h,
    Nat.div_eq_of_lt h', zero_add] at h1 h2
  exact ⟨h1, h2⟩

theorem radix_lt {d a b n : ℕ} (h : a < d) (hb : b < n) : a + d * b < d * n := by
  calc a + d * b < d * (b + 1) := by rw [mul_add, mul_one]; omega
    _ ≤ d * n := Nat.mul_le_mul_left _ hb

theorem pos_lt {D m : Fin 4 → ℕ} (h : ∀ i, m i < D i) : pos D m < size D :=
  radix_lt (h 0) (radix_lt (h 1) (radix_lt (h 2) (h 3)))

theorem pos_inj {D m m' : Fin 4 → ℕ} (h : ∀ i, m i < D i) (h' : ∀ i, m' i < D i) (e : pos D m = pos D m') : m = m' := by
  obtain ⟨h0, e1⟩ := radix (h 0) (h' 0) e
  obtain ⟨h1, e2⟩ := radix (h 1) (h' 1) e1
  obtain ⟨h2, h3⟩ := radix (h 2) (h' 2) e2
  funext i; fin_cases i
  exacts [h0, h1, h2, h3]

/-- The number with the digits `f j` in the base `t`. -/
def num (t : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ j ∈ range n, f j * t ^ j

theorem num_succ (t : ℕ) (f : ℕ → ℕ) (n : ℕ) : num t f (n + 1) = f 0 + t * num t (fun j => f (j + 1)) n := by
  unfold num
  rw [sum_range_succ', mul_sum, pow_zero, mul_one, add_comm]
  congr 1
  exact sum_congr rfl fun j _ => by ring

/-- If the top bits of all digits are set, then all digits are at least `2 ^ w`. -/
theorem land_num (w : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ j < n, f j < 2 ^ (w + 1)) →
    num (2 ^ (w + 1)) f n &&& num (2 ^ (w + 1)) (fun _ => 2 ^ w) n = num (2 ^ (w + 1)) (fun _ => 2 ^ w) n → ∀ j < n, 2 ^ w ≤ f j := by
  intro n
  induction n with
  | zero => intro f _ _ j hj; omega
  | succ n ih =>
    intro f hf e
    have hz : 0 < 2 ^ (w + 1) := by positivity
    have hn : 2 ^ w < 2 ^ (w + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hv := hf 0 (by omega)
    rw [num_succ, num_succ] at e
    have e1 := congrArg (· % 2 ^ (w + 1)) e
    have e2 := congrArg (· / 2 ^ (w + 1)) e
    simp only [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hn] at e1
    simp only [Nat.and_div_two_pow, Nat.add_mul_div_left _ _ hz, Nat.div_eq_of_lt hv, Nat.div_eq_of_lt hn, zero_add] at e2
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [← e1]; exact Nat.and_le_left
    · have := ih (fun j => f (j + 1)) (fun i hi => hf _ (by omega)) e2 (j - 1) (by omega)
      rwa [Nat.sub_add_cancel h0] at this

/-- The polynomial has only monomials in the box. -/
def InBox (D : Fin 4 → ℕ) (P : MvPolynomial (Fin 4) ℕ) : Prop := ∀ m ∈ P.support, ∀ i, m i < D i

/-- The digit at the position `j`. -/
noncomputable def dig (D : Fin 4 → ℕ) (P : MvPolynomial (Fin 4) ℕ) (j : ℕ) : ℕ := ∑ m ∈ P.support.filter (fun m : Fin 4 →₀ ℕ => pos D m = j), P.coeff m

theorem eval_kron {D : Fin 4 → ℕ} {P : MvPolynomial (Fin 4) ℕ} (h : InBox D P) (t : ℕ) :
    eval (fun i => t ^ stride D i) P = num t (dig D P) (size D) := by
  rw [eval_eq']
  unfold num dig
  rw [← sum_fiberwise_of_maps_to (s := P.support) (t := range (size D)) (g := fun m => pos D m) fun m hm => mem_range.2 (pos_lt (h m hm))]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun m hm => ?_
  rw [← (mem_filter.1 hm).2, pos_eq, ← prod_pow_eq_pow_sum]
  congr 1
  exact prod_congr rfl fun i _ => by rw [← pow_mul]

theorem dig_le (D : Fin 4 → ℕ) (P : MvPolynomial (Fin 4) ℕ) (j : ℕ) : dig D P j ≤ eval (fun _ => 1) P := by
  rw [eval_eq']
  simp only [one_pow, prod_const_one, mul_one]
  exact sum_le_sum_of_subset (filter_subset _ _)

theorem dig_pos {D : Fin 4 → ℕ} {P : MvPolynomial (Fin 4) ℕ} (h : InBox D P) {m : Fin 4 →₀ ℕ} (hm : ∀ i, m i < D i) : dig D P (pos D m) = P.coeff m := by
  unfold dig
  by_cases h1 : m ∈ P.support
  · rw [sum_eq_single_of_mem (s := P.support.filter fun m' : Fin 4 →₀ ℕ => pos D m' = pos D m) m (mem_filter.2 ⟨h1, rfl⟩)]
    intro m' hm' hne
    exact absurd (DFunLike.coe_injective (pos_inj (h m' (mem_filter.1 hm').1) hm (mem_filter.1 hm').2)) hne
  · rw [notMem_support_iff.1 h1]
    refine sum_eq_zero fun m' hm' => ?_
    have := DFunLike.coe_injective (pos_inj (h m' (mem_filter.1 hm').1) hm (mem_filter.1 hm').2)
    exact absurd (this ▸ (mem_filter.1 hm').1) h1

/-- The bit test. -/
theorem coeff_le {D : Fin 4 → ℕ} {P Q : MvPolynomial (Fin 4) ℕ} {w : ℕ} (hP : InBox D P) (hQ : InBox D Q) (h1 : eval (fun _ => 1) P < 2 ^ w)
    (h2 : eval (fun _ => 1) Q < 2 ^ w)
    (h : (num (2 ^ (w + 1)) (fun _ => 2 ^ w) (size D) + eval (fun i => (2 ^ (w + 1)) ^ stride D i) Q - eval (fun i => (2 ^ (w + 1)) ^ stride D i) P) &&&
      num (2 ^ (w + 1)) (fun _ => 2 ^ w) (size D) = num (2 ^ (w + 1)) (fun _ => 2 ^ w) (size D)) : ∀ m ∈ P.support, P.coeff m ≤ Q.coeff m := by
  intro m hm
  rw [eval_kron hP, eval_kron hQ] at h
  have hp : ∀ j, dig D P j < 2 ^ w := fun j => (dig_le D P j).trans_lt h1
  have hq : ∀ j, dig D Q j < 2 ^ w := fun j => (dig_le D Q j).trans_lt h2
  have e : num (2 ^ (w + 1)) (fun _ => 2 ^ w) (size D) + num (2 ^ (w + 1)) (dig D Q) (size D) - num (2 ^ (w + 1)) (dig D P) (size D) =
      num (2 ^ (w + 1)) (fun j => 2 ^ w + dig D Q j - dig D P j) (size D) := by
    refine Nat.sub_eq_of_eq_add ?_
    unfold num
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← add_mul, ← add_mul, Nat.sub_add_cancel ((hp j).le.trans (Nat.le_add_right _ _))]
  rw [e] at h
  have h3 := land_num w _ _ (fun j _ => by
    have := hq j; have := hp j; have : 2 ^ (w + 1) = 2 ^ w + 2 ^ w := by ring
    omega) h (pos D m) (pos_lt (hP m hm))
  rw [dig_pos hP (hP m hm), dig_pos hQ (hP m hm)] at h3
  have := hp (pos D m)
  rw [dig_pos hP (hP m hm)] at this
  omega

/-- The inequality for nonnegative reals. -/
theorem real_le {P Q : MvPolynomial (Fin 4) ℕ} (h : ∀ m ∈ P.support, P.coeff m ≤ Q.coeff m) {s : Fin 4 → ℝ} (hs : ∀ i, 0 ≤ s i) :
    eval₂ (Nat.castRingHom ℝ) s P ≤ eval₂ (Nat.castRingHom ℝ) s Q := by
  rw [eval₂_eq', eval₂_eq']
  have hn : ∀ m : Fin 4 →₀ ℕ, 0 ≤ ∏ i, s i ^ m i := fun m => prod_nonneg fun i _ => pow_nonneg (hs i) _
  calc _ ≤ ∑ m ∈ P.support, (Nat.castRingHom ℝ) (Q.coeff m) * ∏ i, s i ^ m i :=
        sum_le_sum fun m hm => mul_le_mul_of_nonneg_right (by simpa using h m hm) (hn m)
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun m _ _ => mul_nonneg (by simp) (hn m)
        have h1 := h m hm
        have h2 := Nat.pos_of_ne_zero (mem_support_iff.1 hm)
        exact mem_support_iff.2 (by omega)

theorem inBox_of_degree {D : Fin 4 → ℕ} {P : MvPolynomial (Fin 4) ℕ} (h : ∀ i, degreeOf i P < D i) : InBox D P := fun _ hm i =>
  lt_of_le_of_lt (monomial_le_degreeOf i hm) (h i)

/-! ### Coefficient bounds in place of the value at `1`, and numbers as polynomials -/

theorem coeff_lt {P : MvPolynomial (Fin 4) ℕ} {B : ℕ} (h : eval (fun _ => 1) P < B) (m : Fin 4 →₀ ℕ) : P.coeff m < B := by
  by_cases hm : m ∈ P.support
  · refine lt_of_le_of_lt ?_ h
    rw [eval_eq']
    simp only [one_pow, prod_const_one, mul_one]
    exact single_le_sum (f := fun m => P.coeff m) (fun _ _ => Nat.zero_le _) hm
  · rw [notMem_support_iff.1 hm]; omega

theorem dig_lt {D : Fin 4 → ℕ} {P : MvPolynomial (Fin 4) ℕ} (h : InBox D P) {B : ℕ} (hB : 0 < B) (hP : ∀ m, P.coeff m < B) (j : ℕ) : dig D P j < B := by
  by_cases hj : ∃ m ∈ P.support, pos D m = j
  · obtain ⟨m, hm, rfl⟩ := hj
    rw [dig_pos h (h m hm)]; exact hP m
  · have : dig D P j = 0 := sum_eq_zero fun m hm => absurd ⟨m, (mem_filter.1 hm).1, (mem_filter.1 hm).2⟩ hj
    omega

/-- The bit test, with bounds for the coefficients. -/
theorem coeff_le' {D : Fin 4 → ℕ} {P Q : MvPolynomial (Fin 4) ℕ} {w : ℕ} (hP : InBox D P) (hQ : InBox D Q) (h1 : ∀ m, P.coeff m < 2 ^ w)
    (h2 : ∀ m, Q.coeff m < 2 ^ w)
    (h : (num (2 ^ (w + 1)) (fun _ => 2 ^ w) (size D) + eval (fun i => (2 ^ (w + 1)) ^ stride D i) Q - eval (fun i => (2 ^ (w + 1)) ^ stride D i) P) &&&
      num (2 ^ (w + 1)) (fun _ => 2 ^ w) (size D) = num (2 ^ (w + 1)) (fun _ => 2 ^ w) (size D)) : ∀ m ∈ P.support, P.coeff m ≤ Q.coeff m := by
  intro m hm
  rw [eval_kron hP, eval_kron hQ] at h
  have hp : ∀ j, dig D P j < 2 ^ w := dig_lt hP (by positivity) h1
  have hq : ∀ j, dig D Q j < 2 ^ w := dig_lt hQ (by positivity) h2
  have e : num (2 ^ (w + 1)) (fun _ => 2 ^ w) (size D) + num (2 ^ (w + 1)) (dig D Q) (size D) - num (2 ^ (w + 1)) (dig D P) (size D) =
      num (2 ^ (w + 1)) (fun j => 2 ^ w + dig D Q j - dig D P j) (size D) := by
    refine Nat.sub_eq_of_eq_add ?_
    unfold num
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← add_mul, ← add_mul, Nat.sub_add_cancel ((hp j).le.trans (Nat.le_add_right _ _))]
  rw [e] at h
  have h3 := land_num w _ _ (fun j _ => by
    have := hq j; have := hp j; have : 2 ^ (w + 1) = 2 ^ w + 2 ^ w := by ring
    omega) h (pos D m) (pos_lt (hP m hm))
  rw [dig_pos hP (hP m hm), dig_pos hQ (hP m hm)] at h3
  have := hp (pos D m)
  rw [dig_pos hP (hP m hm)] at this
  omega

theorem num_inj {t : ℕ} : ∀ (n : ℕ) (f g : ℕ → ℕ), (∀ j < n, f j < t) → (∀ j < n, g j < t) → num t f n = num t g n → ∀ j < n, f j = g j := by
  intro n
  induction n with
  | zero => intro f g _ _ _ j hj; omega
  | succ n ih =>
    intro f g hf hg e j hj
    rw [num_succ, num_succ] at e
    obtain ⟨h0, h1⟩ := radix (hf 0 (by omega)) (hg 0 (by omega)) e
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact h0
    · have := ih _ _ (fun i hi => hf (i + 1) (by omega)) (fun i hi => hg (i + 1) (by omega)) h1 (j - 1) (by omega)
      simpa only [Nat.sub_add_cancel hj0] using this

/-- Two polynomials in the box with small coefficients are equal if the numbers are equal. -/
theorem eq_of_eval {D : Fin 4 → ℕ} {P Q : MvPolynomial (Fin 4) ℕ} {t : ℕ} (ht : 0 < t) (hP : InBox D P) (hQ : InBox D Q) (h1 : ∀ m, P.coeff m < t)
    (h2 : ∀ m, Q.coeff m < t) (h : eval (fun i => t ^ stride D i) P = eval (fun i => t ^ stride D i) Q) : P = Q := by
  rw [eval_kron hP, eval_kron hQ] at h
  have key := num_inj _ _ _ (fun j _ => dig_lt hP ht h1 j) (fun j _ => dig_lt hQ ht h2 j) h
  ext m
  by_cases hm : ∀ i, m i < D i
  · have := key _ (pos_lt hm)
    rwa [dig_pos hP hm, dig_pos hQ hm] at this
  · rw [notMem_support_iff.1 fun h' => hm (hP m h'), notMem_support_iff.1 fun h' => hm (hQ m h')]

/-- The digits of a number. -/
def dg (t n j : ℕ) : ℕ := n / t ^ j % t

theorem num_dg (t n : ℕ) : ∀ k, num t (dg t n) k = n % t ^ k := by
  intro k
  induction k with
  | zero => simp [num, Nat.mod_one]
  | succ k ih =>
    have : num t (dg t n) (k + 1) = num t (dg t n) k + dg t n k * t ^ k := sum_range_succ _ _
    rw [this, ih, Nat.pow_succ, Nat.mod_mul, dg]; ring

/-- If the top bits of all digits are `0`, then all digits are smaller than `2 ^ w`. -/
theorem land_zero (w : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ j < n, f j < 2 ^ (w + 1)) →
    num (2 ^ (w + 1)) f n &&& num (2 ^ (w + 1)) (fun _ => 2 ^ w) n = 0 → ∀ j < n, f j < 2 ^ w := by
  intro n
  induction n with
  | zero => intro f _ _ j hj; omega
  | succ n ih =>
    intro f hf e
    have hz : 0 < 2 ^ (w + 1) := by positivity
    have hn : 2 ^ w < 2 ^ (w + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hv := hf 0 (by omega)
    rw [num_succ, num_succ] at e
    have e1 := congrArg (· % 2 ^ (w + 1)) e
    have e2 := congrArg (· / 2 ^ (w + 1)) e
    simp only [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hn, Nat.zero_mod] at e1
    simp only [Nat.and_div_two_pow, Nat.add_mul_div_left _ _ hz, Nat.div_eq_of_lt hv, Nat.div_eq_of_lt hn, zero_add, Nat.zero_div] at e2
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · by_contra hc
      have h3 : (f 0).testBit w = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : f 0 / 2 ^ w = 1 := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.pow_succ] at hv; omega)
        simp [this]
      have h4 := congrArg (fun x => Nat.testBit x w) e1
      simp only [Nat.testBit_and, h3, Nat.testBit_two_pow_self, Nat.zero_testBit] at h4
      exact absurd h4 (by decide)
    · have := ih (fun j => f (j + 1)) (fun i hi => hf _ (by omega)) e2 (j - 1) (by omega)
      rwa [Nat.sub_add_cancel h0] at this

end PowersFive.Low.Kron
