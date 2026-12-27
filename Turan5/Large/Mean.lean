import Mathlib

/-!
# Weighted means, and Lemma 3.17 (variance)

`M ρ f = ∑ v, ρ v * f v`. All conditional expectations of Section 3.12 are nested means of this form.
-/

namespace Turan5.Large

open Finset

variable {V : Type} [Fintype V]

/-- The mean of `f` with respect to the weights `ρ`. -/
def M (ρ f : V → ℝ) : ℝ := ∑ v, ρ v * f v

/-- `ρ` is a probability distribution. -/
structure Prob (ρ : V → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ ρ v
  sum_one : ∑ v, ρ v = 1

variable {ρ τ : V → ℝ}

theorem M_add (ρ f g : V → ℝ) : M ρ (fun v => f v + g v) = M ρ f + M ρ g := by
  simp only [M, mul_add, sum_add_distrib]

theorem M_sub (ρ f g : V → ℝ) : M ρ (fun v => f v - g v) = M ρ f - M ρ g := by
  simp only [M, mul_sub, sum_sub_distrib]

theorem M_mul (ρ f : V → ℝ) (c : ℝ) : M ρ (fun v => c * f v) = c * M ρ f := by
  simp only [M, mul_sum]
  exact sum_congr rfl fun v _ => by ring

theorem M_mul_right (ρ f : V → ℝ) (c : ℝ) : M ρ (fun v => f v * c) = M ρ f * c := by
  simp only [M, sum_mul]
  exact sum_congr rfl fun v _ => by ring

theorem M_const (h : Prob ρ) (c : ℝ) : M ρ (fun _ => c) = c := by
  simp only [M, ← sum_mul, h.sum_one, one_mul]

theorem M_comm (ρ τ : V → ℝ) (f : V → V → ℝ) :
    M ρ (fun x => M τ fun y => f x y) = M τ (fun y => M ρ fun x => f x y) := by
  simp only [M, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring

theorem M_mono_supp (h : Prob ρ) {f g : V → ℝ} (H : ∀ v, 0 < ρ v → f v ≤ g v) : M ρ f ≤ M ρ g := by
  refine sum_le_sum fun v _ => ?_
  rcases (h.nonneg v).eq_or_lt with h0 | h0
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_left (H v h0) h0.le

theorem M_mono (h : Prob ρ) {f g : V → ℝ} (H : ∀ v, f v ≤ g v) : M ρ f ≤ M ρ g :=
  M_mono_supp h fun v _ => H v

theorem M_nonneg (h : Prob ρ) {f : V → ℝ} (H : ∀ v, 0 ≤ f v) : 0 ≤ M ρ f :=
  sum_nonneg fun v _ => mul_nonneg (h.nonneg v) (H v)

theorem M_le_const (h : Prob ρ) {f : V → ℝ} {c : ℝ} (H : ∀ v, 0 < ρ v → f v ≤ c) : M ρ f ≤ c := by
  have := M_mono_supp h (g := fun _ => c) H
  rwa [M_const h] at this

theorem const_le_M (h : Prob ρ) {f : V → ℝ} {c : ℝ} (H : ∀ v, c ≤ f v) : c ≤ M ρ f := by
  have := M_mono h (f := fun _ => c) H
  rwa [M_const h] at this

theorem single_le_M (h : Prob ρ) {f : V → ℝ} (H : ∀ v, 0 ≤ f v) (v : V) : ρ v * f v ≤ M ρ f :=
  single_le_sum (f := fun v => ρ v * f v) (fun w _ => mul_nonneg (h.nonneg w) (H w)) (mem_univ v)

/-- `ρ(I)`, the weight of a set, as a mean. -/
def S [DecidableEq V] (ρ : V → ℝ) (I : Finset V) : ℝ := M ρ fun v => if v ∈ I then 1 else 0

/-! ### Lemma 3.17 -/

/-- Inclusion-exclusion for a symmetric function of two independent variables. -/
theorem two_var (h : Prob ρ) (g : V → V → ℝ) (hs : ∀ x y, g x y = g y x) :
    0 ≤ M ρ (fun x => M ρ fun y => g x y ^ 2) - 2 * M ρ (fun x => (M ρ fun y => g x y) ^ 2)
      + (M ρ fun x => M ρ fun y => g x y) ^ 2 := by
  set r : V → ℝ := fun x => M ρ fun y => g x y with hr
  set m : ℝ := M ρ r with hm
  have hr' : ∀ y, M ρ (fun x => g x y) = r y := fun y => by
    simp only [hr]; congr 1; funext x; exact hs x y
  have key : M ρ (fun x => M ρ fun y => (g x y - r x - r y + m) ^ 2) =
      M ρ (fun x => M ρ fun y => g x y ^ 2) - 2 * M ρ (fun x => r x ^ 2) + m ^ 2 := by
    have e1 : ∀ x, M ρ (fun y => (g x y - r x - r y + m) ^ 2) =
        M ρ (fun y => g x y ^ 2) - r x ^ 2 + M ρ (fun y => r y ^ 2) + m ^ 2
          - 2 * M ρ (fun y => g x y * r y) + 2 * m * r x + 2 * r x * m - 2 * m * r x - 2 * m * m := by
      intro x
      have : (fun y => (g x y - r x - r y + m) ^ 2) = fun y =>
          (((((g x y ^ 2 + (-2 * r x) * g x y) + r y ^ 2) + (-2) * (g x y * r y)) + (2 * m) * g x y)
            + (2 * r x - 2 * m) * r y) + (r x ^ 2 + m ^ 2 - 2 * m * r x) := by
        funext y; ring
      rw [this]
      simp only [M_add, M_mul, M_const h]
      rw [← hm, show M ρ (fun y => g x y) = r x from rfl]
      ring
    simp only [e1]
    have e2 : M ρ (fun x => M ρ (fun y => g x y * r y)) = M ρ (fun y => r y ^ 2) := by
      rw [M_comm]
      congr 1; funext y
      rw [M_mul_right, hr' y]; ring
    have : (fun x => M ρ (fun y => g x y ^ 2) - r x ^ 2 + M ρ (fun y => r y ^ 2) + m ^ 2
          - 2 * M ρ (fun y => g x y * r y) + 2 * m * r x + 2 * r x * m - 2 * m * r x - 2 * m * m) =
        fun x => (((M ρ (fun y => g x y ^ 2) + (-1) * r x ^ 2) + (-2) * M ρ (fun y => g x y * r y))
          + (2 * m) * r x) + (M ρ (fun y => r y ^ 2) + m ^ 2 - 2 * m * m) := by
      funext x; ring
    rw [this]
    simp only [M_add, M_mul, M_const h]
    rw [e2, ← hm]
    ring
  rw [← key]
  exact M_nonneg h fun x => M_nonneg h fun y => sq_nonneg _

/-- **Lemma 3.17.** For a symmetric function `F` of four independent variables with the mean `m`,
`E f² ≤ 3/4 E F² + 1/4 m²`, where `f` is the conditional expectation given three of the variables. -/
theorem variance (h : Prob ρ) (F : V → V → V → V → ℝ) (h12 : ∀ x y z w, F x y z w = F y x z w)
    (h23 : ∀ x y z w, F x y z w = F x z y w) (h34 : ∀ x y z w, F x y z w = F x y w z) :
    M ρ (fun x => M ρ fun y => M ρ fun z => (M ρ fun w => F x y z w) ^ 2) ≤
      3 / 4 * M ρ (fun x => M ρ fun y => M ρ fun z => M ρ fun w => F x y z w ^ 2)
      + 1 / 4 * (M ρ fun x => M ρ fun y => M ρ fun z => M ρ fun w => F x y z w) ^ 2 := by
  -- the last two variables
  have a1 := M_nonneg h fun x => M_nonneg h fun y => two_var h (F x y) (h34 x y)
  -- the variables 2 and 3
  have a2 := M_nonneg h fun x => two_var h (fun y z => M ρ fun w => F x y z w)
    (fun y z => by simp only [h23 x y z])
  -- the variables 1 and 2
  have a3 := two_var h (fun x y => M ρ fun z => M ρ fun w => F x y z w)
    (fun x y => by simp only [h12 x y])
  simp only [M_add, M_sub, M_mul] at a1 a2 a3
  linarith

/-! ### Products of positive affine functions -/

/-- A product of positive affine functions on an interval is at least the smaller one of the two values at
the ends (it is log-concave). The values of the functions at the ends are `p i` and `q i`. -/
theorem prod_affine_ge {ι : Type*} (s : Finset ι) (p q : ι → ℝ) (hp : ∀ i ∈ s, 0 < p i)
    (hq : ∀ i ∈ s, 0 < q i) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {c : ℝ} (hc : 0 < c)
    (hcp : c ≤ ∏ i ∈ s, p i) (hcq : c ≤ ∏ i ∈ s, q i) :
    c ≤ ∏ i ∈ s, ((1 - t) * p i + t * q i) := by
  have h2 : ∏ i ∈ s, (p i ^ (1 - t) * q i ^ t) ≤ ∏ i ∈ s, ((1 - t) * p i + t * q i) :=
    prod_le_prod₀ (fun i hi => mul_nonneg (Real.rpow_nonneg (hp i hi).le _) (Real.rpow_nonneg (hq i hi).le _))
      fun i hi => Real.geom_mean_le_arith_mean2_weighted (by linarith) h0 (hp i hi).le (hq i hi).le (by ring)
  refine le_trans ?_ h2
  rw [prod_mul_distrib, Real.finsetProd_rpow s p fun i hi => (hp i hi).le,
    Real.finsetProd_rpow s q fun i hi => (hq i hi).le]
  calc c = c ^ (1 - t) * c ^ t := by
        rw [← Real.rpow_add hc]; simp
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hc.le hcp (by linarith)) (Real.rpow_le_rpow hc.le hcq h0)
        (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg (hc.le.trans hcp) _)

end Turan5.Large
