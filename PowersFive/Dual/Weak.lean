import PowersFive.Dual.Tuple

/-!
# Weak duality for a finite partition of the vertices
-/

namespace PowersFive.Dual

open Finset Powers

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weak duality for any partition `f` of the vertices, with the true powers. `gn` is an additional gain. The only error comes from the equal
contributions. There are no sign conditions for `wJ` and `mu`. -/
theorem weak (hn : 1 ≤ n) {G : KGraph 5 (Fin n)} (hG : G.IndepNbhds) (f : Fin n → ι) {p e : ℝ} (hp : 1 ≤ p)
    (hE : ∀ i, |equalErr G p (cell f i)| ≤ e * (n : ℝ) ^ 4) {N : ℕ} {wJ : ℝ} {mu : ι → ℝ} {nu : Fin N → ℝ} {om : Fin N → ι → ℝ}
    {Lam : (Fin 4 → ι) → ι → ℝ} {M : (Fin 4 → ι) → ℝ} {gn : (Fin 4 → Fin n) → ℝ} (hnu : ∀ k, 0 ≤ nu k) (hom : ∀ k i, 0 ≤ om k i)
    (hLam : ∀ x : Fin 5 → Fin n, univ.image x ∈ G.edges → 0 ≤ ∑ j : Fin 5, Lam (fun i => f (x (j.succAbove i))) (f (x j)))
    (hM : ∀ t : Fin 4 → Fin n, (wJ + ∑ i, mu i * cnt (fun j => f (t j)) i) * cod G t ^ p + p * cod G t ^ (p - 1) * ∑ i, mu i * part G f t i +
      ∑ i, (Lam (fun j => f (t j)) i - ∑ k, nu k * (∏ j, om k (f (t j))) * om k i) * part G f t i + gn t ≤ M fun j => f (t j)) :
    24 * G.S p / (n : ℝ) ^ (4 + p) * (wJ + (4 + p) * ∑ i, mu i * sz f i) + (∑ t, gn t) / (n : ℝ) ^ 4 ≤
      ∑ w : Fin 4 → ι, (∏ j, sz f (w j)) * M w + 40 / 81 * ∑ k, nu k * (∑ i, om k i * sz f i) ^ 5 + 24 * e * ∑ i, |mu i| := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn4 : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
  rw [S_div hn]
  have hsum := sum_le_sum fun t (_ : t ∈ (univ : Finset (Fin 4 → Fin n))) => hM t
  rw [sum_word hn f M] at hsum
  -- the rows
  have rL := sum_Lam_nonneg G f Lam hLam
  have rW : ∑ k, nu k * ∑ t : Fin 4 → Fin n, (∏ j, om k (f (t j))) * ∑ i, om k i * part G f t i ≤
      (n : ℝ) ^ 4 * (40 / 81 * ∑ k, nu k * (∑ i, om k i * sz f i) ^ 5) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun k _ => ?_
    refine (mul_le_mul_of_nonneg_left (sum_weight_le hn G hG f (hom k)) (hnu k)).trans (le_of_eq ?_)
    ring
  have rQ : ∑ i, mu i * (24 * equalErr G p (cell f i)) ≥ -((n : ℝ) ^ 4 * (24 * e * ∑ i, |mu i|)) := by
    have h1 : |∑ i, mu i * (24 * equalErr G p (cell f i))| ≤ (n : ℝ) ^ 4 * (24 * e * ∑ i, |mu i|) := by
      rw [mul_sum, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 24 by norm_num)]
      have := mul_le_mul_of_nonneg_left (hE i) (abs_nonneg (mu i))
      linarith
    exact (abs_le.1 h1).1
  have eQ : ∑ i, mu i * (24 * equalErr G p (cell f i)) = ∑ t : Fin 4 → Fin n, ((∑ i, mu i * cnt (fun j => f (t j)) i) * cod G t ^ p +
      p * cod G t ^ (p - 1) * ∑ i, mu i * part G f t i) - (4 + p) * (∑ i, mu i * sz f i) * (24 * Sn G p) := by
    rw [← sum_cod_rpow G hp, mul_sum (s := (univ : Finset (Fin 4 → Fin n))), ← sum_sub_distrib,
      sum_congr rfl fun i _ => by rw [← sum_equal G f hp i, mul_sum], sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_mul, mul_sum, mul_sum, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  have eW : ∑ k, nu k * ∑ t : Fin 4 → Fin n, (∏ j, om k (f (t j))) * ∑ i, om k i * part G f t i =
      ∑ t : Fin 4 → Fin n, ∑ i, (∑ k, nu k * (∏ j, om k (f (t j))) * om k i) * part G f t i := by
    rw [sum_congr rfl fun k _ => mul_sum _ _ _, sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_congr rfl fun i _ => sum_mul _ _ _, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  have total : ∑ t : Fin 4 → Fin n, ((wJ + ∑ i, mu i * cnt (fun j => f (t j)) i) * cod G t ^ p + p * cod G t ^ (p - 1) * ∑ i, mu i * part G f t i +
      ∑ i, (Lam (fun j => f (t j)) i - ∑ k, nu k * (∏ j, om k (f (t j))) * om k i) * part G f t i + gn t) =
      wJ * (24 * Sn G p) + ∑ t : Fin 4 → Fin n, ((∑ i, mu i * cnt (fun j => f (t j)) i) * cod G t ^ p +
        p * cod G t ^ (p - 1) * ∑ i, mu i * part G f t i) + ∑ t : Fin 4 → Fin n, ∑ i, Lam (fun j => f (t j)) i * part G f t i -
        ∑ t : Fin 4 → Fin n, ∑ i, (∑ k, nu k * (∏ j, om k (f (t j))) * om k i) * part G f t i + ∑ t, gn t := by
    rw [← sum_cod_rpow G hp, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    simp only [sub_mul, sum_sub_distrib]
    ring
  rw [total, ← eW] at hsum
  have key : 24 * Sn G p * (wJ + (4 + p) * ∑ i, mu i * sz f i) + ∑ t, gn t ≤ (n : ℝ) ^ 4 *
      (∑ w : Fin 4 → ι, (∏ j, sz f (w j)) * M w + 40 / 81 * ∑ k, nu k * (∑ i, om k i * sz f i) ^ 5 + 24 * e * ∑ i, |mu i|) := by
    linarith
  rw [show 24 * Sn G p / (n : ℝ) ^ 4 * (wJ + (4 + p) * ∑ i, mu i * sz f i) + (∑ t, gn t) / (n : ℝ) ^ 4 =
    (24 * Sn G p * (wJ + (4 + p) * ∑ i, mu i * sz f i) + ∑ t, gn t) / (n : ℝ) ^ 4 by ring, div_le_iff₀ hn4]
  linarith

end PowersFive.Dual
