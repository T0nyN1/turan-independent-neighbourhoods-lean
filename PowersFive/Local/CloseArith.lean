import Powers.Local.MargBound

/-!
# Local comparison for 5-graphs: the arithmetic when all links are close to the prescribed ones

`m`, `l` are the sizes of the parts `A`, `B`, `ρA = m ^ (p - 1)`, `ρB = l ^ (p - 1)`, `N = n ^ (p - 1)`, and `C` is the slope of the chord of `t ^ p`
between `l` and `m`.
-/

namespace PowersFive.Local

open Finset Powers
open Powers.Local (rpow_eq_mul)

/-- The slope of a chord of `t ^ p` that starts below `l` and ends below `m`. -/
theorem gain_two {l m l' x y p C : ℝ} (hp : 1 ≤ p) (hl' : 0 ≤ l') (hl : l' ≤ l) (hlm : l < m) (hx : 0 ≤ x) (hy : 0 ≤ y) (hyl : y ≤ l') (hxy : x + y ≤ m)
    (hC : C * (m - l) = m ^ p - l ^ p) : (x + y) ^ p - l' ^ p ≤ C * x := by
  have hC0 : 0 ≤ C := by
    have h1 : l ^ p ≤ m ^ p := Real.rpow_le_rpow (hl'.trans hl) hlm.le (by linarith)
    by_contra h
    push Not at h
    have := mul_neg_of_neg_of_pos h (sub_pos.2 hlm)
    linarith
  rcases le_or_gt (x + y) l' with h | h
  · have h1 : (x + y) ^ p ≤ l' ^ p := Real.rpow_le_rpow (by linarith) h (by linarith)
    have h2 : 0 ≤ C * x := mul_nonneg hC0 hx
    linarith
  · have hconv := convexOn_rpow hp
    have m1 : l' ∈ Set.Ici (0 : ℝ) := hl'
    have m2 : l ∈ Set.Ici (0 : ℝ) := hl'.trans hl
    have m3 : m ∈ Set.Ici (0 : ℝ) := (hl'.trans hl).trans hlm.le
    have m4 : x + y ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; linarith
    have s1 : ((x + y) ^ p - l' ^ p) / (x + y - l') ≤ (m ^ p - l' ^ p) / (m - l') := by
      have := hconv.secant_mono m1 m4 m3 (by linarith : x + y ≠ l') (by linarith : m ≠ l') hxy
      exact this
    have s2 : (m ^ p - l' ^ p) / (m - l') ≤ (m ^ p - l ^ p) / (m - l) := by
      rcases hl.eq_or_lt with h3 | h3
      · rw [h3]
      have := hconv.secant_mono m3 m1 m2 (by linarith : l' ≠ m) (by linarith : l ≠ m) hl
      rw [← neg_div_neg_eq, neg_sub, neg_sub, ← neg_div_neg_eq (l ^ p - m ^ p), neg_sub, neg_sub] at this
      exact this
    have s3 : (m ^ p - l ^ p) / (m - l) = C := by rw [← hC, mul_div_assoc, div_self (by linarith : m - l ≠ 0), mul_one]
    have s4 := (s1.trans s2).trans_eq s3
    rw [div_le_iff₀ (by linarith)] at s4
    have s5 := mul_le_mul_of_nonneg_left (show x + y - l' ≤ x by linarith) hC0
    linarith

/-- A bad 4-set. -/
theorem bad_ineq {m l u v n p P σ : ℝ} (hp : 1 ≤ p) (hpP : p ≤ P) (hn : 0 < n) (hu : 0 ≤ u) (huσ : u ≤ σ * n) (hv : 0 ≤ v) (hvl : v ≤ l)
    (huv : u + v ≤ n) (hm : 3 ≤ m) (hmn : m ≤ n) (h2 : 3 ≤ σ * n) :
    m * m ^ (p - 1) - l * l ^ (p - 1) - 2 * P * σ * n * n ^ (p - 1) ≤ (m - 3) ^ p - (u + v) ^ p := by
  have hr : 0 ≤ p - 1 := by linarith
  have hN : 0 < n ^ (p - 1) := Real.rpow_pos_of_pos hn _
  have hl0 : 0 ≤ l := hv.trans hvl
  have h3 := rpow_sub_le (u := u + v) (v := v) hv (by linarith) hp
  have h4 := rpow_sub_le (u := m) (v := m - 3) (by linarith) (by linarith) hp
  rw [rpow_eq_mul hv hp] at h3
  rw [rpow_eq_mul (by linarith : 0 ≤ m) hp] at h4
  have h5 : v * v ^ (p - 1) ≤ l * l ^ (p - 1) := mul_le_mul hvl (Real.rpow_le_rpow hv hvl hr) (Real.rpow_nonneg hv _) hl0
  have h6 : (u + v) ^ (p - 1) ≤ n ^ (p - 1) := Real.rpow_le_rpow (by linarith) huv hr
  have h7 : m ^ (p - 1) ≤ n ^ (p - 1) := Real.rpow_le_rpow (by linarith) hmn hr
  have h8 : p * (u + v) ^ (p - 1) * (u + v - v) ≤ P * n ^ (p - 1) * (σ * n) := by
    have e : u + v - v = u := by ring
    rw [e]
    have : 0 ≤ (u + v) ^ (p - 1) := Real.rpow_nonneg (by linarith) _
    have hP : 0 ≤ P := by linarith
    gcongr
  have h9 : p * m ^ (p - 1) * (m - (m - 3)) ≤ P * n ^ (p - 1) * (σ * n) := by
    have e : m - (m - 3) = 3 := by ring
    rw [e]
    have : 0 ≤ m ^ (p - 1) := Real.rpow_nonneg (by linarith) _
    have hP : 0 ≤ P := by linarith
    gcongr
  linarith

/-- `(m - 3) ^ (p - 1)` is almost `m ^ (p - 1)`. -/
theorem rpow_shift {m p P θ : ℝ} (hp : 1 ≤ p) (hpP : p ≤ P) (hm : 3 < m) (h : 3 * P ≤ θ * m) :
    (1 - θ) * m ^ (p - 1) ≤ (m - 3) ^ (p - 1) := by
  have hm0 : 0 < m := by linarith
  have hx : 3 / m < 1 := by rw [div_lt_one hm0]; exact hm
  have hx0 : 0 < 3 / m := by positivity
  have e : m - 3 = (1 - 3 / m) * m := by field_simp
  rw [e, Real.mul_rpow (by linarith) hm0.le]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hm0.le _)
  have h1 := one_add_mul_self_le_rpow_one_add (s := -(3 / m)) (by linarith) (hp.trans hpP)
  have h2 : (1 - 3 / m) ^ P ≤ (1 - 3 / m) ^ (p - 1) :=
    Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) (by linarith)
  have h3 : P * (3 / m) ≤ θ := by rw [← mul_div_assoc, div_le_iff₀ hm0]; linarith
  have e2 : 1 + -(3 / m) = 1 - 3 / m := by ring
  rw [e2] at h1
  linarith

/-- The coefficient of the number of bad 4-sets with one vertex in `B`. -/
theorem coef_one {m l ρA ρB C : ℝ} (hl : 0 < l) (hlm : l < m) (hB : 0 < ρB) (hBA : ρB ≤ ρA) (hC : C * (m - l) = m * ρA - l * ρB)
    (hs : 5 * l ≤ 2 * m ∨ (l * ρA ≤ m * ρB ∧ 100 * l ≤ 51 * m)) :
    8 / 100 * (m * ρA) ≤ m * ρA - l * ρB - 3 * l / 2 * C + (ρA + ρB) * m / 3 := by
  have hm : 0 < m := hl.trans hlm
  have hA : 0 < ρA := hB.trans_le hBA
  have hml : 0 < m - l := sub_pos.2 hlm
  have hD : 0 ≤ m * ρA - l * ρB := sub_nonneg.2 (mul_le_mul hlm.le hBA hB.le hm.le)
  have hC0 : 0 ≤ C := by
    by_contra h
    push Not at h
    have := mul_neg_of_neg_of_pos h hml
    linarith
  have hmA : 0 < m * ρA := by positivity
  have hmB : 0 < m * ρB := by positivity
  have easy : 5 * l ≤ 2 * m → 8 / 100 * (m * ρA) ≤ m * ρA - l * ρB - 3 * l / 2 * C + (ρA + ρB) * m / 3 := fun h => by
    have h1 := mul_le_mul_of_nonneg_left (show 3 * l / 2 ≤ m - l by linarith) hC0
    linarith
  rcases hs with h | ⟨h1, h2⟩
  · exact easy h
  rcases le_total (5 * l) (2 * m) with h | h
  · exact easy h
  · -- `m C ≤ (m + l) ρA`
    have h3 : m * C ≤ (m + l) * ρA := by
      have h4 : m * C * (m - l) ≤ (m + l) * ρA * (m - l) := by
        have := mul_le_mul_of_nonneg_left h1 hl.le
        have e : m * C * (m - l) = m * (m * ρA - l * ρB) := by rw [← hC]; ring
        rw [e]; linarith
      exact le_of_mul_le_mul_right h4 hml
    have h5 : m * (8 / 100 * (m * ρA)) ≤ m * (m * ρA - l * ρB - 3 * l / 2 * C + (ρA + ρB) * m / 3) := by
      have e : m * (m * ρA - l * ρB - 3 * l / 2 * C + (ρA + ρB) * m / 3) = -(m * C) * (5 * l / 2 - m) + (m * ρA + m * ρB) * m / 3 := by
        rw [← hC]; ring
      rw [e]
      have h6 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 5 * l / 2 - m by linarith)
      have h7 := mul_le_mul_of_nonneg_right h1 hm.le
      have h8 : 0 ≤ ρA * ((m + l) * m / 3 - (m + l) * (5 * l / 2 - m) - 8 / 100 * m ^ 2) := by
        refine mul_nonneg hA.le ?_
        nlinarith [mul_nonneg (show 0 ≤ 51 * m - 100 * l by linarith) (show 0 ≤ 5 * l - 2 * m by linarith)]
      linarith
    exact le_of_mul_le_mul_left h5 hm

/-- The final count. `M1`, `M3` are the numbers of missing sets with one and three vertices in `B`, `W2`, `W4` the numbers of wrong edges, `Z1`, `Z3`
the numbers of bad 4-sets, `D1`, `D3` the numbers of missing neighbours of the bad 4-sets and `S1`, `S3` those of the other 4-sets of odd type. -/
theorem count_arith {m l n N ρA ρB ρ₁ C P σ b0 M1 M3 W2 W4 Z1 Z3 D1 D3 S1 S3 : ℝ} (hn : 0 < n) (hN : 0 < N) (hP : 1 ≤ P) (hσ : 0 < σ)
    (hσb : 400 * P * σ ≤ b0) (hb1 : b0 ≤ 1) (hnm : n ≤ 2 * m) (hl : 0 < l) (hlm : 100 * l ≤ 51 * m) (hB : b0 * N ≤ ρB) (hBA : ρB ≤ ρA)
    (hC : C * (m - l) = m * ρA - l * ρB) (hs : 5 * l ≤ 2 * m ∨ l * ρA ≤ m * ρB) (hρ : (1 - 2 * P * σ) * ρA ≤ ρ₁)
    (hM1 : 0 ≤ M1) (hZ1 : 0 ≤ Z1) (hZ3 : 0 ≤ Z3) (hS1 : 0 ≤ S1) (hS3 : 0 ≤ S3)
    (f1 : (m - 3 * (σ * n)) * Z1 ≤ 3 * M1) (f2 : D1 ≤ m * Z1) (f3 : D1 + S1 = 4 * M1) (f4 : D3 ≤ m * Z3) (f5 : D3 + S3 = 2 * M3)
    (f6 : 2 * W2 ≤ l * Z1) (f7 : 4 * W4 ≤ l * Z3) :
    b0 / 50 * N * (M1 + M3 + (W2 + W4)) ≤ ρB * M1 + Z1 * (m * ρA - l * ρB - 2 * P * σ * n * N) + ρ₁ * S1 +
      Z3 * (m * ρA - l * ρB - 2 * P * σ * n * N) + ρ₁ * S3 - C * (3 * W2) - ρA * W4 := by
  have hm : 0 < m := by linarith
  have hb0 : 0 < b0 := lt_of_lt_of_le (by positivity) hσb
  have hbN : 0 < b0 * N := by positivity
  have hρB : 0 < ρB := hbN.trans_le hB
  have hρA : 0 < ρA := hρB.trans_le hBA
  have hml : 0 < m - l := by linarith
  have hmA : 0 < m * ρA := by positivity
  have hcoef := coef_one hl (by linarith : l < m) hρB hBA hC (hs.imp_right fun h => ⟨h, hlm⟩)
  have hD : 0 ≤ m * ρA - l * ρB := sub_nonneg.2 (mul_le_mul (by linarith) hBA hρB.le hm.le)
  have hC0 : 0 ≤ C := by
    by_contra h
    push Not at h
    have := mul_neg_of_neg_of_pos h hml
    linarith
  -- the errors
  have hPσ : 400 * (P * σ) ≤ 1 := by linarith
  have hσ1 : 400 * σ ≤ 1 := by
    have : σ ≤ P * σ := le_mul_of_one_le_left hσ.le hP
    linarith
  have hσn : 200 * (σ * n) ≤ m := by
    have := mul_le_mul_of_nonneg_right hσ1 hn.le
    linarith
  have err : 2 * P * σ * n * N ≤ 1 / 100 * (m * ρA) := by
    have h1 := mul_le_mul_of_nonneg_right hσb (by positivity : 0 ≤ n * N)
    have h2 := mul_le_mul_of_nonneg_left (hB.trans hBA) hn.le
    have h3 := mul_le_mul_of_nonneg_right hnm hρA.le
    linarith
  -- the numbers of missing sets
  have g1 : (m / 3 - m / 200) * Z1 ≤ M1 := by
    have := mul_le_mul_of_nonneg_right hσn hZ1
    linarith
  have g2 : (m / 3 - m / 50) * Z1 ≤ S1 := by linarith
  have g3 : (199 / 200 * ρA) * S1 ≤ ρ₁ * S1 := by
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hρ) hS1
    have := mul_le_mul_of_nonneg_right hPσ hρA.le
    linarith
  have g4 : (199 / 200 * ρA) * S3 ≤ ρ₁ * S3 := by
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hρ) hS3
    have := mul_le_mul_of_nonneg_right hPσ hρA.le
    linarith
  have g5 := mul_le_mul_of_nonneg_left g2 (by positivity : 0 ≤ 199 / 200 * ρA)
  have g6 := mul_le_mul_of_nonneg_left g1 (by positivity : 0 ≤ 97 / 100 * ρB)
  have g7 := mul_le_mul_of_nonneg_right hB hM1
  -- the wrong edges
  have w2 : C * (3 * W2) ≤ 3 * l / 2 * C * Z1 := by
    have := mul_le_mul_of_nonneg_left f6 (by positivity : 0 ≤ 3 / 2 * C)
    linarith
  have w4 := mul_le_mul_of_nonneg_left f7 hρA.le
  have w2' : 2 * W2 ≤ 51 / 100 * (m * Z1) := by
    have := mul_le_mul_of_nonneg_right hlm hZ1
    linarith
  have w4' : 4 * W4 ≤ 51 / 100 * (m * Z3) := by
    have := mul_le_mul_of_nonneg_right hlm hZ3
    linarith
  have c1 := mul_le_mul_of_nonneg_right hcoef hZ1
  have hmZ1 : 0 ≤ m * Z1 := by positivity
  have hmZ3 : 0 ≤ m * Z3 := by positivity
  have e1 := mul_le_mul_of_nonneg_right err hZ1
  have e3 := mul_le_mul_of_nonneg_right err hZ3
  have b1 : m * ρB * Z1 ≤ m * ρA * Z1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBA hm.le) hZ1
  -- the bad 4-sets with three vertices in `B`
  have b3 : l * ρB * Z3 ≤ 51 / 100 * (m * ρA * Z3) := by
    have h1 : l * ρB ≤ 51 / 100 * m * ρA := mul_le_mul (by linarith) hBA hρB.le (by positivity)
    have := mul_le_mul_of_nonneg_right h1 hZ3
    linarith
  have b4 : l * ρA * Z3 ≤ 51 / 100 * (m * ρA * Z3) := by
    have h1 : l * ρA ≤ 51 / 100 * m * ρA := mul_le_mul_of_nonneg_right (by linarith) hρA.le
    have := mul_le_mul_of_nonneg_right h1 hZ3
    linarith
  -- the lower bound
  have hZ1' : 0 ≤ m * ρA * Z1 := by positivity
  have t1 : 3 / 100 * (b0 * N) * M1 + 3 / 100 * (m * ρA * Z1) ≤
      ρB * M1 + Z1 * (m * ρA - l * ρB - 2 * P * σ * n * N) + ρ₁ * S1 - C * (3 * W2) := by linarith
  have hS3' : 0 ≤ ρA * S3 := by positivity
  have hZ3' : 0 ≤ m * ρA * Z3 := by positivity
  have t3 : 1 / 3 * (m * ρA * Z3) + 1 / 3 * (ρA * S3) ≤ Z3 * (m * ρA - l * ρB - 2 * P * σ * n * N) + ρ₁ * S3 - ρA * W4 := by linarith
  have bA : b0 * N ≤ ρA := hB.trans hBA
  have x1 : b0 * N * (2 * W2) ≤ 51 / 100 * (m * ρA * Z1) := by
    have h1 := mul_le_mul_of_nonneg_left w2' hbN.le
    have h2 := mul_le_mul_of_nonneg_right bA hmZ1
    linarith
  have x3 : b0 * N * (4 * W4) ≤ 51 / 100 * (m * ρA * Z3) := by
    have h1 := mul_le_mul_of_nonneg_left w4' hbN.le
    have h2 := mul_le_mul_of_nonneg_right bA hmZ3
    linarith
  have x5 : b0 * N * (2 * M3) ≤ m * ρA * Z3 + ρA * S3 := by
    have h0 : 2 * M3 ≤ m * Z3 + S3 := by linarith
    have h1 := mul_le_mul_of_nonneg_left h0 hbN.le
    have h2 := mul_le_mul_of_nonneg_right bA (by positivity : 0 ≤ m * Z3 + S3)
    linarith
  have hM1' : 0 ≤ b0 * N * M1 := by positivity
  linarith

end PowersFive.Local
