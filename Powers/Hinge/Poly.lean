import Mathlib

/-!
# The inequality at one vertex: a polynomial inequality in four real variables

With `B = z + w` and `D = 361 / 139 * B + s` the polynomial `5 B P₁ + w (P₂ - P₁)` has nonnegative coefficients (as polynomials in `s, z, w`)
for every `ρ ∈ [0, 1]`; no subdivision is needed.
-/

namespace Powers.Hinges

/-- The combination of the two bounds for `δ = (1 - ρ) z`. -/
theorem poly_nonneg {s z w ρ : ℝ} (hs : 0 ≤ s) (hz : 0 ≤ z) (hw : 0 ≤ w) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {D B x σ M : ℝ}
    (hB : B = z + w) (hD : D = 361 / 139 * B + s) (hx : x = D - (2 - ρ) * z) (hσ : σ = D - B - (1 - ρ) * z)
    (hM : M = D * B * (D - B) - x * z * σ) :
    0 ≤ 5 * B * (x ^ 2 * (x + 2 * z - 2 * B) + z ^ 2 * σ / 3 - ρ * M) + w * (x ^ 2 * w - M) := by
  subst hB hD hx hσ hM
  have c310 : 0 ≤ (5) * (s ^ 3 * z) :=
    mul_nonneg (by positivity) (by positivity)
  have c301 : 0 ≤ (5) * (s ^ 3 * w) :=
    mul_nonneg (by positivity) (by positivity)
  have c220 : 0 ≤ (15 * ρ + 1245/139) * (s ^ 2 * z ^ 2) :=
    mul_nonneg (by positivity) (by positivity)
  have c211 : 0 ≤ (10 * ρ + 5270/139) * (s ^ 2 * z * w) :=
    mul_nonneg (by positivity) (by positivity)
  have c202 : 0 ≤ ((-5) * ρ + 4025/139) * (s ^ 2 * w ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have c130 : 0 ≤ (25 * ρ ^ 2 + 405/139 * ρ + 406610/57963) * (s * z ^ 3) :=
    mul_nonneg (by positivity) (by positivity)
  have c121 : 0 ≤ (25 * ρ ^ 2 + 5818/139 * ρ + 2237171/57963) * (s * z ^ 2 * w) :=
    mul_nonneg (by positivity) (by positivity)
  have c112 : 0 ≤ (2498/139 * ρ + 1561422/19321) * (s * z * w ^ 2) :=
    mul_nonneg (by positivity) (by positivity)
  have c103 : 0 ≤ ((-2915/139) * ρ + 970556/19321) * (s * w ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c040 : 0 ≤ (10 * ρ ^ 3 + 2075/139 * ρ ^ 2 + (-692185/57963) * ρ + 16595020/8056857) * (z ^ 4) :=
    mul_nonneg (by nlinarith [mul_nonneg h0 (sq_nonneg (ρ - 306 / 1000)), sq_nonneg (ρ - 306 / 1000)]) (by positivity)
  have c031 : 0 ≤ (10 * ρ ^ 3 + 9154/139 * ρ ^ 2 + (-1499068/57963) * ρ + 90679504/8056857) * (z ^ 3 * w) :=
    mul_nonneg (by nlinarith [mul_nonneg h0 (sq_nonneg ρ), sq_nonneg (ρ - 194 / 1000)]) (by positivity)
  have c022 : 0 ≤ (7079/139 * ρ ^ 2 + (-38109/19321) * ρ + 88093928/2685619) * (z ^ 2 * w ^ 2) :=
    mul_nonneg (by nlinarith [sq_nonneg ρ, sq_nonneg (ρ - 1 / 100)]) (by positivity)
  have c013 : 0 ≤ ((-1083/139) * ρ + 119085958/2685619) * (z * w ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  have c004 : 0 ≤ ((-400710/19321) * ρ + 61058096/2685619) * (w ^ 4) :=
    mul_nonneg (by linarith) (by positivity)
  linear_combination c310 + c301 + c220 + c211 + c202 + c130 + c121 + c112 + c103 + c040 + c031 + c022 + c013 + c004

/-- The inequality at one vertex: `net` is the net transfer, `Λ` the total load, `δ` the deficiency of the worst bad triple. -/
theorem vertex_ineq {D B z δ ρ Λ net x σ : ℝ} (hB : 0 < B) (h : 722 * B ≤ 278 * D) (hz : 0 ≤ z) (hzB : z ≤ B) (hδ : δ ≤ (1 - ρ) * z)
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hx : x = D - z - δ) (hσ : σ = D - B - δ) (hΛ : Λ ≤ D * B * (D - B) - x * z * σ)
    (n1 : net ≤ ρ * Λ - x ^ 2 * (x + 2 * z - 2 * B)) (n2 : net ≤ (1 + ρ) * Λ - x ^ 2 * σ) : 3 * net ≤ z ^ 2 * σ := by
  obtain ⟨x₁, hx₁⟩ : ∃ x₁, x₁ = D - (2 - ρ) * z := ⟨_, rfl⟩
  obtain ⟨σ₁, hσ₁⟩ : ∃ σ₁, σ₁ = D - B - (1 - ρ) * z := ⟨_, rfl⟩
  have hρz : 0 ≤ ρ * z := mul_nonneg h0 hz
  have hx0 : 0 ≤ x₁ := by linarith
  have hσ0 : 0 ≤ σ₁ := by linarith
  have hy0 : 0 ≤ x₁ + 2 * z - 2 * B := by linarith
  have hxx : x₁ ≤ x := by linarith
  have hσσ : σ₁ ≤ σ := by linarith
  have hxz : 0 ≤ x * z := mul_nonneg (hx0.trans hxx) hz
  have key := poly_nonneg (s := D - 361 / 139 * B) (w := B - z) (by linarith) hz (by linarith) h0 h1 (by ring) (by ring) hx₁ hσ₁ rfl
  have a1 : x₁ ^ 2 * (x₁ + 2 * z - 2 * B) ≤ x ^ 2 * (x + 2 * z - 2 * B) := by gcongr
  have a2 : z ^ 2 * σ₁ ≤ z ^ 2 * σ := by gcongr
  have a3 : x₁ * z * σ₁ ≤ x * z * σ := by gcongr
  have a4 : x₁ ^ 2 * σ₁ ≤ x ^ 2 * σ := by gcongr
  set M := D * B * (D - B) - x₁ * z * σ₁
  have hM : Λ ≤ M := by linarith
  have a5 : ρ * Λ ≤ ρ * M := by gcongr
  have a6 : (1 + ρ) * Λ ≤ (1 + ρ) * M := by gcongr
  have b1 : net ≤ ρ * M - x₁ ^ 2 * (x₁ + 2 * z - 2 * B) := by linarith
  have b2 : net ≤ (1 + ρ) * M - x₁ ^ 2 * σ₁ := by linarith
  have b3 : 5 * B * net ≤ (5 * B - (B - z)) * (ρ * M - x₁ ^ 2 * (x₁ + 2 * z - 2 * B)) + (B - z) * ((1 + ρ) * M - x₁ ^ 2 * σ₁) := by
    have c1 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ 5 * B - (B - z) by linarith)
    have c2 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ B - z by linarith)
    linarith
  have e : σ₁ = x₁ + z - B := by rw [hx₁, hσ₁]; ring
  have b4 : 5 * B * net ≤ 5 * B * (z ^ 2 * σ₁ / 3) := by
    refine b3.trans ?_
    rw [← sub_nonneg]
    refine key.trans (le_of_eq ?_)
    rw [e]; ring
  have b5 := le_of_mul_le_mul_left b4 (by positivity)
  linarith

end Powers.Hinges
