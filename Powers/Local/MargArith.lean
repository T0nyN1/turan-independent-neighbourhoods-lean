import Mathlib

/-!
# Local comparison: the arithmetic for one exceptional vertex

`N0, …, N3` are the numbers of triples of the types `0, …, 3` in the link of the vertex, `ρA = |A| ^ (p - 1)`, `ρB = |B| ^ (p - 1)`, `N = n ^ (p - 1)`.
-/

namespace Powers.Local

/-- The contribution of a vertex of the part of size `m` to `S_p` of the odd 4-graph with parts of sizes `m`, `l`, without lower order terms;
`ρ = m ^ (p - 1)`, `ρ' = l ^ (p - 1)`. -/
noncomputable def val (p m l ρ ρ' : ℝ) : ℝ := m ^ 2 * l / 2 * (2 * ρ + ρ' + p * ρ) + l ^ 3 / 6 * (3 * ρ' + p * ρ)

theorem marg_arith {n N m l ρA ρB p P β b0 η τ N0 N1 N2 N3 : ℝ} (hn : 0 < n) (hN : 0 < N) (hp : 1 ≤ p) (hpP : p ≤ P)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hb0 : 0 < b0) (hη : 0 < η) (hτ : 0 < τ) (hητ : 25 * P ^ 2 * η ≤ b0 * τ * β ^ 2) (hτβ : 50 * τ ≤ β ^ 3)
    (hm : β * n ≤ m) (hl : β * n ≤ l) (hmn : m ≤ n) (hln : l ≤ n) (hA : b0 * N ≤ ρA) (hB : b0 * N ≤ ρB) (hA' : ρA ≤ N) (hB' : ρB ≤ N)
    (h0 : 0 ≤ N0) (h1 : 0 ≤ N1) (h2 : 0 ≤ N2) (h3 : 0 ≤ N3) (k0 : N0 ≤ m ^ 3 / 6 - τ * n ^ 3) (k3 : N3 ≤ l ^ 3 / 6 - τ * n ^ 3)
    (k1 : N1 ≤ m ^ 2 * l / 2) (k2 : N2 ≤ m * l ^ 2 / 2) (adj : 2 * N1 * l + 2 * N2 * m ≤ m * l * (m * l + η * n ^ 2))
    (ex1 : N1 + N3 ≤ η * n ^ 3 ∨ N0 ≤ 2 * η * n ^ 3) (ex2 : N0 + N2 ≤ η * n ^ 3 ∨ N3 ≤ 2 * η * n ^ 3)
    (hV : val p l m ρB ρA ≤ val p m l ρA ρB) :
    (3 * ρA + p * ρB) * N0 + (2 * ρA + ρB + p * ρA) * N1 + (ρA + 2 * ρB + p * ρB) * N2 + (3 * ρB + p * ρA) * N3 +
      4 * P ^ 2 / β * η * (N * n ^ 3) ≤ val p m l ρA ρB - b0 * τ * (N * n ^ 3) := by
  have hP : 1 ≤ P := hp.trans hpP
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hl
  have hρA : 0 < ρA := lt_of_lt_of_le (by positivity) hA
  have hρB : 0 < ρB := lt_of_lt_of_le (by positivity) hB
  set Q := N * n ^ 3 with hQ
  have hQ0 : 0 < Q := by positivity
  set u := P ^ 2 * η / β ^ 2 with hu
  have hu0 : 0 < u := by positivity
  have hu1 : 25 * u ≤ b0 * τ := by
    rw [hu, ← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
  have hηu : P ^ 2 * η ≤ u := by
    rw [hu, le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hβ.le hβ1)
  have hE : 4 * P ^ 2 / β * η * Q ≤ 4 * u * Q := by
    refine mul_le_mul_of_nonneg_right ?_ hQ0.le
    have e : 4 * P ^ 2 / β * η = 4 * (P ^ 2 * η / β) := by ring
    rw [e, hu]
    have : β ^ 2 ≤ β := by rw [pow_two]; exact mul_le_of_le_one_left hβ.le hβ1
    have := div_le_div_of_nonneg_left (by positivity : 0 ≤ P ^ 2 * η) (by positivity) this
    linarith
  -- the weights
  have wA : p * ρA ≤ P * N := mul_le_mul hpP hA' hρA.le (by linarith)
  have wB : p * ρB ≤ P * N := mul_le_mul hpP hB' hρB.le (by linarith)
  have pA : 0 < p * ρA := by positivity
  have pB : 0 < p * ρB := by positivity
  have hPN : N ≤ P * N := le_mul_of_one_le_left hN.le hP
  have hPN2 : P * N ≤ P ^ 2 * N := by
    refine mul_le_mul_of_nonneg_right ?_ hN.le
    rw [pow_two]; exact le_mul_of_one_le_left (by linarith) hP
  have W0 : 3 * ρA + p * ρB ≤ 4 * P ^ 2 * N := by linarith
  have W1 : 2 * ρA + ρB + p * ρA ≤ 4 * P ^ 2 * N := by linarith
  have W2 : ρA + 2 * ρB + p * ρB ≤ 4 * P ^ 2 * N := by linarith
  have W3 : 3 * ρB + p * ρA ≤ 4 * P ^ 2 * N := by linarith
  -- small numbers of triples
  have small : ∀ W Z c : ℝ, 0 < W → W ≤ 4 * P ^ 2 * N → 0 ≤ c → Z ≤ c * η * n ^ 3 → W * Z ≤ 4 * c * u * Q := by
    intro W Z c hW hW' hc hZ
    calc W * Z ≤ W * (c * η * n ^ 3) := mul_le_mul_of_nonneg_left hZ hW.le
      _ ≤ 4 * P ^ 2 * N * (c * η * n ^ 3) := mul_le_mul_of_nonneg_right hW' (by positivity)
      _ = 4 * c * (P ^ 2 * η) * Q := by rw [hQ]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hQ0.le
        exact mul_le_mul_of_nonneg_left hηu (by positivity)
  have gain : ∀ W K : ℝ, 3 * (b0 * N) ≤ W → ∀ Z, Z ≤ K - τ * n ^ 3 → W * Z ≤ W * K - 3 * (b0 * τ) * Q := by
    intro W K hW Z hZ
    have hW0 : 0 < W := lt_of_lt_of_le (by positivity) hW
    have e1 := mul_le_mul_of_nonneg_left hZ hW0.le
    have e2 := mul_le_mul_of_nonneg_right hW (by positivity : 0 ≤ τ * n ^ 3)
    have e3 : 3 * (b0 * N) * (τ * n ^ 3) = 3 * (b0 * τ) * Q := by rw [hQ]; ring
    linarith
  have g0 := gain (3 * ρA + p * ρB) (m ^ 3 / 6) (by linarith) N0 k0
  have g3 := gain (3 * ρB + p * ρA) (l ^ 3 / 6) (by linarith) N3 k3
  have g1 : (2 * ρA + ρB + p * ρA) * N1 ≤ (2 * ρA + ρB + p * ρA) * (m ^ 2 * l / 2) := mul_le_mul_of_nonneg_left k1 (by positivity)
  have g2 : (ρA + 2 * ρB + p * ρB) * N2 ≤ (ρA + 2 * ρB + p * ρB) * (m * l ^ 2 / 2) := mul_le_mul_of_nonneg_left k2 (by positivity)
  have eA : val p m l ρA ρB = (2 * ρA + ρB + p * ρA) * (m ^ 2 * l / 2) + (3 * ρB + p * ρA) * (l ^ 3 / 6) := by unfold val; ring
  have eB : val p l m ρB ρA = (ρA + 2 * ρB + p * ρB) * (m * l ^ 2 / 2) + (3 * ρA + p * ρB) * (m ^ 3 / 6) := by unfold val; ring
  have huQ : 25 * (u * Q) ≤ b0 * τ * Q := by
    have := mul_le_mul_of_nonneg_right hu1 hQ0.le
    linarith
  have huQ0 : 0 < u * Q := by positivity
  rcases ex1 with ex1 | ex1
  · -- no triples of odd type
    have s1 := small (2 * ρA + ρB + p * ρA) N1 1 (by positivity) W1 zero_le_one (by linarith)
    have s3 := small (3 * ρB + p * ρA) N3 1 (by positivity) W3 zero_le_one (by linarith)
    linarith
  rcases ex2 with ex2 | ex2
  · -- no triples of even type
    have s0 := small (3 * ρA + p * ρB) N0 1 (by positivity) W0 zero_le_one (by linarith)
    have s2 := small (ρA + 2 * ρB + p * ρB) N2 1 (by positivity) W2 zero_le_one (by linarith)
    linarith
  -- types 1 and 2 only
  have s0 := small (3 * ρA + p * ρB) N0 2 (by positivity) W0 zero_le_two ex1
  have s3 := small (3 * ρB + p * ρA) N3 2 (by positivity) W3 zero_le_two ex2
  set Z := val p m l ρA ρB - b0 * β ^ 3 / 2 * Q with hZ
  have cube : ∀ W t : ℝ, 3 * (b0 * N) ≤ W → β * n ≤ t → b0 * β ^ 3 / 2 * Q ≤ W * (t ^ 3 / 6) := by
    intro W t hW ht
    have e1 : (β * n) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by positivity) ht 3
    have e2 : 3 * (b0 * N) * ((β * n) ^ 3 / 6) = b0 * β ^ 3 / 2 * Q := by rw [hQ]; ring
    rw [← e2]
    exact mul_le_mul hW (by linarith) (by positivity) (le_trans (by positivity) hW)
  have z1 : (2 * ρA + ρB + p * ρA) * (m ^ 2 * l / 2) ≤ Z := by
    have := cube (3 * ρB + p * ρA) l (by linarith) hl
    linarith
  have z2 : (ρA + 2 * ρB + p * ρB) * (m * l ^ 2 / 2) ≤ Z := by
    have := cube (3 * ρA + p * ρB) m (by linarith) hm
    linarith
  have hZ0 : 0 < Z := lt_of_lt_of_le (by positivity) z1
  have hZ1 : Z ≤ 4 * P ^ 2 * Q := by
    have a1 : m ^ 2 * l / 2 ≤ n ^ 3 / 2 := by
      have : m ^ 2 * l ≤ n ^ 2 * n := mul_le_mul (pow_le_pow_left₀ hm0.le hmn 2) hln hl0.le (by positivity)
      linarith
    have a2 : l ^ 3 / 6 ≤ n ^ 3 / 2 := by
      have := pow_le_pow_left₀ hl0.le hln 3
      have : 0 < n ^ 3 := by positivity
      linarith
    have b1 := mul_le_mul W1 a1 (by positivity) (by positivity)
    have b2 := mul_le_mul W3 a2 (by positivity) (by positivity)
    have : 0 ≤ b0 * β ^ 3 / 2 * Q := by positivity
    have e : 4 * P ^ 2 * N * (n ^ 3 / 2) = 2 * P ^ 2 * Q := by rw [hQ]; ring
    linarith
  have main : (2 * ρA + ρB + p * ρA) * N1 + (ρA + 2 * ρB + p * ρB) * N2 ≤ Z * (1 + η / β ^ 2) := by
    have e1 := mul_le_mul_of_nonneg_right z1 (by positivity : 0 ≤ 2 * N1 * l)
    have e2 := mul_le_mul_of_nonneg_right z2 (by positivity : 0 ≤ 2 * N2 * m)
    have e3 := mul_le_mul_of_nonneg_left adj hZ0.le
    have e4 : (m * l) ^ 2 * ((2 * ρA + ρB + p * ρA) * N1 + (ρA + 2 * ρB + p * ρB) * N2) ≤ Z * (m * l * (m * l + η * n ^ 2)) := by
      linarith
    have e5 : η * n ^ 2 ≤ m * l * (η / β ^ 2) := by
      have : β * n * (β * n) ≤ m * l := mul_le_mul hm hl (by positivity) hm0.le
      have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ η / β ^ 2)
      have e : β * n * (β * n) * (η / β ^ 2) = η * n ^ 2 := by field_simp
      linarith
    have e6 : Z * (m * l * (m * l + η * n ^ 2)) ≤ (m * l) ^ 2 * (Z * (1 + η / β ^ 2)) := by
      have := mul_le_mul_of_nonneg_left e5 (by positivity : 0 ≤ Z * (m * l))
      linarith
    exact le_of_mul_le_mul_left (e4.trans e6) (by positivity)
  have h5 : Z * (η / β ^ 2) ≤ 4 * u * Q := by
    have := mul_le_mul_of_nonneg_right hZ1 (by positivity : 0 ≤ η / β ^ 2)
    refine this.trans (le_of_eq ?_)
    rw [hu]; ring
  have h6 : 25 * (b0 * τ * Q) ≤ b0 * β ^ 3 / 2 * Q := by
    have := mul_le_mul_of_nonneg_left hτβ (by positivity : 0 ≤ b0 * Q / 2)
    linarith
  have h7 : 0 < b0 * τ * Q := by positivity
  linarith

end Powers.Local
