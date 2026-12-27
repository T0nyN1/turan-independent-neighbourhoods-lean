import PowersFive.Local.Added

/-!
# Local comparison for 5-graphs: the arithmetic for one exceptional vertex

`N0, …, N4` are the numbers of 4-sets of the types `0, …, 4` in the link of the vertex, `ρA = |A| ^ (p - 1)`, `ρB = |B| ^ (p - 1)`, `N = n ^ (p - 1)`.
The number `M` is the larger one of the contributions `valA`, `valB` of a vertex in the odd 5-graph; that the two are almost equal at the best
partition is not needed.
-/

namespace PowersFive.Local

theorem marg_arith {n N m l ρA ρB p P β b0 η τ M N0 N1 N2 N3 N4 : ℝ} (hn : 0 < n) (hN : 0 < N) (hp : 1 ≤ p) (hpP : p ≤ P)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hb0 : 0 < b0) (hη : 0 < η) (hτ : 0 < τ) (hητ : 400 * P ^ 2 * η ≤ b0 * τ * β)
    (hl : 0 < l) (hlm : l ≤ m) (hmn : m ≤ n) (hB : b0 * N ≤ ρB) (hBA : ρB ≤ ρA) (hA' : ρA ≤ N)
    (h0 : 0 ≤ N0) (h1 : 0 ≤ N1) (h2 : 0 ≤ N2) (h3 : 0 ≤ N3) (h4 : 0 ≤ N4)
    (k0 : N0 ≤ m ^ 4 / 24 - τ * n ^ 4) (k1 : N1 ≤ m ^ 3 * l / 6 - τ * n ^ 4) (k2 : N2 ≤ m ^ 2 * l ^ 2 / 4) (k4 : N4 ≤ l ^ 4 / 24)
    (adj1 : 3 * N1 * l + 2 * N2 * m ≤ l * m ^ 2 / 2 * (m * l + η * n ^ 2))
    (adj2 : 2 * N2 * l + 3 * N3 * m ≤ l ^ 2 * m / 2 * (m * l + η * n ^ 2))
    (adj3 : N3 * l + 4 * N4 * m ≤ l ^ 3 / 6 * (m * l + η * n ^ 2))
    (ex1 : N1 + N3 ≤ η * n ^ 4 ∨ N0 ≤ 2 * η * n ^ 4) (ex2 : N0 + N2 ≤ η * n ^ 4 ∨ N4 ≤ 2 * η * n ^ 4)
    (hMA : valA p m l ρA ρB ≤ M) (hMB : valB p m l ρA ρB ≤ M) :
    (4 * ρA + p * ρB) * N0 + (3 * ρA + ρB + p * ρA) * N1 + (2 * ρA + 2 * ρB + p * ρB) * N2 + (ρA + 3 * ρB + p * ρA) * N3 +
      (4 * ρB + p * ρB) * N4 + 4 * P ^ 2 / β * η * (N * n ^ 4) ≤ M - b0 * τ / 2 * (N * n ^ 4) := by
  have hP : 1 ≤ P := hp.trans hpP
  have hm : 0 < m := hl.trans_le hlm
  have hρB : 0 < ρB := lt_of_lt_of_le (by positivity) hB
  have hρA : 0 < ρA := hρB.trans_le hBA
  have hB' : ρB ≤ N := hBA.trans hA'
  have hln : l ≤ n := hlm.trans hmn
  have hn4 : 0 < n ^ 4 := by positivity
  set Q := N * n ^ 4 with hQ
  have hQ0 : 0 < Q := by positivity
  -- the errors
  set u := P * η with hu
  have hu0 : 0 < u := by positivity
  have hE : 4 * P ^ 2 / β * η * Q + 22 * u * Q ≤ 1 / 14 * (b0 * τ * Q) := by
    have h1 : 4 * P ^ 2 / β * η + 22 * u ≤ 26 * (P ^ 2 * η / β) := by
      have h2 : u ≤ P ^ 2 * η / β := by
        rw [le_div_iff₀ hβ, hu]
        have h3 : P * η * β ≤ P * η := mul_le_of_le_one_right (by positivity) hβ1
        have h4 : P * η ≤ P ^ 2 * η := by
          refine mul_le_mul_of_nonneg_right ?_ hη.le
          rw [pow_two]; exact le_mul_of_one_le_left (by linarith) hP
        linarith
      have e : 4 * P ^ 2 / β * η = 4 * (P ^ 2 * η / β) := by ring
      rw [e]; linarith
    have h5 : 400 * (P ^ 2 * η / β) ≤ b0 * τ := by
      rw [← mul_div_assoc, div_le_iff₀ hβ]; linarith
    have h6 := mul_le_mul_of_nonneg_right h1 hQ0.le
    have h7 := mul_le_mul_of_nonneg_right h5 hQ0.le
    have : 0 < b0 * τ * Q := by positivity
    linarith
  -- the weights
  have wA : p * ρA ≤ P * N := mul_le_mul hpP hA' hρA.le (by linarith)
  have wB : p * ρB ≤ P * N := mul_le_mul hpP hB' hρB.le (by linarith)
  have pA : 0 < p * ρA := by positivity
  have pB : 0 < p * ρB := by positivity
  have pBA : p * ρB ≤ p * ρA := mul_le_mul_of_nonneg_left hBA (by linarith)
  have hPN : N ≤ P * N := le_mul_of_one_le_left hN.le hP
  have small : ∀ W Z c : ℝ, 0 < W → W ≤ 5 * (P * N) → 0 ≤ c → Z ≤ c * η * n ^ 4 → W * Z ≤ 5 * c * u * Q := by
    intro W Z c hW hW' hc hZ
    calc W * Z ≤ W * (c * η * n ^ 4) := mul_le_mul_of_nonneg_left hZ hW.le
      _ ≤ 5 * (P * N) * (c * η * n ^ 4) := mul_le_mul_of_nonneg_right hW' (by positivity)
      _ = 5 * c * u * Q := by rw [hQ, hu]; ring
  set W0 := 4 * ρA + p * ρB with hW0
  set W1 := 3 * ρA + ρB + p * ρA with hW1
  set W2 := 2 * ρA + 2 * ρB + p * ρB with hW2
  set W3 := ρA + 3 * ρB + p * ρA with hW3
  set W4 := 4 * ρB + p * ρB with hW4
  have p0 : 0 < W0 := by positivity
  have p1 : 0 < W1 := by positivity
  have p2 : 0 < W2 := by positivity
  have p3 : 0 < W3 := by positivity
  have p4 : 0 < W4 := by positivity
  have b0' : W0 ≤ 5 * (P * N) := by linarith
  have b1 : W1 ≤ 5 * (P * N) := by linarith
  have b2 : W2 ≤ 5 * (P * N) := by linarith
  have b3 : W3 ≤ 5 * (P * N) := by linarith
  have b4 : W4 ≤ 5 * (P * N) := by linarith
  have w20 : W2 ≤ W0 := by linarith
  have w43 : W4 ≤ W3 := by linarith
  have eA : valA p m l ρA ρB = W1 * (m ^ 3 * l / 6) + W3 * (m * l ^ 3 / 6) := by rw [hW1, hW3]; unfold valA; ring
  have eB : valB p m l ρA ρB = W0 * (m ^ 4 / 24) + W2 * (m ^ 2 * l ^ 2 / 4) := by rw [hW0, hW2]; unfold valB; ring
  rw [eA] at hMA
  rw [eB] at hMB
  have gain : ∀ W : ℝ, 4 * (b0 * N) ≤ W → 4 * (b0 * τ * Q) ≤ W * (τ * n ^ 4) := by
    intro W hW
    have := mul_le_mul_of_nonneg_right hW (by positivity : 0 ≤ τ * n ^ 4)
    have e : 4 * (b0 * N) * (τ * n ^ 4) = 4 * (b0 * τ * Q) := by rw [hQ]; ring
    linarith
  have g0 := gain W0 (by linarith)
  have g1 := gain W1 (by linarith)
  have hbQ : 0 < b0 * τ * Q := by positivity
  have huQ : 0 < u * Q := by positivity
  have m0 := mul_le_mul_of_nonneg_left k0 p0.le
  have m1 := mul_le_mul_of_nonneg_left k1 p1.le
  have m2 := mul_le_mul_of_nonneg_left k2 p2.le
  have m4 := mul_le_mul_of_nonneg_left k4 p4.le
  -- the error in the adjacency inequalities
  have err : ∀ W z : ℝ, 0 < W → W ≤ 5 * (P * N) → 0 < z → z ≤ n → W * (z ^ 2 / 6 * (η * n ^ 2)) ≤ 5 / 6 * u * Q := by
    intro W z hW hW' hz hzn
    have h1 : z ^ 2 / 6 * (η * n ^ 2) ≤ n ^ 2 / 6 * (η * n ^ 2) :=
      mul_le_mul_of_nonneg_right (by have := pow_le_pow_left₀ hz.le hzn 2; linarith) (by positivity)
    refine (mul_le_mul hW' h1 (by positivity) (by positivity)).trans (le_of_eq ?_)
    rw [hQ, hu]; ring
  have w4l : W4 * l ≤ 4 * (W3 * m) := by
    have := mul_le_mul w43 hlm hl.le p3.le
    have : 0 < W3 * m := by positivity
    linarith
  rcases ex1 with ex1 | ex1
  · -- no 4-sets of odd type
    have s1 := small W1 N1 1 p1 b1 zero_le_one (by linarith)
    have s3 := small W3 N3 1 p3 b3 zero_le_one (by linarith)
    rcases ex2 with ex2 | ex2
    · have s0 := small W0 N0 1 p0 b0' zero_le_one (by linarith)
      have s2 := small W2 N2 1 p2 b2 zero_le_one (by linarith)
      have h5 : W4 * (l ^ 4 / 24) ≤ W3 * (m * l ^ 3 / 6) := by
        have := mul_le_mul_of_nonneg_right w4l (by positivity : 0 ≤ l ^ 3 / 24)
        linarith
      have h6 := mul_nonneg p1.le h1
      linarith
    · have s4 := small W4 N4 2 p4 b4 zero_le_two ex2
      linarith
  have s0 := small W0 N0 2 p0 b0' zero_le_two ex1
  rcases ex2 with ex2 | ex2
  · -- types 1, 3 and 4
    have s2 := small W2 N2 1 p2 b2 zero_le_one (by linarith)
    have h5 : W3 * N3 + W4 * N4 ≤ W3 * (m * l ^ 3 / 6) + W3 * (l ^ 2 / 6 * (η * n ^ 2)) := by
      have h6 := mul_le_mul_of_nonneg_left adj3 p3.le
      have h7 := mul_le_mul_of_nonneg_right w4l h4
      have h8 : (W3 * N3 + W4 * N4) * l ≤ (W3 * (m * l ^ 3 / 6) + W3 * (l ^ 2 / 6 * (η * n ^ 2))) * l := by linarith
      exact le_of_mul_le_mul_right h8 hl
    have h6 := err W3 l p3 b3 hl hln
    linarith
  -- types 1, 2 and 3
  have s4 := small W4 N4 2 p4 b4 zero_le_two ex2
  obtain ⟨t, ht⟩ : ∃ t : ℝ, N2 = t * (m ^ 2 * l ^ 2 / 4) := ⟨N2 / (m ^ 2 * l ^ 2 / 4), by field_simp⟩
  have ht0 : 0 ≤ t := by
    rw [ht] at h2; exact nonneg_of_mul_nonneg_left h2 (by positivity)
  have ht1 : t ≤ 1 := by
    rw [ht] at k2
    exact le_of_mul_le_mul_right (by linarith : t * (m ^ 2 * l ^ 2 / 4) ≤ 1 * (m ^ 2 * l ^ 2 / 4)) (by positivity)
  have a1 : N1 ≤ (1 - t) * (m ^ 3 * l / 6) + m ^ 2 / 6 * (η * n ^ 2) := by
    rw [ht] at adj1
    have h8 : N1 * (3 * l) ≤ ((1 - t) * (m ^ 3 * l / 6) + m ^ 2 / 6 * (η * n ^ 2)) * (3 * l) := by linarith
    exact le_of_mul_le_mul_right h8 (by positivity)
  have a3 : N3 ≤ (1 - t) * (m * l ^ 3 / 6) + l ^ 2 / 6 * (η * n ^ 2) := by
    rw [ht] at adj2
    have h8 : N3 * (3 * m) ≤ ((1 - t) * (m * l ^ 3 / 6) + l ^ 2 / 6 * (η * n ^ 2)) * (3 * m) := by linarith
    exact le_of_mul_le_mul_right h8 (by positivity)
  have r1 := mul_le_mul_of_nonneg_left a1 p1.le
  have r3 := mul_le_mul_of_nonneg_left a3 p3.le
  have e1 := err W1 m p1 b1 hm hmn
  have e3 := err W3 l p3 b3 hl hln
  set A0 := W0 * (m ^ 4 / 24) with hA0
  set A1 := W1 * (m ^ 3 * l / 6) with hA1
  set A2 := W2 * (m ^ 2 * l ^ 2 / 4) with hA2
  set A3 := W3 * (m * l ^ 3 / 6) with hA3
  have hA3' : 0 < A3 := by positivity
  have hA2' : A2 ≤ 6 * A0 := by
    have h5 : m ^ 2 * l ^ 2 / 4 ≤ m ^ 4 / 4 := by
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hlm 2) (by positivity : 0 ≤ m ^ 2)
      have e : m ^ 2 * m ^ 2 = m ^ 4 := by ring
      linarith
    have := mul_le_mul w20 h5 (by positivity) p0.le
    rw [hA2, hA0]; linarith
  have x2 : W2 * N2 = t * A2 := by rw [ht, hA2]; ring
  have y1 : W1 * N1 ≤ (1 - t) * A1 + W1 * (m ^ 2 / 6 * (η * n ^ 2)) := by rw [hA1]; linarith only [r1]
  have y3 : W3 * N3 ≤ (1 - t) * A3 + W3 * (l ^ 2 / 6 * (η * n ^ 2)) := by rw [hA3]; linarith only [r3]
  have y1' : W1 * N1 ≤ A1 - W1 * (τ * n ^ 4) := by rw [hA1]; linarith only [m1]
  -- two bounds
  have c1 := mul_le_mul_of_nonneg_left hMA (sub_nonneg.2 ht1)
  have c2 := mul_le_mul_of_nonneg_left hMB ht0
  have B2 : W1 * N1 + W2 * N2 + W3 * N3 ≤ M - t * A0 + 5 / 3 * u * Q := by linarith only [y1, y3, x2, e1, e3, c1, c2]
  have c3 := mul_nonneg ht0 hA3'.le
  have c4 := mul_le_mul_of_nonneg_left hA2' ht0
  have B1 : W1 * N1 + W2 * N2 + W3 * N3 ≤ M - W1 * (τ * n ^ 4) + 6 * (t * A0) + 5 / 6 * u * Q := by
    linarith only [y1', y3, x2, e3, hMA, c3, c4]
  linarith only [B1, B2, s0, s4, g1, hE, hbQ, huQ]

end PowersFive.Local
