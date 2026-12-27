import Three.Exact.Core
import Three.Exact.Stab

/-! # Theorem 1.3 for the sum of squares, `n ≥ 10⁶` -/

namespace Three.Exact

open Finset

/-- The function `t ↦ t²`. -/
noncomputable def sq' : ℝ → ℝ := fun t => t ^ 2

theorem sq_admissible : StrictAdmissible sq' where
  convex := (Even.strictConvexOn_pow (by decide : Even 2) (by norm_num)).subset (Set.subset_univ _)
    (convex_Icc 0 1)
  nonneg := fun t _ => sq_nonneg t
  zero := by simp [sq']

theorem sq_slope {ρ p : ℝ} (h : 2 * ρ ≤ p) : Slope sq' ρ p := fun s t hs hst ht => by
  have h1 : (t + s) * (t - s) ≤ p * (t - s) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h2 : (t + s) * (t - s) = t ^ 2 - s ^ 2 := by ring
  unfold sq'
  linarith

theorem sq_F (a : ℝ) : F sq' a = 1 / 4 - (a ^ 2 - 1 / 2) ^ 2 := by
  unfold F sq'; ring

/-- The lower bound for the maximum. -/
theorem sq_lower (N : ℕ) (hN : 100 ≤ N) :
    ∃ m, 1 ≤ m ∧ m ≤ N ∧ (N : ℝ) ^ 2 / 8 - N / 2 ≤ f sq' N m := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hm : (10 : ℝ) ≤ m := by
    have : 10 ≤ m := by omega
    exact_mod_cast this
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = m / √2 := ⟨_, rfl⟩
  have hs2 : (m : ℝ) ^ 2 = 2 * s ^ 2 := by
    rw [hs, div_pow, Real.sq_sqrt (by norm_num)]; ring
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hsm : s ≤ m := by nlinarith only [hs2, hs0, hm]
  have hs5 : 5 ≤ s := by nlinarith only [hs2, hs0, hm]
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌊s⌋₊ := ⟨_, rfl⟩
  have ht1 : (t : ℝ) ≤ s := ht ▸ Nat.floor_le hs0
  have ht2 : s - 1 < t := by
    have := Nat.lt_floor_add_one s
    rw [← ht] at this; linarith
  have htm : t ≤ m := by exact_mod_cast ht1.trans hsm
  refine ⟨t + 1, by omega, by omega, ?_⟩
  have hN0 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have e : f sq' (m + 1) (t + 1)
      = t * (t + 1) * ((m : ℝ) ^ 2 - (t : ℝ) ^ 2) / 2 / ((m : ℝ) + 1) ^ 2 := by
    unfold f sq'
    rw [Nat.cast_choose_two]
    push_cast
    field_simp
    ring
  rw [e, le_div_iff₀ (by positivity), hs2]
  push_cast
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have e1 : 0 ≤ s ^ 2 - (t : ℝ) ^ 2 := by nlinarith only [ht0, ht1]
  have e2 : s ^ 2 - (t : ℝ) ^ 2 ≤ 2 * s := by nlinarith only [ht0, ht1, ht2, hs5]
  have e3 : (s ^ 2 - (t : ℝ) ^ 2) ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ e1 e2 2
  have e4 : (s - 1) * s ^ 2 ≤ t * (2 * s ^ 2 - (t : ℝ) ^ 2) :=
    mul_le_mul ht2.le (by linarith) (by positivity) ht0
  have e5 : (m : ℝ) ^ 4 = 4 * s ^ 4 := by
    rw [show (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 by ring, hs2]; ring
  have e6 : 0 ≤ s ^ 2 * (s - 5) := mul_nonneg (sq_nonneg s) (by linarith)
  have e7 : (((m : ℝ) + 1) ^ 2 / 8 - ((m : ℝ) + 1) / 2) * ((m : ℝ) + 1) ^ 2
      = (m : ℝ) ^ 4 / 8 - 3 / 4 * (m : ℝ) ^ 2 - m - 3 / 8 := by ring
  rw [e7, e5, hs2]
  nlinarith only [e3, e4, e6, hm, hs2, hs5]

section Fixed

variable {V : Type*} [Fintype V] [DecidableEq V] {G : ThreeGraph V}

local notation "n" => (Fintype.card V : ℝ)

/-- The sum of the contributions. -/
theorem sq_sum_q (hn : 0 < n) : 4 * G.sum sq' - n / 2 ≤ ∑ v, q sq' G v := by
  rw [sum_q G sq_admissible.zero]
  have h1 : ∀ x y : V, 2 * sq' ((G.codeg x y : ℝ) / n) - 1 / n
      ≤ (G.codeg x y : ℝ) * inc sq' n (G.codeg x y) := fun x y => by
    have e : (G.codeg x y : ℝ) * inc sq' n (G.codeg x y)
        = 2 * sq' ((G.codeg x y : ℝ) / n) - (G.codeg x y : ℝ) / n * (1 / n) := by
      unfold inc sq'; field_simp; ring
    have h2 : (G.codeg x y : ℝ) / n ≤ 1 := (div_le_one hn).2 (codeg_le_card G x y)
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 1 / n)
    rw [e]; linarith
  have h2 := Finset.sum_le_sum fun x (_ : x ∈ (univ : Finset V)) =>
    Finset.sum_le_sum fun y (_ : y ∈ (univ : Finset V)) => h1 x y
  have h3 : ∑ x : V, ∑ y : V, (2 * sq' ((G.codeg x y : ℝ) / n) - 1 / n) = 4 * G.sum sq' - n := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [sum_eq G sq_admissible.zero]
    field_simp
    ring
  rw [h3] at h2
  linarith

/-- The numbers of Section 6. -/
theorem sq_nums {a i : ℝ} (h1 : 7063 / 10000 ≤ a) (h2 : a ≤ 7079 / 10000) (h3 : 499 / 1000 ≤ a ^ 2)
    (hi0 : 0 < i) (hi1 : i ≤ 1 / 10 ^ 6) :
    Nums sq' a (1 / 200) (5001 / 10 ^ 6) (34 / 1000) (75 / 10 ^ 4) 2 (2 * (a + 1 / 200))
      (2 * (1 - a + 1 / 200)) (1 / 100) (57 / 1000) (1 / 2 - 5 / 2 * i - 5 * i - 1 / 2 * 2 * (75 / 10 ^ 4))
      (1135 / 10 ^ 4) (835 / 10 ^ 4) := by
  -- the tangent and the chord of the parabola
  have ha : 0 ≤ a := by linarith
  have c1 : 0 ≤ (a - 7071 / 10000) ^ 2 := sq_nonneg _
  have c2 : 0 ≤ (a - 7063 / 10000) * (7079 / 10000 - a) := mul_nonneg (by linarith) (by linarith)
  have c3 := mul_nonneg ha c1
  have c4 := mul_nonneg ha c2
  have d1 : sq' a / a = a := by unfold sq'; field_simp
  have d2 : sq' (1 - a) / (1 - a) = 1 - a := by
    unfold sq'
    rw [sq, mul_div_assoc, div_self (by linarith), mul_one]
  have d3 : sq' (1 - a) = (1 - a) ^ 2 := rfl
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [d3]; linarith
  · rw [d1]; linarith
  · rw [d1, d2, d3]; linarith
  · rw [d1, d2, d3]; linarith
  · rw [d1, d2, d3]; linarith

/-- The four steps for an extremal `3`-graph. -/
theorem sq_core (hG : G.Free) (hn : 0 < n) (hmax : ∀ H : ThreeGraph V, H.Free → H.sum sq' ≤ G.sum sq')
    (A : Finset V) {a i : ℝ} (hAa : (A.card : ℝ) / n = a) (h1 : 7063 / 10000 ≤ a) (h2 : a ≤ 7079 / 10000)
    (h3 : 499 / 1000 ≤ a ^ 2) (h4 : a ^ 2 ≤ 501 / 1000) (hi : i = 1 / n) (hi0 : 0 < i) (hi1 : i ≤ 1 / 10 ^ 6)
    (hlow : n ^ 2 / 8 - n / 2 ≤ G.sum sq')
    (hdiff : ((diff G (odd A)).card : ℝ) ≤ 372 / 10 * i * n ^ 3) :
    ∃ W : Finset V, W.Nonempty ∧ G.sum sq' ≤ f sq' (Fintype.card V) W.card ∧
      (G.sum sq' = f sq' (Fintype.card V) W.card → G = odd W) := by
  have hdivi : ∀ r : ℝ, r / n = r * i := fun r => by rw [hi]; ring
  have hin : i * n = 1 := by rw [hi]; field_simp
  have hφ1 : sq' 1 = 1 := by simp [sq']
  have hQ : (1 / 2 - 5 / 2 * i) * n ^ 2 ≤ ∑ v, q sq' G v := by
    have e : (1 / 2 - 5 / 2 * i) * n ^ 2 = 1 / 2 * n ^ 2 - 5 / 2 * n := by linear_combination (-5 / 2 * n) * hin
    have := sq_sum_q (G := G) hn
    rw [e]; linarith
  have hnums := sq_nums h1 h2 h3 hi0 hi1
  have hai : a * i ≤ 1 * i := mul_le_mul_of_nonneg_right (by linarith) hi0.le
  refine core sq_admissible hG hn hmax (Λ := 2) (ρ := 1) (sq_slope (by norm_num))
    (fun x y => by rw [one_mul]; exact codeg_le_card G x y) A (γ := 1 / 200) (γ' := 5001 / 10 ^ 6)
    (γ₁ := 34 / 1000) (κ := 75 / 10 ^ 4) (p0 := 1 / 100) (Q := 1 / 2 - 5 / 2 * i) (m := 79 / 100) (μ := 5 / 10 ^ 5)
    (u := 291 / 1000) (y := 137 / 1000) hAa (by linarith) (by linarith) (sq_slope le_rfl) (sq_slope le_rfl)
    (sq_slope (by norm_num)) hdiff hQ (by norm_num) ?_ ?_ ?_ ?_
    (by rw [hφ1, hdivi]; convert hnums using 1; ring) ?_ ?_ (by norm_num) ?_ ?_ ?_ ?_ ?_ (fun ω w1 w2 => ?_)
  · rw [← hi]; linarith
  · linarith
  · rw [← hi]; linarith
  · rw [hdivi]; linarith
  · rw [hdivi]; linarith
  · rw [hdivi, hdivi]; linarith
  · linarith
  · linarith
  · rw [← hi]; linarith
  · rw [hdivi]; linarith
  · norm_num
  · have w3 := mul_self_le_mul_self (by linarith : 0 ≤ a - 5 / 10 ^ 5) w1
    have w4 := mul_self_le_mul_self (by linarith : 0 ≤ ω) w2
    have w5 : ω * i ≤ 1 * i := mul_le_mul_of_nonneg_right (by linarith) hi0.le
    rw [hdivi, ← hi]
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
    unfold sq'
    linarith [sq_nonneg i]

end Fixed

/-- Theorem 6.1. -/
theorem exactSquares (hD : Density) (hN : Nodes) (hL : LargeFirst) (hH : Hinge) (hT : Tight)
    (hS : Strict) : ExactSquares := by
  intro N hN6
  change ExactFor sq' N
  have hNR : (10 : ℝ) ^ 6 ≤ N := by exact_mod_cast hN6
  have hN0 : (0 : ℝ) < N := by linarith
  have hcard : (Fintype.card (Fin N) : ℝ) = N := by simp
  obtain ⟨i, hi⟩ : ∃ i : ℝ, i = 1 / N := ⟨_, rfl⟩
  have hi0 : 0 < i := by rw [hi]; positivity
  have hi1 : i ≤ 1 / 10 ^ 6 := by rw [hi]; exact one_div_le_one_div_of_le (by norm_num) hNR
  have hin : i * N = 1 := by rw [hi]; field_simp
  have hn : (0 : ℝ) < Fintype.card (Fin N) := by rw [hcard]; exact hN0
  refine exactFor_of sq_admissible.zero fun G hG hmax => ?_
  obtain ⟨m, hm1, hm2, hm3⟩ := sq_lower N (by omega)
  have hlow : (Fintype.card (Fin N) : ℝ) ^ 2 / 8 - Fintype.card (Fin N) / 2 ≤ G.sum sq' := by
    obtain ⟨A', -, hA'⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := m)
      (by simpa using hm2)
    have h1 := hmax _ (odd_free A')
    rw [sum_odd_eq A' sq_admissible.zero, hA', Fintype.card_fin] at h1
    rw [hcard]; exact hm3.trans h1
  have hSS : 1 / 4 - i ≤ G.S (fun _ => 1 / (Fintype.card (Fin N) : ℝ)) sq' := by
    rw [uniform_S G sq_admissible.zero]
    rw [show 2 / (Fintype.card (Fin N) : ℝ) ^ 2 * G.sum sq'
      = 2 * G.sum sq' / (Fintype.card (Fin N) : ℝ) ^ 2 by ring, le_div_iff₀ (by positivity)]
    rw [hcard] at hlow ⊢
    have : (1 / 4 - i) * (N : ℝ) ^ 2 = N ^ 2 / 4 - N := by linear_combination (-(N : ℝ)) * hin
    rw [this]; linarith
  obtain ⟨x, y, hxy, hmaxw⟩ := uniform_max G (by simpa using (by omega : 2 ≤ N))
  obtain ⟨a, ha⟩ : ∃ a, a = (G.codeg x y : ℝ) / Fintype.card (Fin N) := ⟨_, rfl⟩
  rw [← ha] at hmaxw
  rcases cases hD hN hL hH hT hS sq_admissible G a hG (uniform_weight hn) hmaxw with h | h | h | h
  · exfalso
    have : sq' (1 / 2) = 1 / 4 := by unfold sq'; norm_num
    rw [this] at h; linarith
  · exfalso
    rw [sq_F] at h
    have : sq' (9 / 25) / (9 / 25) = 9 / 25 := by unfold sq'; norm_num
    rw [this] at h; linarith
  · exfalso; linarith
  obtain ⟨ha0, ha1, hdef, hF, hH0, hdist⟩ := h
  rw [sq_F] at hdef hF
  have hb : sq' (1 - a) / (1 - a) = 1 - a := by
    unfold sq'; rw [sq, mul_div_assoc, div_self (by linarith), mul_one]
  rw [hb] at hdef
  obtain ⟨H, hHd⟩ : ∃ H, H = 3 * a ^ 2 * (1 - a)
    - G.hinge (fun _ => 1 / (Fintype.card (Fin N) : ℝ)) 0 := ⟨_, rfl⟩
  rw [← hHd] at hdef hH0
  have hsq : (a ^ 2 - 1 / 2) ^ 2 ≤ (1 / 1000) ^ 2 := by
    refine le_trans ?_ (by norm_num : (1 : ℝ) / 10 ^ 6 ≤ _); linarith
  have hab := abs_le.1 (abs_le_of_sq_le_sq hsq (by norm_num))
  have a3 : 499 / 1000 ≤ a ^ 2 := by linarith
  have a4 : a ^ 2 ≤ 501 / 1000 := by linarith
  have a1 : 7063 / 10000 ≤ a := by nlinarith only [a3, ha0]
  have a2 : a ≤ 7079 / 10000 := by nlinarith only [a4, ha0]
  have hH1 : (1 - a) * H ≤ i := by linarith [sq_nonneg (a ^ 2 - 1 / 2)]
  have hdist := hdist x y hxy (by rw [uniform_w, ha])
  rcases hdist with ⟨h, -⟩ | ⟨-, hdist⟩
  · exfalso; linarith
  rw [← hHd] at hdist
  have hdist' : distW G (odd (G.nbhd x y)) (fun _ => 1 / (Fintype.card (Fin N) : ℝ)) ≤ 62 / 10 * i := by
    refine hdist.trans ?_
    have e1 : H ≤ 3424 / 1000 * i := by
      have : 2921 / 10000 * H ≤ (1 - a) * H := mul_le_mul_of_nonneg_right (by linarith) hH0
      linarith
    have e2 : 2 * (1 - a) / (3 * (3 * a - 2)) * H ≤ 5608 / 1000 * i := by
      have h0 : 0 < 3 * (3 * a - 2) := by linarith
      have : 2 * (1 - a) / (3 * (3 * a - 2)) * H = 2 * ((1 - a) * H) / (3 * (3 * a - 2)) := by ring
      rw [this, div_le_iff₀ h0]
      have : 5608 / 1000 * i * (3567 / 10000) ≤ 5608 / 1000 * i * (3 * (3 * a - 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    linarith
  have hdiff : ((diff G (odd (G.nbhd x y))).card : ℝ) ≤ 372 / 10 * i * (Fintype.card (Fin N) : ℝ) ^ 3 := by
    rw [card_diff]
    have := mul_le_mul_of_nonneg_left hdist' (by positivity : 0 ≤ 6 * (Fintype.card (Fin N) : ℝ) ^ 3)
    linarith
  obtain ⟨W, h1, h2, h3⟩ := sq_core hG hn hmax (G.nbhd x y) (a := a) (by rw [ha]; rfl) a1 a2 a3 a4
    (by rw [hcard]; exact hi) hi0 hi1 hlow hdiff
  rw [Fintype.card_fin] at h2 h3
  exact ⟨W, h1, h2, h3⟩

end Three.Exact
