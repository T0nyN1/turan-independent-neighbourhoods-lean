import Powers.Stable.Equal

/-!
# `EqualNear` and `EqualBest`
-/

namespace Powers

open Finset

/-- Lemma lem:var4. -/
theorem equalNear : EqualNear := by
  intro P hP
  refine ⟨2 + 3 * P, by positivity, fun p hp hpP hF n hn G hG δ hδ hδ1 X => ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [six_S_div hn] at hδ
  have h := (equal_gen (boundM_iff.2 hF) hp hn G hG (δ := δ) (by rw [← hδ]; field_simp) hδ1 X).2
  refine h.trans ?_
  have h0 : 0 ≤ √δ * (n : ℝ) ^ 3 := by positivity
  nlinarith

/-- A lower bound for the largest value for `n` vertices from one 4-graph on `n₁` vertices. -/
theorem best_ge_blow {n₁ n : ℕ} (h₁ : 1 ≤ n₁) (G₁ : KGraph 4 (Fin n₁)) (hG₁ : G₁.IndepNbhds) {p : ℝ} (hp : 1 ≤ p) (G : KGraph 4 (Fin n)) (hG : G.Best p) :
    ((n / n₁ : ℕ) : ℝ) ^ (3 + p) * G₁.S p ≤ G.S p := by
  have h₁' : 0 < n₁ := h₁
  let f : Fin n → Fin n₁ := fun i => ⟨i.1 % n₁, Nat.mod_lt _ h₁'⟩
  have hcnt : ∀ v, n / n₁ ≤ copies f v := by
    intro v
    have hlt : ∀ j : Fin (n / n₁), v.1 + n₁ * j.1 < n := by
      intro j
      have h1 : n₁ * (j.1 + 1) ≤ n₁ * (n / n₁) := Nat.mul_le_mul_left _ j.2
      have h2 := Nat.mul_div_le n n₁
      have h3 := v.2
      rw [Nat.mul_add] at h1
      omega
    have : ((univ : Finset (Fin (n / n₁))).image fun j => (⟨v.1 + n₁ * j.1, hlt j⟩ : Fin n)) ⊆ univ.filter fun w => f w = v := by
      intro w hw
      obtain ⟨j, -, rfl⟩ := mem_image.1 hw
      refine mem_filter.2 ⟨mem_univ _, Fin.ext ?_⟩
      change (v.1 + n₁ * j.1) % n₁ = v.1
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.2]
    refine le_trans (le_of_eq ?_) (card_le_card this)
    rw [card_image_of_injective, card_univ, Fintype.card_fin]
    intro a b hab
    have h1 := congrArg Fin.val hab
    simp only at h1
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left h₁' (by omega))
  refine le_trans ?_ (hG.2 (G₁.pull f) (pull_indep hG₁ f))
  rw [S_pull G₁ (by norm_num) f (by linarith), KGraph.S, mul_sum]
  refine sum_le_sum fun T hT => ?_
  have hc : T.card = 3 := (mem_powersetCard.1 hT).2
  rcases Nat.eq_zero_or_pos (n / n₁) with h0 | hm
  · rw [h0, Nat.cast_zero, Real.zero_rpow (by linarith), zero_mul]
    positivity
  have hmR : (0 : ℝ) < ((n / n₁ : ℕ) : ℝ) := by exact_mod_cast hm
  have e1 : ((n / n₁ : ℕ) : ℝ) ^ 3 ≤ ∏ v ∈ T, (copies f v : ℝ) := by
    rw [← hc, ← prod_const]
    gcongr with v _
    exact hcnt v
  have e2 : ((n / n₁ : ℕ) : ℝ) * (G₁.nbhd T).card ≤ ∑ v ∈ G₁.nbhd T, (copies f v : ℝ) := by
    rw [mul_comm, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun v _ => by exact_mod_cast hcnt v
  have e3 : (((n / n₁ : ℕ) : ℝ) * (G₁.nbhd T).card) ^ p ≤ (∑ v ∈ G₁.nbhd T, (copies f v : ℝ)) ^ p := Real.rpow_le_rpow (by positivity) e2 (by linarith)
  refine le_trans (le_of_eq ?_) (mul_le_mul e1 e3 (by positivity) (by positivity))
  rw [Real.mul_rpow hmR.le (by positivity), Real.rpow_add hmR]
  norm_cast
  ring

/-- Lemma four:lem:equal, here for all `p ≥ 1`. -/
theorem equal_best {p : ℝ} (hp : 1 ≤ p) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : KGraph 4 (Fin n), G.Best p → ∀ X : Finset (Fin n), |equalErr G p X| ≤ ε * (n : ℝ) ^ 3 := by
  obtain ⟨M, hM, hsup⟩ := exists_sup hp
  have hK : 0 < 2 + 3 * p := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r = min (1 / 2) (ε / (2 + 3 * p)) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact lt_min (by norm_num) (by positivity)
  have hr1 : r ≤ 1 / 2 := by rw [hr]; exact min_le_left _ _
  have hr2 : (2 + 3 * p) * r ≤ ε := by
    rw [mul_comm, ← le_div_iff₀ hK, hr]; exact min_le_right _ _
  obtain ⟨n₁, hn₁, G₁, hG₁, hv⟩ := hsup (r ^ 2 / 2) (by positivity)
  have hn₁R : (0 : ℝ) < n₁ := by exact_mod_cast hn₁
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (max (n₁ : ℝ) ((3 + p) * n₁ / (r ^ 2 / 2)))
  refine ⟨n₀, fun n hn G hG X => ?_⟩
  have hnn : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  have hnR : (0 : ℝ) < n := hn₁R.trans_le ((le_max_left _ _).trans (hn₀.trans hnn))
  have hn1 : 1 ≤ n := by exact_mod_cast hnR
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  have hx : (3 + p) * (n₁ / n) ≤ r ^ 2 / 2 := by
    have := (le_max_right _ _).trans (hn₀.trans hnn)
    rw [div_le_iff₀ (by positivity)] at this
    rw [← mul_div_assoc, div_le_iff₀ hnR]
    linarith
  have hx1 : (n₁ : ℝ) / n ≤ 1 := by
    rw [div_le_one hnR]
    exact (le_max_left _ _).trans (hn₀.trans hnn)
  have hfl : (n : ℝ) * (1 - n₁ / n) ≤ ((n / n₁ : ℕ) : ℝ) * n₁ := by
    have h1 := Nat.div_add_mod n n₁
    have h2 := Nat.mod_lt n hn₁
    have h3 : n ≤ (n / n₁) * n₁ + n₁ := by nlinarith
    have h4 : (n : ℝ) ≤ ((n / n₁ : ℕ) : ℝ) * n₁ + n₁ := by exact_mod_cast h3
    have h5 : (n : ℝ) * (1 - n₁ / n) = n - n₁ := by field_simp
    linarith
  have hb := best_ge_blow hn₁ G₁ hG₁ hp G hG
  -- compare the normalised values
  have hB : 1 - (3 + p) * (n₁ / n) ≤ (1 - (n₁ : ℝ) / n) ^ (3 + p) := by
    have := one_add_mul_self_le_rpow_one_add (show (-1 : ℝ) ≤ -(n₁ / n) by linarith) (show 1 ≤ 3 + p by linarith)
    rw [← sub_eq_add_neg] at this
    linarith
  have hval : (1 - (3 + p) * (n₁ / n)) * (6 * Sn G₁ p / (n₁ : ℝ) ^ 3) ≤ 6 * Sn G p / (n : ℝ) ^ 3 := by
    rw [← six_S_div hn₁, ← six_S_div hn1, le_div_iff₀ (by positivity)]
    have hS0 : 0 ≤ G₁.S p := sum_nonneg fun _ _ => by positivity
    calc _ ≤ (1 - (n₁ : ℝ) / n) ^ (3 + p) * (6 * G₁.S p / (n₁ : ℝ) ^ (3 + p)) * (n : ℝ) ^ (3 + p) := by gcongr
      _ = ((n : ℝ) * (1 - n₁ / n)) ^ (3 + p) * (6 * G₁.S p / (n₁ : ℝ) ^ (3 + p)) := by
          rw [Real.mul_rpow hnR.le (by linarith)]; ring
      _ ≤ (((n / n₁ : ℕ) : ℝ) * n₁) ^ (3 + p) * (6 * G₁.S p / (n₁ : ℝ) ^ (3 + p)) := by
          refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (mul_nonneg hnR.le (by linarith)) hfl (by linarith)) (by positivity)
      _ = 6 * (((n / n₁ : ℕ) : ℝ) ^ (3 + p) * G₁.S p) := by
          rw [Real.mul_rpow (by positivity) hn₁R.le]; field_simp
      _ ≤ 6 * G.S p := by linarith
  have hv0 : 0 ≤ 6 * Sn G₁ p / (n₁ : ℝ) ^ 3 := div_nonneg (by linarith [Sn_nonneg G₁ p]) (by positivity)
  have hv1 : 6 * Sn G₁ p / (n₁ : ℝ) ^ 3 ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Sn_le hn₁ G₁ hp]
  have hv2 : M - r ^ 2 / 2 ≤ 6 * Sn G₁ p / (n₁ : ℝ) ^ 3 := by rwa [le_div_iff₀ (by positivity)]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = M - 6 * Sn G p / (n : ℝ) ^ 3 := ⟨_, rfl⟩
  have hδr : δ ≤ r ^ 2 := by
    have h0 : 0 ≤ (3 + p) * ((n₁ : ℝ) / n) := by positivity
    have := mul_le_mul hx hv1 hv0 (by positivity)
    nlinarith
  have hsq : √δ ≤ r := by
    rw [← Real.sqrt_sq hr0.le]; exact Real.sqrt_le_sqrt hδr
  have h := (equal_gen hM hp hn1 G hG.1 (δ := δ) (by rw [hδ]; field_simp) (hδr.trans (by nlinarith)) X).2
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hn3.le)
  exact (mul_le_mul_of_nonneg_left hsq hK.le).trans hr2

theorem equalBest : EqualBest := fun _ hp ε hε => equal_best hp.le ε hε

end Powers
