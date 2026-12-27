import PowersFive.Steps
import Powers.Stable.Equal

/-!
# Equal contributions of the vertices in nearly extremal 5-graphs

`BoundM M p` says that `24 S_p ≤ M n ^ (4 + p)` for all 5-graphs with independent neighbourhoods. If it holds, then in a 5-graph whose value is
`M - δ` the vertices contribute almost equally. The proof changes the weights of the vertices (blow-ups with two multiplicities).
-/

namespace PowersFive

open Finset Powers

/-- `24 S_p ≤ M n ^ (4 + p)` for all 5-graphs with independent neighbourhoods. -/
def BoundM (M p : ℝ) : Prop := ∀ (n : ℕ) (G : KGraph 5 (Fin n)), G.IndepNbhds → 24 * G.S p ≤ M * (n : ℝ) ^ (4 + p)

theorem BoundM.fintype {M p : ℝ} (h : BoundM M p) {W : Type*} [Fintype W] [DecidableEq W] (G : KGraph 5 W) (hG : G.IndepNbhds) :
    24 * G.S p ≤ M * (Fintype.card W : ℝ) ^ (4 + p) := by
  rw [← S_pull_equiv G (Fintype.equivFin W).symm]
  exact h _ _ (pull_indep hG _)

theorem boundM_iff {p : ℝ} : BoundM (24 * lam 5 p) p ↔ FiveBoundAt p := by
  constructor
  · intro h n G hG
    have := h n G hG
    linarith
  · intro h n G hG
    have := h n G hG
    linarith

/-- The inequality for one 4-set. -/
theorem term_ge {p t s σ : ℝ} (hp : 1 ≤ p) (ht : |t| ≤ 1) (hs : 0 ≤ s) (hσ : |σ| ≤ s) {x y z w : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (hw : |w| ≤ 1) :
    s ^ p + t * (s ^ p * (x + y + z + w) + p * s ^ (p - 1) * σ) - (11 + 15 * p) * t ^ 2 * s ^ p ≤
      (1 + t * x) * (1 + t * y) * (1 + t * z) * (1 + t * w) * (s + t * σ) ^ p := by
  have h := Powers.term_ge hp ht hs hσ hx hy hz
  have htw : |t * w| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul ht hw (abs_nonneg _) zero_le_one).trans (one_mul _).le
  obtain ⟨h1, h2⟩ := abs_le.1 htw
  have h3 := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + t * w by linarith)
  have hsp : 0 ≤ s ^ p := Real.rpow_nonneg hs _
  have hs1 : s ^ (p - 1) * s = s ^ p := by
    rcases hs.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_add_one h0.ne']; congr 1; ring
  have h4 : |s ^ (p - 1) * σ| ≤ s ^ p := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hs _), ← hs1]
    exact mul_le_mul_of_nonneg_left hσ (Real.rpow_nonneg hs _)
  have h5 : |s ^ p * (x + y + z) + p * (s ^ (p - 1) * σ)| ≤ (3 + p) * s ^ p := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hsp, abs_mul, abs_of_nonneg (by linarith : 0 ≤ p)]
    have h6 : |x + y + z| ≤ 3 := by linarith [abs_add_three x y z]
    have := mul_le_mul_of_nonneg_left h6 hsp
    have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ p by linarith)
    linarith
  have h7 : |w * (s ^ p * (x + y + z) + p * (s ^ (p - 1) * σ))| ≤ (3 + p) * s ^ p := by
    rw [abs_mul]
    exact (mul_le_mul hw h5 (abs_nonneg _) zero_le_one).trans (one_mul _).le
  have h8 := mul_le_mul_of_nonneg_left (abs_le.1 h7).1 (sq_nonneg t)
  have h9 : 0 ≤ (4 + 7 * p) * t ^ 2 * s ^ p * (1 - t * w) := mul_nonneg (mul_nonneg (by positivity) hsp) (by linarith)
  calc _ ≤ (1 + t * w) * (s ^ p + t * (s ^ p * (x + y + z) + p * s ^ (p - 1) * σ) - (4 + 7 * p) * t ^ 2 * s ^ p) := by linarith
    _ ≤ _ := h3
    _ = _ := by ring

/-! ## Blow-ups with multiplicities -/

theorem weighted {M p : ℝ} (hM : BoundM M p) (hp : 1 ≤ p) {n : ℕ} (G : KGraph 5 (Fin n)) (hG : G.IndepNbhds) (m : Fin n → ℕ) :
    24 * ∑ T ∈ (univ : Finset (Fin n)).powersetCard 4, (∏ v ∈ T, (m v : ℝ)) * (∑ v ∈ G.nbhd T, (m v : ℝ)) ^ p ≤ M * (∑ v, (m v : ℝ)) ^ (4 + p) := by
  have h := hM.fintype (G.pull (Sigma.fst : (Σ v, Fin (m v)) → Fin n)) (pull_indep hG _)
  rw [S_pull G (by norm_num) _ (by linarith)] at h
  simp only [copies_sigma, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum] at h
  exact h

theorem weighted_dev {M p : ℝ} (hM : BoundM M p) (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) (G : KGraph 5 (Fin n)) (hG : G.IndepNbhds)
    (X : Finset (Fin n)) (t : ℚ) (ht : |t| ≤ 1) :
    24 * ∑ T ∈ (univ : Finset (Fin n)).powersetCard 4, (∏ v ∈ T, (1 + (t : ℝ) * dev X v)) * (∑ v ∈ G.nbhd T, (1 + (t : ℝ) * dev X v)) ^ p ≤
      M * (n : ℝ) ^ (4 + p) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (0 : ℝ) < t.den := by exact_mod_cast t.den_pos
  have hrq : (t : ℝ) = (t.num : ℝ) / t.den := by exact_mod_cast (Rat.num_div_den t).symm
  have htR : |(t : ℝ)| ≤ 1 := by exact_mod_cast ht
  obtain ⟨m, hm⟩ : ∃ m : Fin n → ℕ, ∀ v, (m v : ℝ) = (n * t.den) * (1 + (t : ℝ) * dev X v) := by
    refine ⟨fun v => ((n : ℤ) * t.den + t.num * (n * (if v ∈ X then 1 else 0) - X.card)).toNat, fun v => ?_⟩
    have e : (((n : ℤ) * t.den + t.num * (n * (if v ∈ X then 1 else 0) - X.card) : ℤ) : ℝ) = (n * t.den) * (1 + (t : ℝ) * dev X v) := by
      unfold dev
      rw [hrq]
      push_cast
      split_ifs <;> field_simp
    have h0 : 0 ≤ 1 + (t : ℝ) * dev X v := by
      have : |(t : ℝ) * dev X v| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul htR (abs_dev_le X v) (abs_nonneg _) zero_le_one).trans (one_mul _).le
      linarith [(abs_le.1 this).1]
    have h1 : (0 : ℝ) ≤ (((n : ℤ) * t.den + t.num * (n * (if v ∈ X then 1 else 0) - X.card) : ℤ) : ℝ) := by
      rw [e]; positivity
    have h2 := Int.toNat_of_nonneg (Int.cast_nonneg_iff.1 h1)
    rw [← e]
    exact_mod_cast h2
  have h := weighted hM hp G hG m
  have hc : (0 : ℝ) < n * t.den := by positivity
  have e1 : ∑ v, (m v : ℝ) = (n * t.den) * n := by
    simp only [hm]
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_dev hn X]
    simp
  have e2 : ∀ T ∈ (univ : Finset (Fin n)).powersetCard 4, (∏ v ∈ T, (m v : ℝ)) * (∑ v ∈ G.nbhd T, (m v : ℝ)) ^ p =
      ((n * t.den : ℝ)) ^ (4 + p) * ((∏ v ∈ T, (1 + (t : ℝ) * dev X v)) * (∑ v ∈ G.nbhd T, (1 + (t : ℝ) * dev X v)) ^ p) := by
    intro T hT
    have hc4 := (mem_powersetCard.1 hT).2
    have h0 : 0 ≤ ∑ v ∈ G.nbhd T, (1 + (t : ℝ) * dev X v) := by
      refine sum_nonneg fun v _ => ?_
      have := (Nat.cast_nonneg (α := ℝ) (m v))
      rw [hm] at this
      exact nonneg_of_mul_nonneg_right this hc
    simp only [hm]
    rw [prod_mul_distrib, prod_const, hc4, ← mul_sum, Real.mul_rpow hc.le h0, Real.rpow_add hc]
    norm_cast
    ring
  rw [sum_congr rfl e2, ← mul_sum, e1, Real.mul_rpow hc.le hnR.le] at h
  have hP : (0 : ℝ) < (n * t.den : ℝ) ^ (4 + p) := by positivity
  refine le_of_mul_le_mul_left ?_ hP
  linarith

/-! ## Normalised sums -/

/-- `S_p(G) / n ^ p` as a sum. -/
noncomputable def Sn {n : ℕ} (G : KGraph 5 (Fin n)) (p : ℝ) : ℝ := ∑ T ∈ (univ : Finset (Fin n)).powersetCard 4, (((G.nbhd T).card : ℝ) / n) ^ p

theorem Sn_mul {n : ℕ} (hn : 1 ≤ n) (G : KGraph 5 (Fin n)) (p : ℝ) : Sn G p * (n : ℝ) ^ p = G.S p := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold Sn KGraph.S
  rw [sum_mul]
  refine sum_congr rfl fun T _ => ?_
  rw [Real.div_rpow (by positivity) hnR.le, div_mul_cancel₀ _ (by positivity)]

theorem rpow_four_add {n : ℕ} (hn : 1 ≤ n) (p : ℝ) : (n : ℝ) ^ (4 + p) = (n : ℝ) ^ 4 * (n : ℝ) ^ p := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_add hnR]
  norm_cast

theorem S_div {n : ℕ} (hn : 1 ≤ n) (G : KGraph 5 (Fin n)) (p : ℝ) : 24 * G.S p / (n : ℝ) ^ (4 + p) = 24 * Sn G p / (n : ℝ) ^ 4 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Sn_mul hn, rpow_four_add hn]
  field_simp

theorem card_quads (n : ℕ) : (((univ : Finset (Fin n)).powersetCard 4).card : ℝ) ≤ (n : ℝ) ^ 4 / 24 := by
  rw [card_powersetCard, card_univ, Fintype.card_fin]
  have := choose_le n 4
  norm_num [Nat.factorial] at this
  exact this

theorem codeg_div_mem {n : ℕ} (hn : 1 ≤ n) (X : Finset (Fin n)) : 0 ≤ (X.card : ℝ) / n ∧ (X.card : ℝ) / n ≤ 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hnR]
  exact_mod_cast (card_le_univ X).trans (Fintype.card_fin n).le

theorem Sn_le {n : ℕ} (hn : 1 ≤ n) (G : KGraph 5 (Fin n)) {p : ℝ} (hp : 1 ≤ p) : Sn G p ≤ (n : ℝ) ^ 4 / 24 := by
  refine le_trans ?_ (card_quads n)
  unfold Sn
  refine (sum_le_card_nsmul _ _ 1 fun T _ => ?_).trans (by simp)
  obtain ⟨h0, h1⟩ := codeg_div_mem hn (G.nbhd T)
  exact Real.rpow_le_one h0 h1 (by linarith)

theorem Sn_nonneg {n : ℕ} (G : KGraph 5 (Fin n)) (p : ℝ) : 0 ≤ Sn G p := sum_nonneg fun _ _ => by positivity

/-! ## Equal contributions -/

/-- The first order condition with an error term, for one step length. -/
theorem equal_step {M p : ℝ} (hM : BoundM M p) (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) (G : KGraph 5 (Fin n)) (hG : G.IndepNbhds)
    (X : Finset (Fin n)) (t : ℚ) (ht : |t| ≤ 1) :
    24 * ((t : ℝ) * equalErr G p X) ≤ M * (n : ℝ) ^ 4 - 24 * Sn G p + (11 + 15 * p) * (t : ℝ) ^ 2 * (n : ℝ) ^ 4 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have htR : |(t : ℝ)| ≤ 1 := by exact_mod_cast ht
  have h := weighted_dev hM hp hn G hG X t ht
  have hterm : ∀ T ∈ (univ : Finset (Fin n)).powersetCard 4,
      (((G.nbhd T).card : ℝ) / n) ^ p + (t : ℝ) * (((T ∩ X).card : ℝ) * (((G.nbhd T).card : ℝ) / n) ^ p +
        p * (((G.nbhd T).card : ℝ) / n) ^ (p - 1) * (((G.nbhd T ∩ X).card : ℝ) / n) -
        (4 + p) * ((X.card : ℝ) / n) * (((G.nbhd T).card : ℝ) / n) ^ p) - (11 + 15 * p) * (t : ℝ) ^ 2 * (((G.nbhd T).card : ℝ) / n) ^ p ≤
      ((∏ v ∈ T, (1 + (t : ℝ) * dev X v)) * (∑ v ∈ G.nbhd T, (1 + (t : ℝ) * dev X v)) ^ p) / (n : ℝ) ^ p := by
    intro T hT
    have hc4 := (mem_powersetCard.1 hT).2
    set s := ((G.nbhd T).card : ℝ) / n with hs
    obtain ⟨hs0, hs1⟩ := codeg_div_mem hn (G.nbhd T)
    rw [← hs] at hs0 hs1
    set σ := (∑ v ∈ G.nbhd T, dev X v) / n with hσ
    have hσs : |σ| ≤ s := by
      rw [hσ, abs_div, abs_of_pos hnR, hs]
      refine div_le_div_of_nonneg_right ?_ hnR.le
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun v _ => abs_dev_le X v).trans (by simp))
    have hsumind : ∀ Y : Finset (Fin n), ∑ v ∈ Y, dev X v = ((Y ∩ X).card : ℝ) - Y.card * ((X.card : ℝ) / n) := by
      intro Y
      unfold dev
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter]
    have hsum : ∑ v ∈ G.nbhd T, (1 + (t : ℝ) * dev X v) = n * (s + t * σ) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hs, hσ]
      field_simp
    have h0 : 0 ≤ s + t * σ := by
      have : |(t : ℝ) * σ| ≤ s := by
        rw [abs_mul]
        exact (mul_le_mul htR hσs (abs_nonneg _) zero_le_one).trans (one_mul _).le
      linarith [(abs_le.1 this).1]
    obtain ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, hTe⟩ := card_eq_four.1 hc4
    have hprod : ∏ v ∈ T, (1 + (t : ℝ) * dev X v) = (1 + t * dev X x) * (1 + t * dev X y) * (1 + t * dev X z) * (1 + t * dev X w) := by
      rw [hTe, prod_insert (by simp [hxy, hxz, hxw]), prod_insert (by simp [hyz, hyw]), prod_insert (by simp [hzw]), prod_singleton]; ring
    have hsum3 : dev X x + dev X y + dev X z + dev X w = ((T ∩ X).card : ℝ) - 4 * ((X.card : ℝ) / n) := by
      have := hsumind T
      rw [hc4] at this
      rw [← Nat.cast_ofNat (R := ℝ) (n := 4), ← this, hTe, sum_insert (by simp [hxy, hxz, hxw]), sum_insert (by simp [hyz, hyw]),
        sum_insert (by simp [hzw]), sum_singleton]; ring
    have key := term_ge hp htR hs0 hσs (abs_dev_le X x) (abs_dev_le X y) (abs_dev_le X z) (abs_dev_le X w)
    rw [hsum, hprod, Real.mul_rpow hnR.le h0]
    have e : (1 + (t : ℝ) * dev X x) * (1 + t * dev X y) * (1 + t * dev X z) * (1 + t * dev X w) * ((n : ℝ) ^ p * (s + t * σ) ^ p) / (n : ℝ) ^ p =
        (1 + (t : ℝ) * dev X x) * (1 + t * dev X y) * (1 + t * dev X z) * (1 + t * dev X w) * (s + t * σ) ^ p := by
      field_simp
    rw [e]
    refine le_trans (le_of_eq ?_) key
    have hσe : σ = ((G.nbhd T ∩ X).card : ℝ) / n - s * ((X.card : ℝ) / n) := by
      rw [hσ, hsumind, hs]; field_simp
    have hsp : s ^ (p - 1) * σ = s ^ (p - 1) * (((G.nbhd T ∩ X).card : ℝ) / n) - s ^ p * ((X.card : ℝ) / n) := by
      rcases hs0.eq_or_lt with h00 | h00
      · have hz : ((G.nbhd T ∩ X).card : ℝ) = 0 := by
          have : ((G.nbhd T).card : ℝ) = 0 := by
            have := h00.symm
            rw [hs, div_eq_zero_iff] at this
            exact this.resolve_right hnR.ne'
          have h2 : (G.nbhd T).card = 0 := by exact_mod_cast this
          have h3 : (G.nbhd T ∩ X).card = 0 := Nat.le_zero.1 ((card_le_card inter_subset_left).trans h2.le)
          exact_mod_cast h3
        rw [hσe, hz, ← h00, Real.zero_rpow (by linarith : p ≠ 0)]
        ring
      · have hs1' : s ^ (p - 1) * s = s ^ p := by
          rw [← Real.rpow_add_one h00.ne']; congr 1; ring
        rw [hσe, ← hs1']; ring
    rw [hsum3]
    linear_combination (-(t : ℝ) * p) * hsp
  have hsum := sum_le_sum hterm
  rw [← sum_div, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  change Sn G p + (t : ℝ) * equalErr G p X - (11 + 15 * p) * (t : ℝ) ^ 2 * Sn G p ≤ _ at hsum
  rw [le_div_iff₀ (by positivity)] at hsum
  rw [rpow_four_add hn] at h
  have h2 : 24 * (Sn G p + (t : ℝ) * equalErr G p X - (11 + 15 * p) * (t : ℝ) ^ 2 * Sn G p) * (n : ℝ) ^ p ≤ M * (n : ℝ) ^ 4 * (n : ℝ) ^ p := by linarith
  have h3 := le_of_mul_le_mul_right h2 (by positivity)
  have h4 : (11 + 15 * p) * (t : ℝ) ^ 2 * Sn G p ≤ (11 + 15 * p) * (t : ℝ) ^ 2 * ((n : ℝ) ^ 4 / 24) :=
    mul_le_mul_of_nonneg_left (Sn_le hn G hp) (mul_nonneg (by linarith) (sq_nonneg _))
  linarith

theorem equal_gen {M p : ℝ} (hM : BoundM M p) (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) (G : KGraph 5 (Fin n)) (hG : G.IndepNbhds) {δ : ℝ}
    (hδ : M * (n : ℝ) ^ 4 - 24 * Sn G p = δ * (n : ℝ) ^ 4) (hδ1 : δ ≤ 1 / 4) (X : Finset (Fin n)) :
    0 ≤ δ ∧ |equalErr G p X| ≤ (1 + 2 * p) * √δ * (n : ℝ) ^ 4 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn4 : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
  have hδ0 : 0 ≤ δ := by
    have h := equal_step hM hp hn G hG X 0 (by simp)
    simp only [Rat.cast_zero, zero_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
    rw [hδ] at h
    exact nonneg_of_mul_nonneg_left h hn4
  refine ⟨hδ0, ?_⟩
  set E := |equalErr G p X| with hE
  have hE0 : 0 ≤ E := abs_nonneg _
  have hstep : ∀ t : ℚ, 0 < t → t ≤ 1 → 24 * ((t : ℝ) * E) ≤ δ * (n : ℝ) ^ 4 + (11 + 15 * p) * (t : ℝ) ^ 2 * (n : ℝ) ^ 4 := by
    intro t h0 h1
    have a := equal_step hM hp hn G hG X t (by rw [abs_of_pos h0]; exact h1)
    have b := equal_step hM hp hn G hG X (-t) (by rw [abs_neg, abs_of_pos h0]; exact h1)
    rw [hδ] at a b
    push_cast at b
    rcases abs_cases (equalErr G p X) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [hE, h] <;> nlinarith
  rcases hδ0.eq_or_lt with h0 | h0
  · rw [← h0, Real.sqrt_zero, mul_zero, zero_mul]
    by_contra hc
    push Not at hc
    have hC : 0 < (11 + 15 * p) * (n : ℝ) ^ 4 := by positivity
    obtain ⟨t, ht0, ht1⟩ := exists_rat_btwn (show (0 : ℝ) < min 1 (24 * E / ((11 + 15 * p) * (n : ℝ) ^ 4)) from lt_min one_pos (by positivity))
    have ht0' : 0 < t := by exact_mod_cast ht0
    have h := hstep t ht0' (by exact_mod_cast (ht1.trans_le (min_le_left _ _)).le)
    have h2 := ht1.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hC] at h2
    rw [← h0] at h
    have h3 := mul_lt_mul_of_pos_left h2 ht0
    nlinarith
  · have hr : 0 < √δ := Real.sqrt_pos.2 h0
    have hr2 : √δ * √δ = δ := Real.mul_self_sqrt hδ0
    have hr1 : √δ ≤ 1 / 2 := by
      rw [show (1 / 2 : ℝ) = √(1 / 4) by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hδ1
    obtain ⟨t, ht0, ht1⟩ := exists_rat_btwn (show √δ < 2 * √δ by linarith)
    have htp : (0 : ℝ) < t := hr.trans ht0
    have h := hstep t (by exact_mod_cast htp) (by exact_mod_cast (show (t : ℝ) ≤ 1 by linarith))
    have h1 : δ ≤ t * √δ := by nlinarith
    have h2 : (t : ℝ) ^ 2 ≤ t * (2 * √δ) := by nlinarith
    have h3 : 24 * ((t : ℝ) * E) ≤ t * ((23 + 30 * p) * √δ * (n : ℝ) ^ 4) := by
      have a1 := mul_le_mul_of_nonneg_right h1 hn4.le
      have a2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (11 + 15 * p) * (n : ℝ) ^ 4 by positivity)
      nlinarith
    have h4 : 24 * E ≤ (23 + 30 * p) * √δ * (n : ℝ) ^ 4 := le_of_mul_le_mul_left (by linarith) htp
    have h5 : 0 ≤ √δ * (n : ℝ) ^ 4 := by positivity
    nlinarith

/-! ## The supremum -/

theorem exists_blow {n : ℕ} (hn : 1 ≤ n) (G : KGraph 5 (Fin n)) (hG : G.IndepNbhds) {p : ℝ} (hp : 0 < p) (m : ℕ) (hm : 1 ≤ m) :
    ∃ G' : KGraph 5 (Fin (n * m)), G'.IndepNbhds ∧ Sn G' p = (m : ℝ) ^ 4 * Sn G p := by
  have hcard : Fintype.card (Fin n × Fin m) = n * m := by simp
  refine ⟨(G.pull (Prod.fst : Fin n × Fin m → Fin n)).pull (Fintype.equivFinOfCardEq hcard).symm, pull_indep (pull_indep hG _) _, ?_⟩
  have hnm : 1 ≤ n * m := Nat.mul_pos hn hm
  have h := S_blow G (by norm_num) hp m
  rw [← S_pull_equiv _ (Fintype.equivFinOfCardEq hcard).symm, ← Sn_mul hnm, ← Sn_mul hn, show ((5 : ℕ) : ℝ) - 1 + p = 4 + p by norm_num,
    rpow_four_add hm] at h
  push_cast at h
  rw [Real.mul_rpow (by positivity) (by positivity)] at h
  have hP : (0 : ℝ) < (n : ℝ) ^ p * (m : ℝ) ^ p := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  refine mul_right_cancel₀ hP.ne' (h.trans ?_)
  ring

theorem exists_sup {p : ℝ} (hp : 1 ≤ p) : ∃ M : ℝ, BoundM M p ∧ ∀ δ : ℝ, 0 < δ → ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∃ G : KGraph 5 (Fin n₁), G.IndepNbhds ∧
    (M - δ) * (n₁ : ℝ) ^ 4 ≤ 24 * Sn G p := by
  set s : Set ℝ := {x | ∃ n : ℕ, 1 ≤ n ∧ ∃ G : KGraph 5 (Fin n), G.IndepNbhds ∧ x = 24 * Sn G p / (n : ℝ) ^ 4} with hs
  have hne : s.Nonempty := ⟨_, 1, le_rfl, odd 5 ∅, odd_indep 5 ∅, rfl⟩
  have hbd : BddAbove s := by
    refine ⟨1, ?_⟩
    rintro x ⟨n, hn, G, -, rfl⟩
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_one (by positivity)]
    linarith [Sn_le hn G hp]
  refine ⟨sSup s, ?_, ?_⟩
  · intro n G hG
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      have : G.S p = 0 := by
        unfold KGraph.S
        refine sum_eq_zero fun T hT => ?_
        have := (mem_powersetCard.1 hT).2
        rw [Subsingleton.elim T ∅] at this
        simp at this
      rw [this, Nat.cast_zero, Real.zero_rpow (by linarith)]
      simp
    · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have h := le_csSup hbd (show 24 * Sn G p / (n : ℝ) ^ 4 ∈ s from ⟨n, hn, G, hG, rfl⟩)
      rw [← S_div hn, div_le_iff₀ (by positivity)] at h
      exact h
  · intro δ hδ
    obtain ⟨x, ⟨n, hn, G, hG, rfl⟩, hx⟩ := exists_lt_of_lt_csSup hne (show sSup s - δ < sSup s by linarith)
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨n, hn, G, hG, ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hx
    exact hx.le

/-- A bound with error terms for 5-graphs with nearly equal contributions gives the bound without error terms for all 5-graphs. -/
theorem boundM_of {L p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C) (n₀ : ℕ)
    (h : ∀ n ≥ n₀, 1 ≤ n → ∀ G : KGraph 5 (Fin n), G.IndepNbhds → ∀ e : ℝ, 0 ≤ e → (∀ X, |equalErr G p X| ≤ e * (n : ℝ) ^ 4) →
      24 * Sn G p ≤ (L + C * (e + 1 / n)) * (n : ℝ) ^ 4) : BoundM L p := by
  obtain ⟨M, hM, hsup⟩ := exists_sup hp
  suffices hML : M ≤ L by
    intro n G hG
    exact (hM n G hG).trans (mul_le_mul_of_nonneg_right hML (by positivity))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hK : 0 < 1 + C * (2 + 2 * p) := by positivity
  obtain ⟨r, hr⟩ : ∃ r, r = min (1 / 2) (ε / (1 + C * (2 + 2 * p))) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact lt_min (by norm_num) (by positivity)
  have hr1 : r ≤ 1 / 2 := by rw [hr]; exact min_le_left _ _
  have hr2 : r * (1 + C * (2 + 2 * p)) ≤ ε := by
    rw [← le_div_iff₀ hK, hr]; exact min_le_right _ _
  obtain ⟨n₁, hn₁, G₁, hG₁, hv⟩ := hsup (r ^ 2) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_ge (max (n₀ : ℝ) (1 / r))
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < m := (by positivity : (0 : ℝ) < 1 / r).trans_le ((le_max_right _ _).trans hm)
    exact_mod_cast this
  obtain ⟨G, hG, hS⟩ := exists_blow hn₁ G₁ hG₁ (show 0 < p by linarith) m hm1
  have hN : 1 ≤ n₁ * m := Nat.mul_pos hn₁ hm1
  have hmN : m ≤ n₁ * m := Nat.le_mul_of_pos_left _ hn₁
  have hNR : (0 : ℝ) < ((n₁ * m : ℕ) : ℝ) := by exact_mod_cast hN
  have hN4 : (0 : ℝ) < ((n₁ * m : ℕ) : ℝ) ^ 4 := by positivity
  have hn₀ : n₀ ≤ n₁ * m := by
    have : (n₀ : ℝ) ≤ m := (le_max_left _ _).trans hm
    exact (by exact_mod_cast this : n₀ ≤ m).trans hmN
  have hinv : 1 / ((n₁ * m : ℕ) : ℝ) ≤ r := by
    rw [div_le_comm₀ hNR hr0]
    exact ((le_max_right _ _).trans hm).trans (by exact_mod_cast hmN)
  have hv2 : (M - r ^ 2) * ((n₁ * m : ℕ) : ℝ) ^ 4 ≤ 24 * Sn G p := by
    rw [hS]
    push_cast
    have := mul_le_mul_of_nonneg_left hv (show (0 : ℝ) ≤ (m : ℝ) ^ 4 by positivity)
    linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, M * ((n₁ * m : ℕ) : ℝ) ^ 4 - 24 * Sn G p = δ * ((n₁ * m : ℕ) : ℝ) ^ 4 :=
    ⟨(M * ((n₁ * m : ℕ) : ℝ) ^ 4 - 24 * Sn G p) / ((n₁ * m : ℕ) : ℝ) ^ 4, by field_simp⟩
  have hδr : δ ≤ r ^ 2 := le_of_mul_le_mul_right (by linarith) hN4
  have hδ4 : δ ≤ 1 / 4 := hδr.trans (by nlinarith)
  have hsq : √δ ≤ r := by
    rw [← Real.sqrt_sq hr0.le]; exact Real.sqrt_le_sqrt hδr
  have hfin := h _ hn₀ hN G hG ((1 + 2 * p) * √δ) (by positivity) (fun X => (equal_gen hM hp hN G hG hδ hδ4 X).2)
  have h1 := le_of_mul_le_mul_right (hv2.trans hfin) hN4
  have h2 : C * ((1 + 2 * p) * √δ + 1 / ((n₁ * m : ℕ) : ℝ)) ≤ C * ((1 + 2 * p) * r + r) :=
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsq (by linarith)) hinv) hC
  nlinarith

/-- Nearly equal contributions in nearly extremal 5-graphs. -/
theorem equalNear : EqualNear := by
  intro P hP
  refine ⟨1 + 2 * P, by positivity, fun p hp hpP hF n hn G hG δ hδ hδ1 X => ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [S_div hn] at hδ
  have h := (equal_gen (boundM_iff.2 hF) hp hn G hG (δ := δ) (by rw [← hδ]; field_simp) hδ1 X).2
  refine h.trans ?_
  have h0 : 0 ≤ √δ * (n : ℝ) ^ 4 := by positivity
  nlinarith

end PowersFive
