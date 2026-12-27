import Powers.Steps
import Powers.Stable.Weight

/-!
# Equal contributions of the vertices in nearly extremal 4-graphs

`BoundM M p` says that `6 S_p ≤ M n ^ (3 + p)` for all 4-graphs with independent neighbourhoods. If it holds, then in a 4-graph whose value is
`M - δ` the vertices contribute almost equally. The proof changes the weights of the vertices (blow-ups with two multiplicities).
-/

namespace Powers

open Finset

/-- `6 S_p ≤ M n ^ (3 + p)` for all 4-graphs with independent neighbourhoods. -/
def BoundM (M p : ℝ) : Prop := ∀ (n : ℕ) (G : KGraph 4 (Fin n)), G.IndepNbhds → 6 * G.S p ≤ M * (n : ℝ) ^ (3 + p)

theorem BoundM.fintype {M p : ℝ} (h : BoundM M p) {W : Type*} [Fintype W] [DecidableEq W] (G : KGraph 4 W) (hG : G.IndepNbhds) :
    6 * G.S p ≤ M * (Fintype.card W : ℝ) ^ (3 + p) := by
  rw [← S_pull_equiv G (Fintype.equivFin W).symm]
  exact h _ _ (pull_indep hG _)

theorem boundM_iff {p : ℝ} : BoundM (6 * lam 4 p) p ↔ FourBoundAt p := by
  constructor
  · intro h n G hG
    have := h n G hG
    linarith
  · intro h n G hG
    have := h n G hG
    linarith

/-- The inequality for one triple. -/
theorem term_ge {p t s σ : ℝ} (hp : 1 ≤ p) (ht : |t| ≤ 1) (hs : 0 ≤ s) (hσ : |σ| ≤ s) {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    s ^ p + t * (s ^ p * (x + y + z) + p * s ^ (p - 1) * σ) - (4 + 7 * p) * t ^ 2 * s ^ p ≤
      (1 + t * x) * (1 + t * y) * (1 + t * z) * (s + t * σ) ^ p := by
  rcases hs.eq_or_lt with h0 | h0
  · have hσ0 : σ = 0 := by
      rw [← h0] at hσ
      exact abs_eq_zero.1 (le_antisymm hσ (abs_nonneg _))
    rw [← h0, hσ0, Real.zero_rpow (by linarith)]
    simp [Real.zero_rpow (show p ≠ 0 by linarith)]
  · obtain ⟨r, hr⟩ : ∃ r, r = σ / s := ⟨_, rfl⟩
    have hσr : σ = r * s := by rw [hr]; field_simp
    have hr1 : |r| ≤ 1 := by rw [hr, abs_div, abs_of_pos h0, div_le_one h0]; exact hσ
    have hprod : ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 → |u * v| ≤ 1 := by
      intro u v hu hv
      rw [abs_mul]
      exact (mul_le_mul hu hv (abs_nonneg _) zero_le_one).trans (one_mul _).le
    have h1 : ∀ u : ℝ, |u| ≤ 1 → 0 ≤ 1 + t * u := by
      intro u hu
      have := (abs_le.1 (hprod t u ht hu)).1
      linarith
    have hs1 : s ^ (p - 1) * s = s ^ p := by
      rw [← Real.rpow_add_one h0.ne']; congr 1; ring
    have hB : 1 + p * (t * r) ≤ (1 + t * r) ^ p := one_add_mul_self_le_rpow_one_add (by linarith [h1 r hr1]) hp
    have e1 : (s + t * σ) ^ p = s ^ p * (1 + t * r) ^ p := by
      rw [← Real.mul_rpow hs (h1 r hr1)]; congr 1; rw [hσr]; ring
    have e2 : p * s ^ (p - 1) * σ = s ^ p * (p * r) := by rw [hσr, ← hs1]; ring
    rw [e1, e2]
    have hsp : 0 ≤ s ^ p := Real.rpow_nonneg hs _
    have hQ : 0 ≤ (1 + t * x) * (1 + t * y) * (1 + t * z) := mul_nonneg (mul_nonneg (h1 _ hx) (h1 _ hy)) (h1 _ hz)
    have key : 1 + t * (x + y + z + p * r) - (4 + 7 * p) * t ^ 2 ≤ (1 + t * x) * (1 + t * y) * (1 + t * z) * (1 + p * (t * r)) := by
      have b1 := (abs_le.1 (hprod x y hx hy)).1
      have b2 := (abs_le.1 (hprod x z hx hz)).1
      have b3 := (abs_le.1 (hprod y z hy hz)).1
      have b4 := (abs_le.1 (hprod t _ ht (hprod _ _ (hprod x y hx hy) hz))).1
      have b5 := (abs_le.1 (hprod x r hx hr1)).1
      have b6 := (abs_le.1 (hprod y r hy hr1)).1
      have b7 := (abs_le.1 (hprod z r hz hr1)).1
      have b8 := (abs_le.1 (hprod t _ ht (hprod _ _ (hprod x y hx hy) hr1))).1
      have b9 := (abs_le.1 (hprod t _ ht (hprod _ _ (hprod x z hx hz) hr1))).1
      have b10 := (abs_le.1 (hprod t _ ht (hprod _ _ (hprod y z hy hz) hr1))).1
      have b11 := (abs_le.1 (hprod _ _ (hprod t t ht ht) (hprod _ _ (hprod _ _ (hprod x y hx hy) hz) hr1))).1
      have e : (1 + t * x) * (1 + t * y) * (1 + t * z) * (1 + p * (t * r)) - (1 + t * (x + y + z + p * r) - (4 + 7 * p) * t ^ 2) =
          t ^ 2 * ((x * y + 1) + (x * z + 1) + (y * z + 1) + (t * (x * y * z) + 1) + p * ((x * r + 1) + (y * r + 1) + (z * r + 1) +
            (t * (x * y * r) + 1) + (t * (x * z * r) + 1) + (t * (y * z * r) + 1) + (t * t * (x * y * z * r) + 1))) := by ring
      have : 0 ≤ (1 + t * x) * (1 + t * y) * (1 + t * z) * (1 + p * (t * r)) - (1 + t * (x + y + z + p * r) - (4 + 7 * p) * t ^ 2) := by
        rw [e]
        refine mul_nonneg (sq_nonneg _) (add_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
      linarith
    calc _ = s ^ p * (1 + t * (x + y + z + p * r) - (4 + 7 * p) * t ^ 2) := by ring
      _ ≤ s ^ p * ((1 + t * x) * (1 + t * y) * (1 + t * z) * (1 + p * (t * r))) := mul_le_mul_of_nonneg_left key hsp
      _ ≤ s ^ p * ((1 + t * x) * (1 + t * y) * (1 + t * z) * (1 + t * r) ^ p) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hQ) hsp
      _ = _ := by ring

/-! ## Blow-ups with multiplicities -/

theorem weighted {M p : ℝ} (hM : BoundM M p) (hp : 1 ≤ p) {n : ℕ} (G : KGraph 4 (Fin n)) (hG : G.IndepNbhds) (m : Fin n → ℕ) :
    6 * ∑ T ∈ (univ : Finset (Fin n)).powersetCard 3, (∏ v ∈ T, (m v : ℝ)) * (∑ v ∈ G.nbhd T, (m v : ℝ)) ^ p ≤ M * (∑ v, (m v : ℝ)) ^ (3 + p) := by
  have h := hM.fintype (G.pull (Sigma.fst : (Σ v, Fin (m v)) → Fin n)) (pull_indep hG _)
  rw [S_pull G (by norm_num) _ (by linarith)] at h
  simp only [copies_sigma, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum] at h
  exact h

/-- The deviation of the vertex `v` in the direction of `X`. -/
noncomputable def dev {n : ℕ} (X : Finset (Fin n)) (v : Fin n) : ℝ := (if v ∈ X then 1 else 0) - (X.card : ℝ) / n

theorem abs_dev_le {n : ℕ} (X : Finset (Fin n)) (v : Fin n) : |dev X v| ≤ 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast v.pos
  have h1 : (X.card : ℝ) / n ≤ 1 := by
    rw [div_le_one hn]
    exact_mod_cast (card_le_univ X).trans (Fintype.card_fin n).le
  have h0 : 0 ≤ (X.card : ℝ) / n := by positivity
  unfold dev
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

theorem sum_dev {n : ℕ} (hn : 1 ≤ n) (X : Finset (Fin n)) : ∑ v, dev X v = 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hn
  unfold dev
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
  have : (univ.filter fun v => v ∈ X) = X := by ext; simp
  rw [this]
  field_simp
  ring

theorem weighted_dev {M p : ℝ} (hM : BoundM M p) (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) (G : KGraph 4 (Fin n)) (hG : G.IndepNbhds)
    (X : Finset (Fin n)) (t : ℚ) (ht : |t| ≤ 1) :
    6 * ∑ T ∈ (univ : Finset (Fin n)).powersetCard 3, (∏ v ∈ T, (1 + (t : ℝ) * dev X v)) * (∑ v ∈ G.nbhd T, (1 + (t : ℝ) * dev X v)) ^ p ≤
      M * (n : ℝ) ^ (3 + p) := by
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
  have e2 : ∀ T ∈ (univ : Finset (Fin n)).powersetCard 3, (∏ v ∈ T, (m v : ℝ)) * (∑ v ∈ G.nbhd T, (m v : ℝ)) ^ p =
      ((n * t.den : ℝ)) ^ (3 + p) * ((∏ v ∈ T, (1 + (t : ℝ) * dev X v)) * (∑ v ∈ G.nbhd T, (1 + (t : ℝ) * dev X v)) ^ p) := by
    intro T hT
    have hc3 := (mem_powersetCard.1 hT).2
    have h0 : 0 ≤ ∑ v ∈ G.nbhd T, (1 + (t : ℝ) * dev X v) := by
      refine sum_nonneg fun v _ => ?_
      have := (Nat.cast_nonneg (α := ℝ) (m v))
      rw [hm] at this
      exact nonneg_of_mul_nonneg_right this hc
    simp only [hm]
    rw [prod_mul_distrib, prod_const, hc3, ← mul_sum, Real.mul_rpow hc.le h0, Real.rpow_add hc]
    norm_cast
    ring
  rw [sum_congr rfl e2, ← mul_sum, e1, Real.mul_rpow hc.le hnR.le] at h
  have hP : (0 : ℝ) < (n * t.den : ℝ) ^ (3 + p) := by positivity
  refine le_of_mul_le_mul_left ?_ hP
  linarith

/-! ## Normalised sums -/

/-- `S_p(G) / n ^ p` as a sum. -/
noncomputable def Sn {n : ℕ} (G : KGraph 4 (Fin n)) (p : ℝ) : ℝ := ∑ T ∈ (univ : Finset (Fin n)).powersetCard 3, (((G.nbhd T).card : ℝ) / n) ^ p

theorem Sn_mul {n : ℕ} (hn : 1 ≤ n) (G : KGraph 4 (Fin n)) (p : ℝ) : Sn G p * (n : ℝ) ^ p = G.S p := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold Sn KGraph.S
  rw [sum_mul]
  refine sum_congr rfl fun T _ => ?_
  rw [Real.div_rpow (by positivity) hnR.le, div_mul_cancel₀ _ (by positivity)]

theorem rpow_three_add {n : ℕ} (hn : 1 ≤ n) (p : ℝ) : (n : ℝ) ^ (3 + p) = (n : ℝ) ^ 3 * (n : ℝ) ^ p := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_add hnR]
  norm_cast

theorem six_S_div {n : ℕ} (hn : 1 ≤ n) (G : KGraph 4 (Fin n)) (p : ℝ) : 6 * G.S p / (n : ℝ) ^ (3 + p) = 6 * Sn G p / (n : ℝ) ^ 3 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Sn_mul hn, rpow_three_add hn]
  field_simp

theorem card_triples (n : ℕ) : (((univ : Finset (Fin n)).powersetCard 3).card : ℝ) ≤ (n : ℝ) ^ 3 / 6 := by
  rw [card_powersetCard, card_univ, Fintype.card_fin]
  have := choose_le n 3
  norm_num [Nat.factorial] at this
  exact this

theorem codeg_div_mem {n : ℕ} (hn : 1 ≤ n) (X : Finset (Fin n)) : 0 ≤ (X.card : ℝ) / n ∧ (X.card : ℝ) / n ≤ 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hnR]
  exact_mod_cast (card_le_univ X).trans (Fintype.card_fin n).le

theorem Sn_le {n : ℕ} (hn : 1 ≤ n) (G : KGraph 4 (Fin n)) {p : ℝ} (hp : 1 ≤ p) : Sn G p ≤ (n : ℝ) ^ 3 / 6 := by
  refine le_trans ?_ (card_triples n)
  unfold Sn
  refine (sum_le_card_nsmul _ _ 1 fun T _ => ?_).trans (by simp)
  obtain ⟨h0, h1⟩ := codeg_div_mem hn (G.nbhd T)
  exact Real.rpow_le_one h0 h1 (by linarith)

theorem Sn_nonneg {n : ℕ} (G : KGraph 4 (Fin n)) (p : ℝ) : 0 ≤ Sn G p := sum_nonneg fun _ _ => by positivity

/-! ## Equal contributions -/

/-- The first order condition with an error term, for one step length. -/
theorem equal_step {M p : ℝ} (hM : BoundM M p) (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) (G : KGraph 4 (Fin n)) (hG : G.IndepNbhds)
    (X : Finset (Fin n)) (t : ℚ) (ht : |t| ≤ 1) :
    6 * ((t : ℝ) * equalErr G p X) ≤ M * (n : ℝ) ^ 3 - 6 * Sn G p + (4 + 7 * p) * (t : ℝ) ^ 2 * (n : ℝ) ^ 3 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have htR : |(t : ℝ)| ≤ 1 := by exact_mod_cast ht
  have h := weighted_dev hM hp hn G hG X t ht
  have hterm : ∀ T ∈ (univ : Finset (Fin n)).powersetCard 3,
      (((G.nbhd T).card : ℝ) / n) ^ p + (t : ℝ) * (((T ∩ X).card : ℝ) * (((G.nbhd T).card : ℝ) / n) ^ p +
        p * (((G.nbhd T).card : ℝ) / n) ^ (p - 1) * (((G.nbhd T ∩ X).card : ℝ) / n) -
        (3 + p) * ((X.card : ℝ) / n) * (((G.nbhd T).card : ℝ) / n) ^ p) - (4 + 7 * p) * (t : ℝ) ^ 2 * (((G.nbhd T).card : ℝ) / n) ^ p ≤
      ((∏ v ∈ T, (1 + (t : ℝ) * dev X v)) * (∑ v ∈ G.nbhd T, (1 + (t : ℝ) * dev X v)) ^ p) / (n : ℝ) ^ p := by
    intro T hT
    have hc3 := (mem_powersetCard.1 hT).2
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
    obtain ⟨x, y, z, hxy, hxz, hyz, hTe⟩ := card_eq_three.1 hc3
    have hprod : ∏ v ∈ T, (1 + (t : ℝ) * dev X v) = (1 + t * dev X x) * (1 + t * dev X y) * (1 + t * dev X z) := by
      rw [hTe, prod_insert (by simp [hxy, hxz]), prod_insert (by simp [hyz]), prod_singleton]; ring
    have hsum3 : dev X x + dev X y + dev X z = ((T ∩ X).card : ℝ) - 3 * ((X.card : ℝ) / n) := by
      have := hsumind T
      rw [hc3] at this
      rw [← Nat.cast_ofNat (R := ℝ) (n := 3), ← this, hTe, sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]), sum_singleton]; ring
    have key := term_ge hp htR hs0 hσs (abs_dev_le X x) (abs_dev_le X y) (abs_dev_le X z)
    rw [hsum, hprod, Real.mul_rpow hnR.le h0]
    have e : (1 + (t : ℝ) * dev X x) * (1 + t * dev X y) * (1 + t * dev X z) * ((n : ℝ) ^ p * (s + t * σ) ^ p) / (n : ℝ) ^ p =
        (1 + (t : ℝ) * dev X x) * (1 + t * dev X y) * (1 + t * dev X z) * (s + t * σ) ^ p := by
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
  change Sn G p + (t : ℝ) * equalErr G p X - (4 + 7 * p) * (t : ℝ) ^ 2 * Sn G p ≤ _ at hsum
  rw [le_div_iff₀ (by positivity)] at hsum
  rw [rpow_three_add hn] at h
  have h2 : 6 * (Sn G p + (t : ℝ) * equalErr G p X - (4 + 7 * p) * (t : ℝ) ^ 2 * Sn G p) * (n : ℝ) ^ p ≤ M * (n : ℝ) ^ 3 * (n : ℝ) ^ p := by linarith
  have h3 := le_of_mul_le_mul_right h2 (by positivity)
  have h4 : (4 + 7 * p) * (t : ℝ) ^ 2 * Sn G p ≤ (4 + 7 * p) * (t : ℝ) ^ 2 * ((n : ℝ) ^ 3 / 6) :=
    mul_le_mul_of_nonneg_left (Sn_le hn G hp) (mul_nonneg (by linarith) (sq_nonneg _))
  linarith

theorem equal_gen {M p : ℝ} (hM : BoundM M p) (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) (G : KGraph 4 (Fin n)) (hG : G.IndepNbhds) {δ : ℝ}
    (hδ : M * (n : ℝ) ^ 3 - 6 * Sn G p = δ * (n : ℝ) ^ 3) (hδ1 : δ ≤ 1 / 4) (X : Finset (Fin n)) :
    0 ≤ δ ∧ |equalErr G p X| ≤ (2 + 3 * p) * √δ * (n : ℝ) ^ 3 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  have hδ0 : 0 ≤ δ := by
    have h := equal_step hM hp hn G hG X 0 (by simp)
    simp only [Rat.cast_zero, zero_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
    rw [hδ] at h
    exact nonneg_of_mul_nonneg_left h hn3
  refine ⟨hδ0, ?_⟩
  set E := |equalErr G p X| with hE
  have hE0 : 0 ≤ E := abs_nonneg _
  have hstep : ∀ t : ℚ, 0 < t → t ≤ 1 → 6 * ((t : ℝ) * E) ≤ δ * (n : ℝ) ^ 3 + (4 + 7 * p) * (t : ℝ) ^ 2 * (n : ℝ) ^ 3 := by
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
    have hC : 0 < (4 + 7 * p) * (n : ℝ) ^ 3 := by positivity
    obtain ⟨t, ht0, ht1⟩ := exists_rat_btwn (show (0 : ℝ) < min 1 (6 * E / ((4 + 7 * p) * (n : ℝ) ^ 3)) from lt_min one_pos (by positivity))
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
    have h3 : 6 * ((t : ℝ) * E) ≤ t * ((9 + 14 * p) * √δ * (n : ℝ) ^ 3) := by
      have a1 := mul_le_mul_of_nonneg_right h1 hn3.le
      have a2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (4 + 7 * p) * (n : ℝ) ^ 3 by positivity)
      nlinarith
    have h4 : 6 * E ≤ (9 + 14 * p) * √δ * (n : ℝ) ^ 3 := le_of_mul_le_mul_left (by linarith) htp
    have h5 : 0 ≤ √δ * (n : ℝ) ^ 3 := by positivity
    nlinarith

/-! ## The supremum -/

theorem exists_blow {n : ℕ} (hn : 1 ≤ n) (G : KGraph 4 (Fin n)) (hG : G.IndepNbhds) {p : ℝ} (hp : 0 < p) (m : ℕ) (hm : 1 ≤ m) :
    ∃ G' : KGraph 4 (Fin (n * m)), G'.IndepNbhds ∧ Sn G' p = (m : ℝ) ^ 3 * Sn G p := by
  have hcard : Fintype.card (Fin n × Fin m) = n * m := by simp
  refine ⟨(G.pull (Prod.fst : Fin n × Fin m → Fin n)).pull (Fintype.equivFinOfCardEq hcard).symm, pull_indep (pull_indep hG _) _, ?_⟩
  have hnm : 1 ≤ n * m := Nat.mul_pos hn hm
  have h := S_blow G (by norm_num) hp m
  rw [← S_pull_equiv _ (Fintype.equivFinOfCardEq hcard).symm, ← Sn_mul hnm, ← Sn_mul hn, show ((4 : ℕ) : ℝ) - 1 + p = 3 + p by norm_num,
    rpow_three_add hm] at h
  push_cast at h
  rw [Real.mul_rpow (by positivity) (by positivity)] at h
  have hP : (0 : ℝ) < (n : ℝ) ^ p * (m : ℝ) ^ p := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  refine mul_right_cancel₀ hP.ne' (h.trans ?_)
  ring

theorem exists_sup {p : ℝ} (hp : 1 ≤ p) : ∃ M : ℝ, BoundM M p ∧ ∀ δ : ℝ, 0 < δ → ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∃ G : KGraph 4 (Fin n₁), G.IndepNbhds ∧
    (M - δ) * (n₁ : ℝ) ^ 3 ≤ 6 * Sn G p := by
  set s : Set ℝ := {x | ∃ n : ℕ, 1 ≤ n ∧ ∃ G : KGraph 4 (Fin n), G.IndepNbhds ∧ x = 6 * Sn G p / (n : ℝ) ^ 3} with hs
  have hne : s.Nonempty := ⟨_, 1, le_rfl, odd 4 ∅, odd_indep 4 ∅, rfl⟩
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
      have h := le_csSup hbd (show 6 * Sn G p / (n : ℝ) ^ 3 ∈ s from ⟨n, hn, G, hG, rfl⟩)
      rw [← six_S_div hn, div_le_iff₀ (by positivity)] at h
      exact h
  · intro δ hδ
    obtain ⟨x, ⟨n, hn, G, hG, rfl⟩, hx⟩ := exists_lt_of_lt_csSup hne (show sSup s - δ < sSup s by linarith)
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨n, hn, G, hG, ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hx
    exact hx.le

/-- A bound with error terms for 4-graphs with nearly equal contributions gives the bound without error terms for all 4-graphs. -/
theorem boundM_of {L p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C) (n₀ : ℕ)
    (h : ∀ n ≥ n₀, 1 ≤ n → ∀ G : KGraph 4 (Fin n), G.IndepNbhds → ∀ e : ℝ, 0 ≤ e → (∀ X, |equalErr G p X| ≤ e * (n : ℝ) ^ 3) →
      6 * Sn G p ≤ (L + C * (e + 1 / n)) * (n : ℝ) ^ 3) : BoundM L p := by
  obtain ⟨M, hM, hsup⟩ := exists_sup hp
  suffices hML : M ≤ L by
    intro n G hG
    exact (hM n G hG).trans (mul_le_mul_of_nonneg_right hML (by positivity))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hK : 0 < 1 + C * (3 + 3 * p) := by positivity
  obtain ⟨r, hr⟩ : ∃ r, r = min (1 / 2) (ε / (1 + C * (3 + 3 * p))) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact lt_min (by norm_num) (by positivity)
  have hr1 : r ≤ 1 / 2 := by rw [hr]; exact min_le_left _ _
  have hr2 : r * (1 + C * (3 + 3 * p)) ≤ ε := by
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
  have hN3 : (0 : ℝ) < ((n₁ * m : ℕ) : ℝ) ^ 3 := by positivity
  have hn₀ : n₀ ≤ n₁ * m := by
    have : (n₀ : ℝ) ≤ m := (le_max_left _ _).trans hm
    exact (by exact_mod_cast this : n₀ ≤ m).trans hmN
  have hinv : 1 / ((n₁ * m : ℕ) : ℝ) ≤ r := by
    rw [div_le_comm₀ hNR hr0]
    exact ((le_max_right _ _).trans hm).trans (by exact_mod_cast hmN)
  have hv2 : (M - r ^ 2) * ((n₁ * m : ℕ) : ℝ) ^ 3 ≤ 6 * Sn G p := by
    rw [hS]
    push_cast
    have := mul_le_mul_of_nonneg_left hv (show (0 : ℝ) ≤ (m : ℝ) ^ 3 by positivity)
    linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, M * ((n₁ * m : ℕ) : ℝ) ^ 3 - 6 * Sn G p = δ * ((n₁ * m : ℕ) : ℝ) ^ 3 :=
    ⟨(M * ((n₁ * m : ℕ) : ℝ) ^ 3 - 6 * Sn G p) / ((n₁ * m : ℕ) : ℝ) ^ 3, by field_simp⟩
  have hδr : δ ≤ r ^ 2 := le_of_mul_le_mul_right (by linarith) hN3
  have hδ4 : δ ≤ 1 / 4 := hδr.trans (by nlinarith)
  have hsq : √δ ≤ r := by
    rw [← Real.sqrt_sq hr0.le]; exact Real.sqrt_le_sqrt hδr
  have hfin := h _ hn₀ hN G hG ((2 + 3 * p) * √δ) (by positivity) (fun X => (equal_gen hM hp hN G hG hδ hδ4 X).2)
  have h1 := le_of_mul_le_mul_right (hv2.trans hfin) hN3
  have h2 : C * ((2 + 3 * p) * √δ + 1 / ((n₁ * m : ℕ) : ℝ)) ≤ C * ((2 + 3 * p) * r + r) :=
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsq (by linarith)) hinv) hC
  nlinarith

end Powers
