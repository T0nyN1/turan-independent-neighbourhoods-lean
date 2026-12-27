import Powers.Threshold.Construct

/-!
# The limit of the construction, and what it says when odd k-graphs are asymptotically optimal
-/

namespace Powers

open Finset Filter Topology

set_option linter.unusedSectionVars false

variable {k h : ℕ} [NeZero h]

/-- Colourings of `Fin n` with prescribed limits of the proportions of the colour classes. -/
theorem exists_col (w : ZMod h → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ∃ c : ∀ n : ℕ, Fin n → ZMod h, ∀ i, Tendsto (fun n : ℕ => (cnt (c n) i : ℝ) / n) atTop (𝓝 (w i)) := by
  classical
  let a : ℕ → ZMod h → ℕ := fun n i => ⌊w i * n⌋₊ + if i = 0 then n - ∑ j, ⌊w j * n⌋₊ else 0
  have hle : ∀ n : ℕ, ∑ j, ⌊w j * n⌋₊ ≤ n := by
    intro n
    have : ((∑ j, ⌊w j * n⌋₊ : ℕ) : ℝ) ≤ n := by
      rw [Nat.cast_sum]
      calc ∑ j, ((⌊w j * n⌋₊ : ℕ) : ℝ) ≤ ∑ j, w j * n := sum_le_sum fun j _ => Nat.floor_le (mul_nonneg (hw0 j) (Nat.cast_nonneg _))
        _ = n := by rw [← sum_mul, hw1, one_mul]
    exact_mod_cast this
  have ha : ∀ n, ∑ i, a n i = n := by
    intro n
    have := hle n
    simp only [a, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    omega
  have hc : ∀ n, ∃ c : Fin n → ZMod h, ∀ i, cnt c i = a n i := by
    intro n
    have h1 : Fintype.card (Fin n) = Fintype.card (Σ i : ZMod h, Fin (a n i)) := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      exact (ha n).symm
    let e := Fintype.equivOfCardEq h1
    refine ⟨fun v => (e v).1, fun i => ?_⟩
    unfold cnt
    have h2 : (univ.filter fun v => (e v).1 = i).card = ((univ : Finset (Σ i : ZMod h, Fin (a n i))).filter fun s => s.1 = i).card := by
      refine card_bij (fun v _ => e v) ?_ ?_ ?_
      · intro v hv; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2⟩
      · intro v _ v' _ hvv; exact e.injective hvv
      · intro s hs
        exact ⟨e.symm s, mem_filter.2 ⟨mem_univ _, by rw [e.apply_symm_apply]; exact (mem_filter.1 hs).2⟩, e.apply_symm_apply _⟩
    rw [h2]
    have h3 : ((univ : Finset (Σ i : ZMod h, Fin (a n i))).filter fun s => s.1 = i) = (univ : Finset (Fin (a n i))).map (Function.Embedding.sigmaMk i) := by
      ext ⟨j, x⟩
      simp only [mem_filter, mem_univ, true_and, Finset.mem_map, Function.Embedding.sigmaMk_apply]
      constructor
      · rintro rfl; exact ⟨x, rfl⟩
      · rintro ⟨y, hy⟩; exact (congrArg Sigma.fst hy).symm
    rw [h3, card_map, card_univ, Fintype.card_fin]
  choose c hc using hc
  refine ⟨c, fun i => ?_⟩
  have h1 : ∀ j, Tendsto (fun n : ℕ => ((⌊w j * n⌋₊ : ℕ) : ℝ) / n) atTop (𝓝 (w j)) := fun j =>
    (tendsto_nat_floor_mul_div_atTop (hw0 j)).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (1 : ℝ) - ∑ j, ((⌊w j * n⌋₊ : ℕ) : ℝ) / n) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_finsetSum univ fun j _ => h1 j)
    rwa [hw1, sub_self] at this
  have h3 : Tendsto (fun n : ℕ => ((⌊w i * n⌋₊ : ℕ) : ℝ) / n + if i = 0 then (1 : ℝ) - ∑ j, ((⌊w j * n⌋₊ : ℕ) : ℝ) / n else 0) atTop (𝓝 (w i)) := by
    by_cases hi : i = 0
    · simp only [hi, ite_true]
      simpa using (h1 0).add h2
    · simpa [hi] using h1 i
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [hc]
  simp only [a, Nat.cast_add, add_div]
  congr 1
  split_ifs
  · rw [Nat.cast_sub (hle n), sub_div, div_self hn', Nat.cast_sum, sum_div]
  · simp

theorem tup_mul (r : ℕ) (d : ZMod h → ℝ) (I : Finset (ZMod h)) (t : ℝ) : tup r (fun i => t * d i) I = t ^ r * tup r d I := by
  unfold tup
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  split_ifs
  · rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  · simp

theorem tup_tendsto (r : ℕ) {d : ℕ → ZMod h → ℝ} {w : ZMod h → ℝ} (I : Finset (ZMod h)) (hd : ∀ i, Tendsto (fun n => d n i) atTop (𝓝 (w i))) :
    Tendsto (fun n => tup r (d n) I) atTop (𝓝 (tup r w I)) := by
  unfold tup
  refine tendsto_finsetSum _ fun y _ => ?_
  split_ifs
  · exact tendsto_finsetProd _ fun j _ => hd _
  · exact tendsto_const_nhds

/-- If odd `k`-graphs are asymptotically optimal, then the average over `r` of the constructions with the proportions `w` is not better. -/
theorem ao_bound (hk : 3 ≤ k) {p : ℝ} (hp : 1 ≤ p) (hAO : AsympOptimal k p) (w : ZMod h → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    (∑ i, (1 - w i) ^ p) * tup (k - 1) w univ + ∑ m, ((h : ℝ) - 1) * w m ^ p * tup (k - 1) w (univ.erase m) ≤
      h * (((k - 1).factorial : ℝ) * lam k p) := by
  have hp0 : 0 ≤ p := by linarith
  have hh : (0 : ℝ) < h := by exact_mod_cast NeZero.pos h
  have hf : (0 : ℝ) < (k - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨c, hc⟩ := exists_col w hw0 hw1
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n₀, hn₀⟩ := (asympOptimal_iff hk hp).1 hAO (ε / (h * (k - 1).factorial)) (by positivity)
  let err : ℕ → ℝ := fun n => 1 - (((n + 1 - (k - 1) : ℕ) : ℝ) / n) ^ (k - 1)
  have herr : Tendsto err atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n + 1 - (k - 1) : ℕ) : ℝ) / n) atTop (𝓝 1) := by
      have h2 : Tendsto (fun n : ℕ => (1 : ℝ) - (k - 2 : ℕ) / n) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat ((k - 2 : ℕ) : ℝ))
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop k] with n hn
      have hn' : (n : ℝ) ≠ 0 := by
        have : 0 < n := by omega
        positivity
      have h3 : n + 1 - (k - 1) = n - (k - 2) := by omega
      rw [h3, Nat.cast_sub (show k - 2 ≤ n by omega), sub_div, div_self hn']
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub (h1.pow (k - 1))
    simpa using this
  have hlim : Tendsto (fun n : ℕ => (∑ i, (max 0 (1 - (cnt (c n) i : ℝ) / n - (k : ℝ) / n)) ^ p) *
      (tup (k - 1) (fun i => (cnt (c n) i : ℝ) / n) univ - err n) +
      ∑ m, ((h : ℝ) - 1) * ((cnt (c n) m : ℝ) / n) ^ p * (tup (k - 1) (fun i => (cnt (c n) i : ℝ) / n) (univ.erase m) - err n)) atTop
      (𝓝 ((∑ i, (max 0 (1 - w i - 0)) ^ p) * (tup (k - 1) w univ - 0) +
        ∑ m, ((h : ℝ) - 1) * w m ^ p * (tup (k - 1) w (univ.erase m) - 0))) := by
    refine Tendsto.add (Tendsto.mul (tendsto_finsetSum _ fun i _ => ?_) ((tup_tendsto _ _ hc).sub herr))
      (tendsto_finsetSum _ fun m _ => Tendsto.mul (Tendsto.mul tendsto_const_nhds ?_) ((tup_tendsto _ _ hc).sub herr))
    · refine Tendsto.rpow_const (tendsto_const_nhds.max ((tendsto_const_nhds.sub (hc i)).sub (tendsto_const_div_atTop_nhds_zero_nat _))) (Or.inr hp0)
    · exact (hc m).rpow_const (Or.inr hp0)
  have hw2 : ∀ i, max 0 (1 - w i) = 1 - w i := by
    intro i
    refine max_eq_right ?_
    have := single_le_sum (fun j _ => hw0 j) (mem_univ i)
    rw [hw1] at this
    linarith
  simp only [sub_zero, hw2] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop n₀, eventually_gt_atTop 0] with n hn hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1 := sum_S_ge (V := Fin n) (k := k) (by omega) hp0 (c n)
  rw [Fintype.card_fin] at h1
  have h2 : ∑ r, (KR k (c n) r).S p ≤ h * ((lam k p + ε / (h * (k - 1).factorial)) * (n : ℝ) ^ ((k : ℝ) - 1 + p)) := by
    calc _ ≤ ∑ _r : ZMod h, (lam k p + ε / (h * (k - 1).factorial)) * (n : ℝ) ^ ((k : ℝ) - 1 + p) :=
        sum_le_sum fun r _ => hn₀ n hn _ (KR_indep _ _)
      _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have h3 : (n : ℝ) ^ ((k : ℝ) - 1 + p) = (n : ℝ) ^ (k - 1) * (n : ℝ) ^ p := by
    rw [Real.rpow_add hnpos, ← Real.rpow_natCast, Nat.cast_sub (by omega), Nat.cast_one]
  have hA : ∀ i, (max 0 ((n : ℝ) - cnt (c n) i - k)) ^ p = (n : ℝ) ^ p * (max 0 (1 - (cnt (c n) i : ℝ) / n - (k : ℝ) / n)) ^ p := by
    intro i
    rw [← Real.mul_rpow hnpos.le (le_max_left _ _), mul_max_of_nonneg _ _ hnpos.le]
    congr 2
    · ring
    · field_simp
  have hB : ∀ m, (cnt (c n) m : ℝ) ^ p = (n : ℝ) ^ p * ((cnt (c n) m : ℝ) / n) ^ p := by
    intro m
    rw [← Real.mul_rpow hnpos.le (by positivity)]
    congr 1
    field_simp
  have hC : ∀ I, tup (k - 1) (fun i => (cnt (c n) i : ℝ)) I = (n : ℝ) ^ (k - 1) * tup (k - 1) (fun i => (cnt (c n) i : ℝ) / n) I := by
    intro I
    rw [← tup_mul]
    congr 1
    funext i
    field_simp
  have hD : (n : ℝ) ^ (k - 1) - ((n + 1 - (k - 1) : ℕ) : ℝ) ^ (k - 1) = (n : ℝ) ^ (k - 1) * err n := by
    simp only [err]
    rw [mul_sub, mul_one, ← mul_pow]
    congr 2
    field_simp
  have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 hf.le)
  simp only [hA, hB, hC, hD, h3] at h4
  have hN : (0 : ℝ) < (n : ℝ) ^ (k - 1) * (n : ℝ) ^ p := by positivity
  refine le_of_mul_le_mul_left ?_ hN
  refine le_trans (le_of_eq ?_) (h4.trans (le_of_eq ?_))
  · rw [← mul_sum, mul_add, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun m _ => by ring
  · field_simp

end Powers
