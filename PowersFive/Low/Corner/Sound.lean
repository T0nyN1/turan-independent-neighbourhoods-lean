import PowersFive.Low.Corner.Poly

/-!
# The kernel test proves the inequality

`re_nonneg`: if `chkL D l = true`, then every expression of the list is nonnegative on `[0, 1] ^ 5`.
-/

namespace PowersFive.Low.Corner

open Finset MvPolynomial Kron

/-- Digits with signs are unique. -/
theorem int_digits {t : ℤ} (ht : 0 < t) : ∀ (n : ℕ) (c : ℕ → ℤ), (∀ j < n, |c j| < t) → ∑ j ∈ range n, c j * t ^ j = 0 → ∀ j < n, c j = 0 := by
  intro n
  induction n with
  | zero => intro c _ _ j hj; omega
  | succ n ih =>
    intro c hc h
    rw [sum_range_succ', pow_zero, mul_one] at h
    have e : ∑ j ∈ range n, c (j + 1) * t ^ (j + 1) = t * ∑ j ∈ range n, c (j + 1) * t ^ j := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [e] at h
    have h0 : c 0 = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-∑ j ∈ range n, c (j + 1) * t ^ j, by linarith⟩ (hc 0 (by omega))
    rw [h0, add_zero] at h
    have h1 := (mul_eq_zero.1 h).resolve_left ht.ne'
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact h0
    · have := ih (fun j => c (j + 1)) (fun i hi => hc _ (by omega)) h1 (j - 1) (by omega)
      simpa only [Nat.sub_add_cancel hj0] using this

theorem top_eq (w n : ℕ) (hw : 1 ≤ w) : top w n = num (2 ^ w) (fun _ => 2 ^ (w - 1)) n := by
  have h2 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  rw [num, ← mul_sum, Nat.geomSum_eq h2, ← pow_mul]
  rfl

namespace Box

variable (D : Box)

/-- The degrees as a function. -/
def g : Fin 5 → ℕ := ![D.d0, D.d1, D.d2, D.d3, D.d4]

/-- The position of a monomial. -/
def ps (m : Fin 6 → ℕ) : ℕ := m 0 + (D.d0 + 1) * (m 1 + (D.d1 + 1) * (m 2 + (D.d2 + 1) * (m 3 + (D.d3 + 1) * m 4)))

theorem ps_lt {m : Fin 6 → ℕ} (h : ∀ i : Fin 5, m i.castSucc ≤ D.g i) : D.ps m < D.size :=
  radix_lt (Nat.lt_succ_of_le (h 0)) (radix_lt (Nat.lt_succ_of_le (h 1)) (radix_lt (Nat.lt_succ_of_le (h 2))
    (radix_lt (Nat.lt_succ_of_le (h 3)) (Nat.lt_succ_of_le (h 4)))))

theorem ps_inj {m m' : Fin 6 → ℕ} (h : ∀ i : Fin 5, m i.castSucc ≤ D.g i) (h' : ∀ i : Fin 5, m' i.castSucc ≤ D.g i) (e : D.ps m = D.ps m') :
    ∀ i : Fin 5, m i.castSucc = m' i.castSucc := by
  obtain ⟨e0, e⟩ := radix (Nat.lt_succ_of_le (h 0)) (Nat.lt_succ_of_le (h' 0)) e
  obtain ⟨e1, e⟩ := radix (Nat.lt_succ_of_le (h 1)) (Nat.lt_succ_of_le (h' 1)) e
  obtain ⟨e2, e⟩ := radix (Nat.lt_succ_of_le (h 2)) (Nat.lt_succ_of_le (h' 2)) e
  obtain ⟨e3, e⟩ := radix (Nat.lt_succ_of_le (h 3)) (Nat.lt_succ_of_le (h' 3)) e
  intro i
  fin_cases i
  exacts [e0, e1, e2, e3, e]

theorem prod_ptZ (m : Fin 6 → ℕ) : ∏ i, ptZ D.sh (-1) i ^ m i = (-1) ^ m 5 * (2 ^ D.w : ℤ) ^ D.ps m := by
  rw [Fin.prod_univ_six]
  simp only [ptZ, sh, ps, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_mul, pow_add]
  ring

/-- Small coefficients and nonnegative digits: the polynomial is nonnegative at all nonnegative points. -/
theorem nonneg (hw : 1 ≤ D.w) {P : F} (hdeg : ∀ i : Fin 5, degreeOf i.castSucc P ≤ D.g i) (h1 : eval (fun _ => 1) P < 2 ^ (D.w - 1)) {n : ℕ}
    (hn : (n : ℤ) = evZ D.sh (-1) P) (hN : n < 2 ^ (D.w * D.size)) (hH : n &&& top D.w D.size = 0) {y : Fin 5 → ℝ} (hy : ∀ i, 0 ≤ y i) : 0 ≤ evR y P := by
  let c : ℕ → ℤ := fun j => ∑ m ∈ P.support.filter (fun m : Fin 6 →₀ ℕ => D.ps m = j), (P.coeff m : ℤ) * (-1) ^ m 5
  have hs : ∀ m ∈ P.support, ∀ i : Fin 5, m i.castSucc ≤ D.g i := fun m hm i => (monomial_le_degreeOf _ hm).trans (hdeg i)
  have hmap : ∀ m ∈ P.support, D.ps m ∈ range D.size := fun m hm => mem_range.2 (D.ps_lt (hs m hm))
  have t2 : 2 ^ D.w = 2 * 2 ^ (D.w - 1) := by rw [← pow_succ', Nat.sub_add_cancel hw]
  -- the coefficients are small
  have hc : ∀ j, |c j| < 2 ^ (D.w - 1) := fun j => by
    have e : |c j| ≤ (eval (fun _ => 1) P : ℕ) := by
      rw [eval_eq']
      simp only [one_pow, prod_const_one, mul_one]
      push_cast
      calc |c j| ≤ ∑ m ∈ P.support.filter (fun m : Fin 6 →₀ ℕ => D.ps m = j), |(P.coeff m : ℤ) * (-1) ^ m 5| := abs_sum_le_sum_abs _ _
        _ = ∑ m ∈ P.support.filter (fun m : Fin 6 →₀ ℕ => D.ps m = j), (P.coeff m : ℤ) := sum_congr rfl fun m _ => by rw [abs_mul, abs_neg_one_pow, mul_one, Nat.abs_cast]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Int.natCast_nonneg _
    exact e.trans_lt (by exact_mod_cast h1)
  -- the number has these digits
  have ez : evZ D.sh (-1) P = ∑ j ∈ range D.size, c j * (2 ^ D.w : ℤ) ^ j := by
    change eval₂ _ _ P = _
    rw [eval₂_eq', ← sum_fiberwise_of_maps_to hmap]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun m hm => ?_
    rw [D.prod_ptZ, (mem_filter.1 hm).2]
    simp only [eq_natCast]
    ring
  have hN' : n < (2 ^ D.w) ^ D.size := by rw [← pow_mul]; exact hN
  have en : n = num (2 ^ D.w) (dg (2 ^ D.w) n) D.size := by rw [num_dg, Nat.mod_eq_of_lt hN']
  have hd : ∀ j < D.size, dg (2 ^ D.w) n j < 2 ^ (D.w - 1) := by
    obtain ⟨w, hw'⟩ : ∃ w, D.w = w + 1 := ⟨D.w - 1, by omega⟩
    rw [top_eq _ _ hw, hw', Nat.add_sub_cancel] at hH
    rw [hw'] at en ⊢
    rw [Nat.add_sub_cancel]
    refine land_zero w D.size (dg (2 ^ (w + 1)) n) (fun j _ => Nat.mod_lt _ (by positivity)) ?_
    rw [← en]; exact hH
  have key : ∀ j < D.size, c j = dg (2 ^ D.w) n j := by
    intro j hj
    refine sub_eq_zero.1 (int_digits (t := 2 ^ D.w) (by positivity) D.size (fun j => c j - dg (2 ^ D.w) n j) (fun j hj => ?_) ?_ j hj)
    · have h2 := abs_lt.1 (hc j)
      have h3 : ((dg (2 ^ D.w) n j : ℕ) : ℤ) < 2 ^ (D.w - 1) := by exact_mod_cast hd j hj
      have h4 : (2 : ℤ) ^ D.w = 2 * 2 ^ (D.w - 1) := by exact_mod_cast t2
      have h5 : (0 : ℤ) ≤ (dg (2 ^ D.w) n j : ℕ) := Int.natCast_nonneg _
      rw [abs_lt, h4]; constructor <;> linarith [h2.1, h2.2]
    · simp only [sub_mul, sum_sub_distrib]
      rw [← ez, ← hn, sub_eq_zero]
      conv_lhs => rw [en]
      rw [num]; push_cast; rfl
  -- the real value
  change 0 ≤ eval₂ _ _ P
  rw [eval₂_eq', ← sum_fiberwise_of_maps_to hmap]
  refine sum_nonneg fun j hj => ?_
  have hy6 : ∀ m : Fin 6 →₀ ℕ, ∏ i, ptR y i ^ m i = (∏ i : Fin 5, y i ^ m i.castSucc) * (-1) ^ m 5 := fun m => by
    rw [Fin.prod_univ_castSucc]
    simp only [ptR_cast]
    rfl
  rcases (P.support.filter fun m : Fin 6 →₀ ℕ => D.ps m = j).eq_empty_or_nonempty with h0 | ⟨m₀, hm₀⟩
  · rw [h0, sum_empty]
  · obtain ⟨h2, h3⟩ := mem_filter.1 hm₀
    have e : ∑ m ∈ P.support.filter (fun m : Fin 6 →₀ ℕ => D.ps m = j), (Nat.castRingHom ℝ) (P.coeff m) * ∏ i, ptR y i ^ m i = (c j : ℝ) * ∏ i : Fin 5, y i ^ m₀ i.castSucc := by
      simp only [c]; push_cast; rw [sum_mul]
      refine sum_congr rfl fun m hm => ?_
      obtain ⟨h4, h5⟩ := mem_filter.1 hm
      have h6 := D.ps_inj (hs m h4) (hs m₀ h2) (h5.trans h3.symm)
      rw [hy6, prod_congr rfl fun i _ => by rw [h6 i]]
      ring
    rw [e, key j (mem_range.1 hj)]
    exact mul_nonneg (by exact_mod_cast Int.natCast_nonneg _) (prod_nonneg fun i _ => pow_nonneg (hy i) _)

end Box

/-! ## The test -/

theorem and_true' {a b : Bool} (h : and a b = true) : a = true ∧ b = true := by simpa using h

theorem allB_spec {α : Type} {f : α → Bool} : ∀ {l : List α}, allB l f = true → ∀ a ∈ l, f a = true := by
  intro l
  induction l with
  | nil => intro _ a ha; exact absurd ha List.not_mem_nil
  | cons b l ih =>
    intro h a ha
    have h' : Bool.rec (motive := fun _ => Bool) false (allB l f) (f b) = true := h
    rcases hb : f b with _ | _
    · rw [hb] at h'; exact absurd h' Bool.false_ne_true
    · rw [hb] at h'
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hb
      · exact ih h' a ha

/-- The two evaluations of one expression. -/
theorem fin_spec {D : Box} (hw : 1 ≤ D.w) {e : Ex} (h1 : nrm D (ev ⟨0, 0, 0, 0, 0⟩ true e) = true)
    (h2 : fin D D.sh (top D.w D.size) (2 ^ (D.w * D.size)) (ev D.sh false e) = true) {v : ℕ → ℝ} (hv0 : ∀ i : Fin 5, 0 ≤ v i) (hv : ∀ i : Fin 5, v i < 1) :
    0 ≤ e.re v := by
  obtain ⟨s, n, h3, h4⟩ := is_ev D.sh false e
  obtain ⟨s', n', h5, h6⟩ := is_ev ⟨0, 0, 0, 0, 0⟩ true e
  rw [h3] at h2
  rw [h5] at h1
  obtain ⟨h2a, h2b⟩ := and_true' h2
  obtain ⟨h2a, h2c⟩ := and_true' h2a
  obtain ⟨h2a, d1⟩ := and_true' h2a
  obtain ⟨d, d0⟩ := and_true' h2a
  obtain ⟨d2, h2c⟩ := and_true' h2c
  obtain ⟨d3, d4⟩ := and_true' h2c
  obtain ⟨hs, h2b⟩ := and_true' h2b
  rw [force_eq] at h2b
  obtain ⟨hN, hH⟩ := and_true' h2b
  have hg : ∀ i, (hom e).g i ≤ D.g i := by
    intro i; fin_cases i
    exacts [Nat.le_of_ble_eq_true d0, Nat.le_of_ble_eq_true d1, Nat.le_of_ble_eq_true d2, Nat.le_of_ble_eq_true d3, Nat.le_of_ble_eq_true d4]
  have hd : 0 < (hom e).d := Nat.le_of_ble_eq_true d
  have hn : (n : ℤ) = evZ D.sh (-1) (hom e).P := by
    rw [show (-1 : ℤ) = mu false from rfl, ← h4]
    cases s with
    | false => simp [sgn]
    | true => have : n = 0 := Nat.eq_of_beq_eq_true hs
              simp [this]
  have hn1 := upA_eq D.sh (-1) D.g (hom e).g n (hom e).P hn
  -- the norm
  have hn' : (n' : ℤ) = evZ ⟨0, 0, 0, 0, 0⟩ 1 (hom e).P := by
    have h7 : 0 ≤ evZ ⟨0, 0, 0, 0, 0⟩ 1 (hom e).P := by
      change 0 ≤ eval₂ _ _ _
      rw [eval₂_eq']
      refine sum_nonneg fun m _ => mul_nonneg (by simp) (prod_nonneg fun i _ => pow_nonneg ?_ _)
      fin_cases i <;> simp [ptZ]
    rw [show (1 : ℤ) = mu true from rfl, ← h6] at h7 ⊢
    cases s' with
    | false => simp [sgn]
    | true =>
      have h8 : sgn true = -1 := rfl
      rw [h8] at h7 ⊢; omega
  have hn2 := upA_eq ⟨0, 0, 0, 0, 0⟩ 1 D.g (hom e).g n' (hom e).P hn'
  have hone : ∀ P : F, evZ ⟨0, 0, 0, 0, 0⟩ 1 P = (eval (fun _ => 1) P : ℕ) := fun P => by
    change eval₂ _ _ _ = _
    have h1 : ∀ i, ptZ ⟨0, 0, 0, 0, 0⟩ 1 i = 1 := fun i => by fin_cases i <;> simp [ptZ]
    rw [eval₂_eq', eval_eq']
    push_cast
    exact sum_congr rfl fun m _ => by simp only [h1, one_pow, prod_const_one]
  have hb : eval (fun _ => 1) (upP D.g (hom e).g (hom e).P) < 2 ^ (D.w - 1) := by
    have h9 : ((eval (fun _ => 1) (upP D.g (hom e).g (hom e).P) : ℕ) : ℤ) = (upA ⟨0, 0, 0, 0, 0⟩ (D.g 0) (D.g 1) (D.g 2) (D.g 3) (D.g 4) ((hom e).g 0) ((hom e).g 1) ((hom e).g 2)
        ((hom e).g 3) ((hom e).g 4) n' : ℕ) := by rw [← hone, hn2]
    rw [Int.natCast_inj.1 h9]
    exact Nat.le_of_ble_eq_true h1
  have key := D.nonneg hw (deg_upP hg (deg_hom e)) hb hn1 (Nat.le_of_ble_eq_true hN) (Nat.eq_of_beq_eq_true hH) (y := yR v)
    (fun i => div_nonneg (hv0 i) (sub_pos.2 (hv i)).le)
  have e1 := evR_upP hv hg (hom e).P
  have e2 := re_hom hv e hd.ne'
  have pw : ∀ g, 0 < wR v g := fun g => prod_pos fun i _ => pow_pos (sub_pos.2 (hv i)) _
  have h10 := mul_nonneg key (pw D.g).le
  rw [e1, e2] at h10
  exact nonneg_of_mul_nonneg_right h10 (by exact_mod_cast hd)

theorem chkL_spec {D : Box} {l : List Ex} (h : chkL D l = true) : 1 ≤ D.w ∧ ∀ e ∈ l, nrm D (ev ⟨0, 0, 0, 0, 0⟩ true e) = true ∧
    fin D D.sh (top D.w D.size) (2 ^ (D.w * D.size)) (ev D.sh false e) = true := by
  have h' : and (Nat.ble 1 D.w) (allB l fun x => and (nrm D (ev ⟨0, 0, 0, 0, 0⟩ true x)) (fin D D.sh (top D.w D.size) (2 ^ (D.w * D.size)) (ev D.sh false x))) = true := by
    refine Eq.trans ?_ h
    simp only [chkL, force_eq]
    rfl
  obtain ⟨h1, h2⟩ := and_true' h'
  exact ⟨Nat.le_of_ble_eq_true h1, fun e he => and_true' (allB_spec h2 e he)⟩

theorem continuous_re (v : ℕ → ℝ) : ∀ e : Ex, Continuous fun t : ℝ => e.re fun i => t * v i
  | .c _ _ => continuous_const
  | .v _ => continuous_id.mul continuous_const
  | .add a b => (continuous_re v a).add (continuous_re v b)
  | .sub a b => (continuous_re v a).sub (continuous_re v b)
  | .mul a b => (continuous_re v a).mul (continuous_re v b)

/-- **The test proves the inequality** on the closed box. -/
theorem re_nonneg {D : Box} {l : List Ex} (h : chkL D l = true) {e : Ex} (he : e ∈ l) {v : ℕ → ℝ} (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) : 0 ≤ e.re v := by
  obtain ⟨hw, h1⟩ := chkL_spec h
  obtain ⟨h2, h3⟩ := h1 e he
  have h4 : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ e.re fun i => t * v i := fun t ht =>
    fin_spec hw h2 h3 (fun i => mul_nonneg ht.1 (hv i).1) fun i => (mul_le_of_le_one_right ht.1 (hv i).2).trans_lt ht.2
  have h5 : IsClosed {t : ℝ | 0 ≤ e.re fun i => t * v i} := isClosed_le continuous_const (continuous_re v e)
  have h6 : (1 : ℝ) ∈ closure (Set.Ico (0 : ℝ) 1) := by rw [closure_Ico zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩
  have h7 := h5.closure_subset_iff.2 (fun t ht => h4 t ht) h6
  simpa using h7

end PowersFive.Low.Corner
