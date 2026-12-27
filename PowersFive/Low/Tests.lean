import PowersFive.Low.Ineq

/-!
# What the kernel tests say about the families
-/

namespace PowersFive.Low

open Finset PowersFive.Dual MvPolynomial Kron Turan5.Checker

namespace Leaf

variable {L : Leaf} {f : (Fin 4 → ℕ) → Row ℕ × Row ℕ}

/-- The constraints and the class bounds for the type `ε`. -/
noncomputable def NFP (L : Leaf) (f : (Fin 4 → ℕ) → Row ℕ × Row ℕ) (ε : Fin 4 → ℕ) : MvPolynomial (Fin 4) ℕ :=
  JP * (C (2 ^ 30) * hat (L.gNP f) ε + C 1000 * L.f1P ε)

/-- The negative part of the last form, without the multipliers of the edge types. -/
noncomputable def RFP (L : Leaf) (f : (Fin 4 → ℕ) → Row ℕ × Row ℕ) (ε : Fin 4 → ℕ) : MvPolynomial (Fin 4) ℕ :=
  JP * (C (81 * 2 ^ 30) * hat (L.gRP f) ε + C 40000000 * L.f1P ε)

/-- The positive part of the last form. -/
noncomputable def PFP (L : Leaf) (ε : Fin 4 → ℕ) : MvPolynomial (Fin 4) ℕ :=
  C (2 ^ 120) * ((1 + X 0) * JP) * C (multE ε) + C 1000000 * (pp L.w L.w' * L.T.pol * C (multE ε) + L.TT.pol *
    (pp L.m0 L.m0' * C (multE ε * ε 0 / 5) + pp L.m1 L.m1' * C (multE ε * ε 1 / 5) + (pp L.m2 L.m2' * C (multE ε * ε 2 / 5) + pp L.m3 L.m3' * C (multE ε * ε 3 / 5))))

theorem deg_add {P Q : MvPolynomial (Fin 4) ℕ} {d : Fin 4 → ℕ} (h : DegLe d P) (h' : DegLe d Q) : DegLe d (P + Q) := h.add h'

theorem deg_scal' {P : MvPolynomial (Fin 4) ℕ} {d : Fin 4 → ℕ} (h : DegLe d P) (n : ℕ) : DegLe d (C n * P) := by rw [mul_comm]; exact deg_scal h n

theorem deg_NFP : Deg (L.NFP f) := fun ε _ => deg_JP ((deg_scal' (degLe_hat (L.deg_gNP f) ε) _).add (deg_scal' (L.deg_f1P ε) _))
theorem deg_RFP : Deg (L.RFP f) := fun ε _ => deg_JP ((deg_scal' (degLe_hat (L.deg_gRP f) ε) _).add (deg_scal' (L.deg_f1P ε) _))

theorem deg_mix {P Q : MvPolynomial (Fin 4) ℕ} (h : DegLe ![1, 0, 0, 0] P) (h' : DegLe ![1, 1, 0, 0] Q) : DegLe ![2, 1, 0, 0] (P * Q) :=
  (h.mul h').mono fun i => by fin_cases i <;> simp

theorem deg_PFP : Deg L.PFP := fun ε _ => by
  have h0 : DegLe ![1, 0, 0, 0] (1 + X 0 : MvPolynomial (Fin 4) ℕ) := (DegLe.one _).add (DegLe.X (by simp))
  have hm := fun x x' n => deg_scal (degLe_pp x x') n
  refine (deg_scal (deg_scal' (deg_mix h0 degLe_JP) _) _).add (deg_scal' ((deg_scal (deg_mix (degLe_pp _ _) (degLe_quad _)) _).add ?_) _)
  rw [mul_comm]
  exact deg_mix (((hm _ _ _).add (hm _ _ _)).add ((hm _ _ _).add (hm _ _ _))) (degLe_quad _)

/-! ### Values -/

theorem eval_C' (n : ℕ) : eval pk1 (C n) = n := eval_C n

theorem val_NFP : val (L.NFP f) = J1 * (2 ^ 30 * L.sN f + 1000 * L.f1) := by
  unfold NFP
  rw [val_mul, val_add, val_mul, val_mul, eval_JP, eval_C', eval_C', ← sN_eq, ← f1_val]

theorem val_RFP : val (L.RFP f) = J1 * (81 * 2 ^ 30 * L.sR f + 40000000 * L.f1) := by
  unfold RFP
  rw [val_mul, val_add, val_mul, val_mul, eval_JP, eval_C', eval_C', ← sR_eq, ← f1_val]

theorem val_PFP : val L.PFP = 2 ^ 120 * ((2 ^ 320 + 1) * J1) * onesE + 1000000 * (pr L.w L.w' * L.T.pk * onesE + L.TT.pk *
    (pr L.m0 L.m0' * ei0 + pr L.m1 L.m1' * ei1 + (pr L.m2 L.m2' * ei2 + pr L.m3 L.m3' * ei3))) := by
  have h0 : eval pk1 (1 + X 0) = 2 ^ 320 + 1 := by rw [map_add, map_one, eval_X, pk1_zero, pt0, add_comm]
  unfold PFP
  rw [val_add, val_mul, val_mul, val_add, val_mul, val_mul, val_add, val_add, val_add, val_mul, val_mul, val_mul, val_mul, ← onesE_eq, ← ei0_eq, ← ei1_eq, ← ei2_eq,
    ← ei3_eq, map_mul, map_mul, map_mul, h0, eval_JP, eval_C', eval_C', eval_pp, eval_pp, eval_pp, eval_pp, eval_pp, eval_qpol, eval_qpol]

/-! ### Sizes -/

theorem coeff_of_one {P : MvPolynomial (Fin 4) ℕ} {B n : ℕ} (h : one P ≤ B) (hB : B < n) (m : Fin 4 →₀ ℕ) : P.coeff m < n := coeff_lt (h.trans_lt hB) m

section
variable (hS : L.Small) (hf : ∀ τ ∈ tys, Row.tot (f τ).1 (f τ).2 ≤ 2 ^ 44)
include hS hf

theorem one_UP {ε : Fin 4 → ℕ} (hε : ε ∈ fty) : one (C 1000 * hat (L.gUP f) ε) ≤ 2 ^ 104 := by
  rw [map_mul, one_hat, eval_C]
  have := hat_le (g := fun τ i => one (L.gUP f τ i)) (fun τ hτ i => one_gUP hS (hf τ hτ) i) hε
  calc _ ≤ 1000 * (96 * 2 ^ 87) := Nat.mul_le_mul_left _ this
    _ ≤ 2 ^ 104 := by norm_num

theorem one_NFP {ε : Fin 4 → ℕ} (hε : ε ∈ fty) : one (L.NFP f ε) ≤ 2 ^ 106 := by
  have h1 := hat_le (g := fun τ i => one (L.gNP f τ i)) (fun τ hτ i => one_gNP hS (hf τ hτ) i) hε
  have h2 := one_f1P hS hε
  rw [NFP, map_mul, map_add, map_mul, map_mul, one_hat, eval_C, eval_C, one_JP]
  calc _ ≤ 4 * (2 ^ 30 * (96 * 2 ^ 58) + 1000 * 2 ^ 93) := by gcongr
    _ ≤ 2 ^ 106 := by norm_num

theorem one_RFP {ε : Fin 4 → ℕ} (hε : ε ∈ fty) : one (L.RFP f ε) ≤ 2 ^ 122 := by
  have h1 := hat_le (g := fun τ i => one (L.gRP f τ i)) (fun τ hτ i => one_gRP hS (hf τ hτ) i) hε
  have h2 := one_f1P hS hε
  rw [RFP]
  simp only [map_mul (one), map_add (one), eval_C, one_JP, one_hat]
  calc _ ≤ 4 * (81 * 2 ^ 30 * (96 * 2 ^ 68) + 40000000 * 2 ^ 93) := by gcongr
    _ ≤ 2 ^ 122 := by norm_num
end

theorem one_PFP (hS : L.Small) {ε : Fin 4 → ℕ} (hε : ε ∈ fty) : one (L.PFP ε) ≤ 2 ^ 130 := by
  have hn := hS.n
  have w : L.w + L.w' ≤ 2 ^ 40 := by omega
  have m0 : L.m0 + L.m0' ≤ 2 ^ 40 := by omega
  have m1 : L.m1 + L.m1' ≤ 2 ^ 40 := by omega
  have m2 : L.m2 + L.m2' ≤ 2 ^ 40 := by omega
  have m3 : L.m3 + L.m3' ≤ 2 ^ 40 := by omega
  have h1 := multE_le ε hε
  have h2 : ∀ i, multE ε * ε i / 5 ≤ 120 := fun i => by
    have h5 := sum_eq_five ε hε
    have h6 : ε i ≤ 5 := h5 ▸ single_le_sum (f := ε) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have : multE ε * ε i ≤ 120 * 5 := Nat.mul_le_mul h1 h6
    omega
  have hT := hS.T.1
  have hTT := hS.T.2
  have h3 : one (1 + X 0) = 2 := by simp
  simp only [PFP, map_mul (one), map_add (one) (_ * _), map_add (one) (_ + _), one_pp, one_pol, eval_C, one_JP, h3]
  calc _ ≤ 2 ^ 120 * (2 * 4) * 120 + 1000000 * (2 ^ 40 * 2 ^ 40 * 120 + 2 ^ 40 * (2 ^ 40 * 120 + 2 ^ 40 * 120 + (2 ^ 40 * 120 + 2 ^ 40 * 120))) := by
        gcongr <;> apply h2
    _ ≤ 2 ^ 130 := by norm_num

/-! ### The tests -/

/-- Digits at the types that are no edges. -/
noncomputable def occP (ε : Fin 4 → ℕ) : MvPolynomial (Fin 4) ℕ := ones6 * C (if occ ε then 0 else 2 ^ 200)

theorem degLe_ones6 : DegLe ![2, 1, 0, 0] ones6 := by
  have h0 : DegLe ![1, 0, 0, 0] (X 0 : MvPolynomial (Fin 4) ℕ) := DegLe.X (by simp)
  have h1 : DegLe ![0, 1, 0, 0] (1 + X 1 : MvPolynomial (Fin 4) ℕ) := (DegLe.one _).add (DegLe.X (by simp))
  have h2 : DegLe ![2, 0, 0, 0] (1 + X 0 + X 0 ^ 2 : MvPolynomial (Fin 4) ℕ) :=
    (((DegLe.one _).add h0).mono fun i => by fin_cases i <;> simp).add ((h0.pow 2).mono fun i => by fin_cases i <;> simp)
  exact (h2.mul h1).mono fun i => by fin_cases i <;> simp

theorem coeff_ones6 (n : ℕ) (m : Fin 4 →₀ ℕ) : (ones6 * C n).coeff m ≤ n := by
  have h : ones6 * C n = six fun _ => n := by unfold ones6 six; ring
  rw [h]
  exact Nat.lt_succ_iff.1 (coeff_six_lt (Nat.succ_pos n) (fun _ _ => Nat.lt_succ_self n) m)

theorem deg_occP : Deg occP := fun _ _ => deg_scal degLe_ones6 _

/-- `Σ digits`, the number with the digits `2 ^ 200`. -/
theorem top_shift : Nat.shiftRight top1 119 = val fun _ => ones6 * C (2 ^ 200) := by
  have h : eval pk1 ones6 = (1 + 2 ^ 320 + (2 ^ 320) ^ 2) * (1 + 2 ^ 960) := by
    simp only [ones6, map_mul, map_add, map_pow, map_one, eval_X, pk1_zero, pk1_one, pt0, pt1]
  rw [val_mul, h, ← val_const (n := (fty.map fun ε => 2 ^ 200 * 2 ^ (1920 * idx ε)).sum) _ rfl]
  decide +kernel

theorem cf_add (P Q : MvPolynomial (Fin 4) ℕ) (m : Fin 4 →₀ ℕ) : (P + Q).coeff m = P.coeff m + Q.coeff m := by simp

theorem bt_half : 2 ^ 319 + 2 ^ 319 = bt := by decide +kernel

theorem tests {S : ℕ} (hS : L.Small) (hf : ∀ τ ∈ tys, Row.tot (f τ).1 (f τ).2 ≤ 2 ^ 44) (h : fin L L.f1 (L.sU f) (L.sN f) (L.sR f) S = true) :
    ∃ (s : Fam) (Kt : ℕ), last L Kt = true ∧ (∑ ε ∈ fty.toFinset, one (unp Kt ε) ≤ 2 ^ 140) ∧
      ∀ ε ∈ fty, (∀ m ∈ (C 1000 * hat (L.gUP f) ε).support, (C 1000 * hat (L.gUP f) ε).coeff m ≤ (L.NFP f ε + s ε + occP ε).coeff m) ∧
        unp Kt ε + (L.RFP f ε + C 81000 * s ε) = L.PFP ε := by
  unfold fin at h
  simp only [force_eq] at h
  obtain ⟨h1, hlast⟩ := bool_and h
  obtain ⟨h2, h3⟩ := bool_and h1
  obtain ⟨h4, hT1⟩ := bool_and h2
  obtain ⟨hS1, hS2⟩ := bool_and h4
  obtain ⟨hK1, hK2⟩ := bool_and h3
  have hS1 := Nat.eq_of_beq_eq_true hS1
  have hK1 := Nat.eq_of_beq_eq_true hK1
  have hK2 := Nat.eq_of_beq_eq_true hK2
  generalize Nat.sub _ _ = Kt at hlast hK1 hK2
  have ep : Nat.add (Nat.mul (Nat.mul (Nat.pow 2 120) onesE) (Nat.mul (Nat.succ (Nat.pow 2 320)) J1))
    (Nat.mul 1000000 (Nat.add (Nat.mul (Nat.mul (pr L.w L.w') L.T.pk) onesE)
      (Nat.mul L.TT.pk (Nat.add (Nat.add (Nat.mul (pr L.m0 L.m0') ei0) (Nat.mul (pr L.m1 L.m1') ei1)) (Nat.add (Nat.mul (pr L.m2 L.m2') ei2)
        (Nat.mul (pr L.m3 L.m3') ei3)))))) = val L.PFP := by
    rw [val_PFP]
    simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq, Nat.succ_eq_add_one]
    rw [mul_right_comm (2 ^ 120) onesE]
  have en : Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.mul 81 (Nat.pow 2 30)) (L.sR f)) (Nat.mul 40000000 L.f1)) J1) (Nat.mul 81000 S) = val (L.RFP f) + 81000 * S := by
    rw [val_RFP]
    simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq]
    rw [mul_comm J1]
  rw [ep, en] at hK2
  have hK2 : Kt + (val (L.RFP f) + 81000 * S) = val L.PFP := hK2
  have cP : ∀ ε ∈ fty, ∀ m, (L.PFP ε).coeff m < bt := fun ε hε => coeff_of_one (one_PFP hS hε) (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  have hP : val L.PFP < bt ^ 336 := fam_lt deg_PFP cP
  have hKt : Kt < bt ^ 336 := by omega
  have hSt : S < bt ^ 336 := by omega
  have cS := unp_lt hSt hS1
  have cK := unp_lt hKt hK1
  have eS : val (unp S) = S := pack_unp hSt
  have eK : val (unp Kt) = Kt := pack_unp hKt
  have p200 : (2 : ℕ) ^ 200 < 2 ^ 319 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  -- the multipliers of the edge types are small
  have cS' : ∀ ε ∈ fty, ∀ m, (unp S ε).coeff m ≤ 2 ^ 200 := by
    intro ε hε m
    rw [top_shift] at hS2
    have := fam_le (p := unp S) (q := fun ε => ones6 * C (2 ^ 200)) (deg_unp S) (fun _ _ => deg_scal degLe_ones6 _) cS
      (fun ε _ m => (coeff_ones6 _ m).trans_lt p200) (by change dle top1 (val _) (val _) = true; rw [eS]; exact hS2) hε
    by_cases hm : m ∈ (unp S ε).support
    · exact (this m hm).trans (coeff_ones6 _ m)
    · rw [notMem_support_iff.1 hm]; exact Nat.zero_le _
  have c1 : ∀ ε ∈ fty, ∀ m, (L.NFP f ε).coeff m ≤ 2 ^ 106 := fun ε hε m =>
    Nat.lt_succ_iff.1 (coeff_of_one (one_NFP hS hf hε) (Nat.lt_succ_self _) m)
  have c2 : ∀ ε ∈ fty, ∀ m, (L.RFP f ε).coeff m ≤ 2 ^ 122 := fun ε hε m =>
    Nat.lt_succ_iff.1 (coeff_of_one (one_RFP hS hf hε) (Nat.lt_succ_self _) m)
  have hB : ∀ ε ∈ fty, unp Kt ε + (L.RFP f ε + C 81000 * unp S ε) = L.PFP ε := by
    intro ε hε
    refine fam_eq (p := fun ε => unp Kt ε + (L.RFP f ε + C 81000 * unp S ε)) (q := L.PFP)
      (fun ε hε => (deg_unp Kt ε hε).add ((deg_RFP ε hε).add (deg_scal' (deg_unp S ε hε) _))) deg_PFP ?_ cP ?_ hε
    · intro ε hε m
      rw [cf_add, cf_add, coeff_C_mul]
      have a1 := cK ε hε m
      have a2 := c2 ε hε m
      have a3 := cS' ε hε m
      have a4 : (2 : ℕ) ^ 122 + 81000 * 2 ^ 200 ≤ 2 ^ 319 := by decide +kernel
      calc _ < 2 ^ 319 + (2 ^ 122 + 81000 * 2 ^ 200) := Nat.add_lt_add_of_lt_of_le a1 (Nat.add_le_add a2 (Nat.mul_le_mul_left _ a3))
        _ ≤ 2 ^ 319 + 2 ^ 319 := Nat.add_le_add_left a4 _
        _ = bt := bt_half
    · change val _ = val _
      rw [val_add, val_add, val_mul, eval_C', eK, eS]
      exact hK2
  refine ⟨unp S, Kt, hlast, ?_, fun ε hε => ⟨?_, hB ε hε⟩⟩
  · calc ∑ ε ∈ fty.toFinset, one (unp Kt ε) ≤ ∑ ε ∈ fty.toFinset, 2 ^ 130 := sum_le_sum fun ε hε => by
          have hε := List.mem_toFinset.1 hε
          refine le_trans ?_ (one_PFP hS hε)
          rw [← hB ε hε, map_add]
          exact Nat.le_add_right _ _
      _ = 56 * 2 ^ 130 := by rw [sum_const, List.toFinset_card_of_nodup fty_nodup]; rfl
      _ ≤ 2 ^ 140 := by norm_num
  · refine fam_le (p := fun ε => C 1000 * hat (L.gUP f) ε) (q := fun ε => L.NFP f ε + unp S ε + occP ε) (fun ε _ => deg_scal' (degLe_hat (L.deg_gUP f) ε) _)
      (fun ε hε => ((deg_NFP ε hε).add (deg_unp S ε hε)).add (deg_occP ε hε)) (fun ε hε => coeff_of_one (one_UP hS hf hε)
        (Nat.pow_lt_pow_right (by norm_num) (by norm_num))) ?_ ?_ hε
    · intro ε hε m
      rw [cf_add, cf_add]
      have a1 := c1 ε hε m
      have a2 := cS' ε hε m
      have a3 : (occP ε).coeff m ≤ 2 ^ 200 := (coeff_ones6 _ m).trans (by split_ifs; exacts [Nat.zero_le _, le_rfl])
      have a4 : (2 : ℕ) ^ 106 + 2 ^ 200 + 2 ^ 200 < 2 ^ 319 := by decide +kernel
      exact (Nat.add_le_add (Nat.add_le_add a1 a2) a3).trans_lt a4
    · change dle top1 (val _) (val _) = true
      have e1 : val occP = nocc := nocc_eq.symm
      rw [val_mul, eval_C', ← sU_eq, val_add, val_add, val_NFP, eS, e1, mul_comm J1]
      exact hT1

end Leaf

end PowersFive.Low
