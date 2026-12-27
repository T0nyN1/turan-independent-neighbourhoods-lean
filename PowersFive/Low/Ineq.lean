import PowersFive.Low.Fam

/-!
# The two kernel tests as inequalities between polynomials
-/

namespace PowersFive.Low

open Finset PowersFive.Dual MvPolynomial Kron Turan5.Checker

theorem Quad.sum_le {q : Quad} (h : q.ok = true) : q.sum ≤ 2 ^ 40 := (Nat.le_of_ble_eq_true h).trans (by norm_num)

/-- `ψ`, the sum of the coefficients. -/
noncomputable abbrev one : MvPolynomial (Fin 4) ℕ →+* ℕ := eval fun _ => 1

theorem pred_mem : ∀ ε ∈ fty, ∀ i, ε i ≠ 0 → pred ε i ∈ tys := by decide +kernel
theorem mult_le : ∀ τ ∈ tys, mult τ ≤ 24 := by decide +kernel
theorem multE_le : ∀ ε ∈ fty, multE ε ≤ 120 := by decide +kernel
theorem sum_multE : ∑ ε ∈ fty.toFinset, multE ε = 1024 := by rw [List.sum_toFinset _ fty_nodup]; decide +kernel

theorem hat_le {g : (Fin 4 → ℕ) → Fin 4 → ℕ} {B : ℕ} (h : ∀ τ ∈ tys, ∀ i, g τ i ≤ B) {ε : Fin 4 → ℕ} (hε : ε ∈ fty) : hat g ε ≤ 96 * B := by
  have : ∀ i ∈ (univ : Finset (Fin 4)), (if ε i = 0 then 0 else (mult (pred ε i) : ℕ) * g (pred ε i) i) ≤ 24 * B := fun i _ => by
    split_ifs with h0
    · exact Nat.zero_le _
    · exact Nat.mul_le_mul (mult_le _ (pred_mem ε hε i h0)) (h _ (pred_mem ε hε i h0) i)
  calc hat g ε ≤ ∑ _i : Fin 4, 24 * B := sum_le_sum this
    _ = 96 * B := by rw [sum_const, card_univ, Fintype.card_fin]; ring

theorem one_hat (g : (Fin 4 → ℕ) → Fin 4 → MvPolynomial (Fin 4) ℕ) (ε : Fin 4 → ℕ) : one (hat g ε) = hat (fun τ i => one (g τ i)) ε := hat_map one g ε

theorem degLe_hat {g : (Fin 4 → ℕ) → Fin 4 → MvPolynomial (Fin 4) ℕ} {d : Fin 4 → ℕ} (h : ∀ τ i, DegLe d (g τ i)) (ε : Fin 4 → ℕ) : DegLe d (hat g ε) := by
  refine DegLe.sum fun i _ => ?_
  split_ifs
  · rw [← C_0]; exact DegLe.C _ _
  · have : ((mult (pred ε i) : ℕ) : MvPolynomial (Fin 4) ℕ) = C (mult (pred ε i)) := by simp
    rw [this]
    exact ((DegLe.C 0 _).mul (h _ _)).mono fun i => by simp

/-- Sizes of the data. -/
structure Leaf.Small (L : Leaf) : Prop where
  CP : ∀ τ, (L.CP τ).1.sum ≤ 2 ^ 40 ∧ (L.CP τ).2.sum ≤ 2 ^ 40
  M1 : L.A1.sum ≤ 2 ^ 40 ∧ L.B1.sum ≤ 2 ^ 40
  M2 : L.A2.sum ≤ 2 ^ 40 ∧ L.B2.sum ≤ 2 ^ 40
  M3 : L.A3.sum ≤ 2 ^ 40 ∧ L.B3.sum ≤ 2 ^ 40
  M4 : L.A4.sum ≤ 2 ^ 40 ∧ L.B4.sum ≤ 2 ^ 40
  T : L.T.sum ≤ 2 ^ 40 ∧ L.TT.sum ≤ 2 ^ 40
  n : L.n1 + L.n2 + (L.w + L.sg) + (L.m0 + L.m1 + (L.m2 + L.m3)) + (L.n1' + L.n2' + (L.w' + L.sg') + (L.m0' + L.m1' + (L.m2' + L.m3'))) ≤ 2 ^ 40
  al : L.al1 + L.be1 + (L.al2 + L.be2) ≤ 128
  k : L.k + L.kc + L.d1 ≤ 3000

theorem Leaf.small_spec {L : Leaf} (h : L.small = true) : L.Small := by
  unfold Leaf.small at h
  obtain ⟨h1, h2⟩ := bool_and h
  obtain ⟨h3, h4⟩ := bool_and h1
  obtain ⟨h5, h6⟩ := bool_and h3
  obtain ⟨h7, h8⟩ := bool_and h4
  obtain ⟨a1, a2⟩ := bool_and h5
  obtain ⟨a3, a4⟩ := bool_and h6
  obtain ⟨a5, a6⟩ := bool_and h7
  obtain ⟨a7, a8⟩ := bool_and h8
  obtain ⟨b1, b2⟩ := bool_and h2
  obtain ⟨b3, b4⟩ := bool_and b1
  obtain ⟨b5, b6⟩ := bool_and b3
  obtain ⟨b7, b8⟩ := bool_and b4
  obtain ⟨c1, c2⟩ := bool_and b5
  obtain ⟨c3, c4⟩ := bool_and b6
  obtain ⟨c5, c6⟩ := bool_and b7
  obtain ⟨c7, c8⟩ := bool_and b8
  obtain ⟨d1, d2⟩ := bool_and b2
  obtain ⟨d3, d4⟩ := bool_and d1
  obtain ⟨d5, d6⟩ := bool_and d2
  obtain ⟨e1, e2⟩ := bool_and d3
  refine ⟨fun τ => ?_, ⟨Quad.sum_le c1, Quad.sum_le c2⟩, ⟨Quad.sum_le c3, Quad.sum_le c4⟩, ⟨Quad.sum_le c5, Quad.sum_le c6⟩, ⟨Quad.sum_le c7, Quad.sum_le c8⟩,
    ⟨Quad.sum_le e1, Quad.sum_le e2⟩, (Nat.le_of_ble_eq_true d4).trans (by norm_num), Nat.le_of_ble_eq_true d5, Nat.le_of_ble_eq_true d6⟩
  unfold Leaf.CP
  split_ifs
  · exact ⟨Quad.sum_le a7, Quad.sum_le a8⟩
  · exact ⟨Quad.sum_le a3, Quad.sum_le a4⟩
  · exact ⟨Quad.sum_le a5, Quad.sum_le a6⟩
  · exact ⟨Quad.sum_le a1, Quad.sum_le a2⟩

namespace Leaf

variable (L : Leaf)

/-- The bounds as polynomials. -/
noncomputable def bP : Bds (MvPolynomial (Fin 4) ℕ) := ⟨pp L.m0 L.m0', pp L.m1 L.m1', pp L.m2 L.m2', pp L.m3 L.m3', L.A1.pol, L.B1.pol, L.A2.pol, L.B2.pol,
  L.A3.pol, L.B3.pol, L.A4.pol, L.B4.pol, C L.k, C L.kc, C L.nA, C L.nB⟩

theorem bP_map : L.bP.map (eval pk1) = L.bN := by
  unfold Bds.map bP bN
  simp only [eval_pp, eval_qpol, eval_C]

theorem rowP_map (r r' : Row ℕ) : (rowP r r').map (eval pk1) = Row.pr r r' := by
  unfold Row.map rowP Row.pr
  simp only [eval_pp]

variable (f : (Fin 4 → ℕ) → Row ℕ × Row ℕ)

noncomputable def gUP (τ : Fin 4 → ℕ) : Fin 4 → MvPolynomial (Fin 4) ℕ := gU L.bP (L.CP τ).1.pol (L.CP τ).2.pol (rowP (f τ).1 (f τ).2)
noncomputable def gNP (τ : Fin 4 → ℕ) : Fin 4 → MvPolynomial (Fin 4) ℕ := gN L.bP (rowP (f τ).1 (f τ).2)
noncomputable def gRP (τ : Fin 4 → ℕ) : Fin 4 → MvPolynomial (Fin 4) ℕ := gR L.bP (rowP (f τ).1 (f τ).2)

/-- `f1` for the type `ε`. -/
noncomputable def f1P (ε : Fin 4 → ℕ) : MvPolynomial (Fin 4) ℕ := C 1024 * (pp L.n1 L.n1' * C (wE L.al1 L.be1 ε) + pp L.n2 L.n2' * C (wE L.al2 L.be2 ε))

theorem sU_eq : L.sU f = val (hat (L.gUP f)) := val_hat fun τ i => by rw [gUP, map_gU, bP_map, rowP_map, eval_qpol, eval_qpol]
theorem sN_eq : L.sN f = val (hat (L.gNP f)) := val_hat fun τ i => by rw [gNP, map_gN, bP_map, rowP_map]
theorem sR_eq : L.sR f = val (hat (L.gRP f)) := val_hat fun τ i => by rw [gRP, map_gR, bP_map, rowP_map]

theorem f1_val : L.f1 = val L.f1P := by
  rw [f1_eq, wt_eq, wt_eq, ← eval_pp, ← eval_pp, ← val_mul, ← val_mul, ← val_add]
  have h : (1024 : ℕ) = eval pk1 (C 1024) := (eval_C _).symm
  rw [h, ← val_mul]
  rfl

/-! ### Degrees -/

theorem deg_gUP (τ : Fin 4 → ℕ) (i : Fin 4) : DegLe ![2, 1, 0, 0] (L.gUP f τ i) := by
  have m : ∀ {P Q : MvPolynomial (Fin 4) ℕ}, DegLe ![1, 0, 0, 0] P → DegLe ![1, 1, 0, 0] Q → DegLe ![2, 1, 0, 0] (P * Q) := fun h h' =>
    (h.mul h').mono fun i => by fin_cases i <;> simp
  have m' : ∀ {P Q : MvPolynomial (Fin 4) ℕ}, DegLe ![1, 1, 0, 0] P → DegLe ![1, 0, 0, 0] Q → DegLe ![2, 1, 0, 0] (P * Q) := fun h h' => by
    rw [mul_comm]; exact m h' h
  fin_cases i
  · exact ((((m (degLe_pp _ _) (degLe_quad _)).add (m (degLe_pp _ _) (degLe_quad _))).add (m (degLe_pp _ _) (degLe_quad _))).add
      (m (degLe_pp _ _) (degLe_quad _))).add (m (degLe_pp _ _) (degLe_quad _)) |>.add (m' (degLe_quad _) (degLe_pp _ _))
  · exact ((((m (degLe_pp _ _) (degLe_quad _)).add (m (degLe_pp _ _) (degLe_quad _))).add (m (degLe_pp _ _) (degLe_quad _))).add
      (m (degLe_pp _ _) (degLe_quad _))).add (m (degLe_pp _ _) (degLe_quad _)) |>.add (m' (degLe_quad _) (degLe_pp _ _))
  · exact ((((m (degLe_pp _ _) (degLe_quad _)).add (m (degLe_pp _ _) (degLe_quad _))).add (m (degLe_pp _ _) (degLe_quad _))).add
      (m (degLe_pp _ _) (degLe_quad _))).add (m (degLe_pp _ _) (degLe_quad _)) |>.add (m' (degLe_quad _) (degLe_pp _ _))
  · exact ((((m (degLe_pp _ _) (degLe_quad _)).add (m (degLe_pp _ _) (degLe_quad _))).add (m (degLe_pp _ _) (degLe_quad _))).add
      (m (degLe_pp _ _) (degLe_quad _))).add (m (degLe_pp _ _) (degLe_quad _)) |>.add (m' (degLe_quad _) (degLe_pp _ _))

theorem deg_scal {P : MvPolynomial (Fin 4) ℕ} {d : Fin 4 → ℕ} (h : DegLe d P) (n : ℕ) : DegLe d (P * C n) := (h.mul (DegLe.C 0 n)).mono fun i => by simp

theorem c1000 : (1000 : MvPolynomial (Fin 4) ℕ) = C 1000 := rfl
theorem c1000000 : (1000000 : MvPolynomial (Fin 4) ℕ) = C 1000000 := rfl

theorem deg_gNP (τ : Fin 4 → ℕ) (i : Fin 4) : DegLe ![1, 0, 0, 0] (L.gNP f τ i) := by
  have d := degLe_pp
  unfold gNP gN
  rw [c1000]
  fin_cases i
  · exact ((deg_scal (d _ _) _).add (deg_scal (d _ _) _)).add (deg_scal (d _ _) _)
  · exact ((deg_scal (d _ _) _).add (deg_scal (d _ _) _)).add (deg_scal (d _ _) _)
  · exact deg_scal (((d _ _).add (d _ _)).add (d _ _)) _
  · exact deg_scal (((d _ _).add (d _ _)).add (d _ _)) _

theorem deg_gRP (τ : Fin 4 → ℕ) (i : Fin 4) : DegLe ![1, 0, 0, 0] (L.gRP f τ i) := by
  have d := degLe_pp
  unfold gRP gR
  rw [c1000, c1000000]
  fin_cases i
  · refine ((deg_scal (d _ _) _).add (deg_scal (d _ _) _)).add ?_
    have : L.bP.k * C 1000 = C (L.k * 1000) := by rw [C_mul]; rfl
    change DegLe _ (_ * (L.bP.k * C 1000))
    rw [this]; exact deg_scal (d _ _) _
  · exact (deg_scal (d _ _) _).add (deg_scal (d _ _) _)
  · exact (deg_scal (d _ _) _).add (deg_scal (d _ _) _)
  · exact deg_scal (d _ _) _

theorem deg_f1P (ε : Fin 4 → ℕ) : DegLe ![1, 0, 0, 0] (L.f1P ε) := by
  unfold f1P
  rw [mul_comm]
  exact deg_scal ((deg_scal (degLe_pp _ _) _).add (deg_scal (degLe_pp _ _) _)) _

theorem deg_JP {P : MvPolynomial (Fin 4) ℕ} (h : DegLe ![1, 0, 0, 0] P) : DegLe ![2, 1, 0, 0] (JP * P) := (degLe_JP.mul h).mono fun i => by fin_cases i <;> simp

/-! ### Sizes -/

theorem row_le {r r' : Row ℕ} (h : Row.tot r r' ≤ 2 ^ 44) : (r.x + r'.x ≤ 2 ^ 44 ∧ r.wc + r'.wc ≤ 2 ^ 44 ∧ r.y + r'.y ≤ 2 ^ 44) ∧ r.v0 + r'.v0 ≤ 2 ^ 44 ∧
    r.v1 + r'.v1 ≤ 2 ^ 44 ∧ r.v2 + r'.v2 ≤ 2 ^ 44 ∧ r.v3 + r'.v3 ≤ 2 ^ 44 ∧ r.v4 + r'.v4 ≤ 2 ^ 44 := by
  unfold Row.tot at h
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

variable {L f}

theorem one_gUP (hS : L.Small) {τ : Fin 4 → ℕ} (h : Row.tot (f τ).1 (f τ).2 ≤ 2 ^ 44) (i : Fin 4) : one (L.gUP f τ i) ≤ 2 ^ 87 := by
  obtain ⟨-, v0, v1, v2, v3, v4⟩ := row_le h
  have hn := hS.n
  have m0 : L.m0 + L.m0' ≤ 2 ^ 40 := by omega
  have m1 : L.m1 + L.m1' ≤ 2 ^ 40 := by omega
  have m2 : L.m2 + L.m2' ≤ 2 ^ 40 := by omega
  have m3 : L.m3 + L.m3' ≤ 2 ^ 40 := by omega
  have hc := (hS.CP τ).1
  have hp := (hS.CP τ).2
  have key : ∀ {a b c d e g A B C' D E G : ℕ}, a ≤ 2 ^ 44 → b ≤ 2 ^ 44 → c ≤ 2 ^ 44 → d ≤ 2 ^ 44 → e ≤ 2 ^ 44 → g ≤ 2 ^ 40 → A ≤ 2 ^ 40 → B ≤ 2 ^ 40 →
      C' ≤ 2 ^ 40 → D ≤ 2 ^ 40 → E ≤ 2 ^ 40 → G ≤ 2 ^ 40 → a * A + b * B + c * C' + d * D + e * E + G * g ≤ 2 ^ 87 := by
    intro a b c d e g A B C' D E G ha hb hc hd he hg hA hB hC hD hE hG
    calc _ ≤ 2 ^ 44 * 2 ^ 40 + 2 ^ 44 * 2 ^ 40 + 2 ^ 44 * 2 ^ 40 + 2 ^ 44 * 2 ^ 40 + 2 ^ 44 * 2 ^ 40 + 2 ^ 40 * 2 ^ 40 := by gcongr
      _ ≤ 2 ^ 87 := by norm_num
  rw [gUP, map_gU]
  fin_cases i <;> simp only [gU, Bds.map, Row.map, bP, rowP, one_pp, one_pol, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  · exact key v0 v1 v2 v3 v4 m0 hc hS.M1.1 hS.M2.1 hS.M3.1 hS.M4.1 hp
  · exact key v0 v1 v2 v3 v4 m1 hc hS.M1.1 hS.M2.1 hS.M3.1 hS.M4.1 hp
  · exact key v0 v1 v2 v3 v4 m2 hc hS.M1.2 hS.M2.2 hS.M3.2 hS.M4.2 hp
  · exact key v0 v1 v2 v3 v4 m3 hc hS.M1.2 hS.M2.2 hS.M3.2 hS.M4.2 hp

theorem one_gNP (hS : L.Small) {τ : Fin 4 → ℕ} (h : Row.tot (f τ).1 (f τ).2 ≤ 2 ^ 44) (i : Fin 4) : one (L.gNP f τ i) ≤ 2 ^ 58 := by
  obtain ⟨⟨x, wc, y⟩, -⟩ := row_le h
  have hk := hS.k
  have k1 : L.k ≤ 3000 := by omega
  have k2 : L.kc ≤ 3000 := by omega
  have key1 : ∀ {a b c : ℕ}, a ≤ 2 ^ 44 → b ≤ 2 ^ 44 → c ≤ 2 ^ 44 → a * 1000 + b * L.kc + c * L.k ≤ 2 ^ 58 := fun ha hb hc => by
    calc _ ≤ 2 ^ 44 * 1000 + 2 ^ 44 * 3000 + 2 ^ 44 * 3000 := by gcongr
      _ ≤ 2 ^ 58 := by norm_num
  have key2 : ∀ {a b c : ℕ}, a ≤ 2 ^ 44 → b ≤ 2 ^ 44 → c ≤ 2 ^ 44 → (a + b + c) * 1000 ≤ 2 ^ 58 := fun ha hb hc => by omega
  rw [gNP, map_gN]
  fin_cases i <;> simp only [gN, Bds.map, Row.map, bP, rowP, one_pp, eval_C, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  · exact key1 x wc y
  · exact key1 x wc y
  · exact key2 x wc y
  · exact key2 x wc y

theorem one_gRP (hS : L.Small) {τ : Fin 4 → ℕ} (h : Row.tot (f τ).1 (f τ).2 ≤ 2 ^ 44) (i : Fin 4) : one (L.gRP f τ i) ≤ 2 ^ 68 := by
  obtain ⟨⟨x, wc, y⟩, -⟩ := row_le h
  have hk := hS.k
  have k1 : L.k ≤ 3000 := by omega
  have k2 : L.kc ≤ 3000 := by omega
  have nB : L.nB ≤ 3000000 := by
    rw [nB_eq]
    calc _ ≤ 1000 * 3000 := Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
      _ = 3000000 := by norm_num
  have nA : L.nA ≤ 6000000 := by rw [nA_eq]; omega
  rw [gRP, map_gR]
  fin_cases i <;> simp only [gR, Bds.map, Row.map, bP, rowP, one_pp, eval_C, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  · calc _ ≤ 2 ^ 44 * 1000000 + 2 ^ 44 * 6000000 + 2 ^ 44 * (3000 * 1000) := by gcongr
      _ ≤ 2 ^ 68 := by norm_num
  · calc _ ≤ 2 ^ 44 * 1000000 + 2 ^ 44 * 6000000 := by gcongr
      _ ≤ 2 ^ 68 := by norm_num
  · calc _ ≤ 2 ^ 44 * 3000000 + 2 ^ 44 * 1000000 := by gcongr
      _ ≤ 2 ^ 68 := by norm_num
  · calc _ ≤ 2 ^ 44 * 3000000 := by gcongr
      _ ≤ 2 ^ 68 := by norm_num

theorem wE_le {al be : ℕ} (ha : al ≤ 128) (hb : be ≤ 128) {ε : Fin 4 → ℕ} (hε : ε ∈ fty) : wE al be ε ≤ 2 ^ 42 := by
  have h5 := sum_eq_five ε hε
  rw [Fin.sum_univ_four] at h5
  calc wE al be ε ≤ 120 * (128 ^ (ε 0 + ε 1) * 128 ^ (ε 2 + ε 3)) := by
        unfold wE; exact Nat.mul_le_mul (multE_le ε hε) (Nat.mul_le_mul (Nat.pow_le_pow_left ha _) (Nat.pow_le_pow_left hb _))
    _ = 120 * 128 ^ 5 := by rw [← pow_add]; congr 2; omega
    _ ≤ 2 ^ 42 := by norm_num

theorem one_f1P (hS : L.Small) {ε : Fin 4 → ℕ} (hε : ε ∈ fty) : one (L.f1P ε) ≤ 2 ^ 93 := by
  have hn := hS.n
  have ha := hS.al
  have n1 : L.n1 + L.n1' ≤ 2 ^ 40 := by omega
  have n2 : L.n2 + L.n2' ≤ 2 ^ 40 := by omega
  have w1 := wE_le (al := L.al1) (be := L.be1) (by omega) (by omega) hε
  have w2 := wE_le (al := L.al2) (be := L.be2) (by omega) (by omega) hε
  simp only [f1P, map_mul, map_add, one_pp, eval_C]
  calc _ ≤ 1024 * (2 ^ 40 * 2 ^ 42 + 2 ^ 40 * 2 ^ 42) := by gcongr
    _ ≤ 2 ^ 93 := by norm_num

theorem one_JP : one JP = 4 := by simp [JP]

end Leaf

end PowersFive.Low
