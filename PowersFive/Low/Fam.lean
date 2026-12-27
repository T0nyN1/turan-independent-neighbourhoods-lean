import PowersFive.Low.Split

/-!
# The accumulated sums as families of polynomials
-/

namespace PowersFive.Low

open Finset PowersFive.Dual MvPolynomial Kron Turan5.Checker

section
variable {R S : Type*} [CommSemiring R] [CommSemiring S]

def Bds.map (φ : R →+* S) (b : Bds R) : Bds S := ⟨φ b.m0, φ b.m1, φ b.m2, φ b.m3, φ b.A1, φ b.B1, φ b.A2, φ b.B2, φ b.A3, φ b.B3, φ b.A4, φ b.B4, φ b.k, φ b.kc,
  φ b.nA, φ b.nB⟩

def Row.map (φ : R →+* S) (r : Row R) : Row S := ⟨φ r.x, φ r.wc, φ r.y, φ r.v0, φ r.v1, φ r.v2, φ r.v3, φ r.v4⟩

theorem map_gU (φ : R →+* S) (b : Bds R) (C P : R) (r : Row R) (i : Fin 4) : φ (gU b C P r i) = gU (b.map φ) (φ C) (φ P) (r.map φ) i := by
  fin_cases i <;> simp [gU, Bds.map, Row.map]

theorem map_gN (φ : R →+* S) (b : Bds R) (r : Row R) (i : Fin 4) : φ (gN b r i) = gN (b.map φ) (r.map φ) i := by
  have h1 : φ 1000 = 1000 := map_ofNat φ 1000
  fin_cases i <;> simp [gN, Bds.map, Row.map, h1]

theorem map_gR (φ : R →+* S) (b : Bds R) (r : Row R) (i : Fin 4) : φ (gR b r i) = gR (b.map φ) (r.map φ) i := by
  have h1 : φ 1000 = 1000 := map_ofNat φ 1000
  have h2 : φ 1000000 = 1000000 := map_ofNat φ 1000000
  fin_cases i <;> simp [gR, Bds.map, Row.map, h1, h2]

end

/-- The polynomial with the values `x`, `x'` for `θ = 0`, `θ = 1`. -/
noncomputable def pp (x x' : ℕ) : MvPolynomial (Fin 4) ℕ := C x + C x' * X 0

/-- `(1 + s) (1 + α)`. -/
noncomputable def JP : MvPolynomial (Fin 4) ℕ := (1 + X 0) * (1 + X 1)

noncomputable def rowP (r r' : Row ℕ) : Row (MvPolynomial (Fin 4) ℕ) :=
  ⟨pp r.x r'.x, pp r.wc r'.wc, pp r.y r'.y, pp r.v0 r'.v0, pp r.v1 r'.v1, pp r.v2 r'.v2, pp r.v3 r'.v3, pp r.v4 r'.v4⟩

theorem eval_pp (x x' : ℕ) : eval pk1 (pp x x') = pr x x' := by
  rw [Leaf.pr_eq, ← pk1_zero]; simp [pp]

theorem eval_qpol (q : Quad) : eval pk1 q.pol = q.pk := by
  rw [← Leaf.eval_pol, Quad.pol]
  simp only [map_add, map_mul, eval_C, eval_X, pk1_zero, pk1_one]

theorem one_pp (x x' : ℕ) : eval (fun _ => 1) (pp x x') = x + x' := by simp [pp]

theorem one_pol (q : Quad) : eval (fun _ => 1) q.pol = q.sum := by simp [Quad.pol, Quad.sum]

theorem degLe_pp (x x' : ℕ) : DegLe ![1, 0, 0, 0] (pp x x') :=
  (DegLe.C _ _).add (((DegLe.C 0 _).mul (DegLe.X (d := ![1, 0, 0, 0]) (j := 0) (by simp))).mono fun i => by simp)

theorem degLe_JP : DegLe ![1, 1, 0, 0] JP := by
  have h0 : DegLe ![1, 0, 0, 0] (1 + X 0 : MvPolynomial (Fin 4) ℕ) := (DegLe.one _).add (DegLe.X (by simp))
  have h1 : DegLe ![0, 1, 0, 0] (1 + X 1 : MvPolynomial (Fin 4) ℕ) := (DegLe.one _).add (DegLe.X (by simp))
  exact (h0.mul h1).mono fun i => by fin_cases i <;> simp

theorem eval_JP : eval pk1 JP = J1 := by
  unfold J1
  rw [JP, Nat.mul_eq, Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.pow_eq, Nat.pow_eq, ← Leaf.pt0, ← Leaf.pt1, ← pk1_zero, ← pk1_one]
  simp only [map_mul, map_add, map_one, eval_X, add_comm]

/-! ## The value of a family -/

/-- The packed number of a family. -/
noncomputable def val (p : Fam) : ℕ := eval pk1 (pack p)

theorem val_eq (p : Fam) : val p = (fty.map fun ε => eval pk1 (p ε) * 2 ^ (1920 * idx ε)).sum := by
  have h : ∀ ε, pk1 2 ^ idx ε = 2 ^ (1920 * idx ε) := fun ε => by
    rw [pk1_two, ← pow_mul, ← pow_mul]
    exact congrArg (fun e => 2 ^ e) (by ring)
  rw [val, eval_pack, ← List.sum_toFinset _ fty_nodup]
  exact sum_congr rfl fun ε _ => by rw [h]

theorem val_add (p q : Fam) : val (fun ε => p ε + q ε) = val p + val q := by rw [val, pack_add, map_add]; rfl

theorem val_mul (c : MvPolynomial (Fin 4) ℕ) (p : Fam) : val (fun ε => c * p ε) = eval pk1 c * val p := by rw [val, pack_mul, map_mul]; rfl

theorem val_hat {g : (Fin 4 → ℕ) → Fin 4 → MvPolynomial (Fin 4) ℕ} {gn : (Fin 4 → ℕ) → Fin 4 → ℕ} (h : ∀ τ i, eval pk1 (g τ i) = gn τ i) :
    (tys.map fun τ => sh τ (gn τ)).sum = val (hat g) := by
  rw [val_eq]
  have h1 : ∀ ε, eval pk1 (hat g ε) = hat gn ε := fun ε => by rw [hat_map]; simp only [h]
  simp only [h1]
  exact lift_shift gn fun ε => 2 ^ (1920 * idx ε)

theorem val_const {n : ℕ} (c : (Fin 4 → ℕ) → ℕ) (h : n = (fty.map fun ε => c ε * 2 ^ (1920 * idx ε)).sum) : n = val fun ε => C (c ε) := by
  rw [val_eq, h]; simp only [eval_C]

/-! ## The constants -/

theorem onesE_eq : onesE = val fun ε => C (multE ε) := val_const _ (by decide +kernel)
theorem ei0_eq : ei0 = val fun ε => C (multE ε * ε 0 / 5) := val_const _ (by decide +kernel)
theorem ei1_eq : ei1 = val fun ε => C (multE ε * ε 1 / 5) := val_const _ (by decide +kernel)
theorem ei2_eq : ei2 = val fun ε => C (multE ε * ε 2 / 5) := val_const _ (by decide +kernel)
theorem ei3_eq : ei3 = val fun ε => C (multE ε * ε 3 / 5) := val_const _ (by decide +kernel)

theorem cst0_eq : cst0 = (fty.map fun ε => (if ε 0 + ε 1 = 0 then multE ε else 0) * 2 ^ (1920 * idx ε)).sum := by decide +kernel
theorem cst1_eq : cst1 = (fty.map fun ε => (if ε 0 + ε 1 = 1 then multE ε else 0) * 2 ^ (1920 * idx ε)).sum := by decide +kernel
theorem cst2_eq : cst2 = (fty.map fun ε => (if ε 0 + ε 1 = 2 then multE ε else 0) * 2 ^ (1920 * idx ε)).sum := by decide +kernel
theorem cst3_eq : cst3 = (fty.map fun ε => (if ε 0 + ε 1 = 3 then multE ε else 0) * 2 ^ (1920 * idx ε)).sum := by decide +kernel
theorem cst4_eq : cst4 = (fty.map fun ε => (if ε 0 + ε 1 = 4 then multE ε else 0) * 2 ^ (1920 * idx ε)).sum := by decide +kernel
theorem cst5_eq : cst5 = (fty.map fun ε => (if ε 0 + ε 1 = 5 then multE ε else 0) * 2 ^ (1920 * idx ε)).sum := by decide +kernel

/-- `multE ε * om ^ ε`. -/
def wE (al be : ℕ) (ε : Fin 4 → ℕ) : ℕ := multE ε * (al ^ (ε 0 + ε 1) * be ^ (ε 2 + ε 3))

theorem wt_eq (al be : ℕ) : wt al be = val fun ε => C (wE al be ε) := by
  refine val_const _ ?_
  unfold wt
  simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq]
  rw [cst0_eq, cst1_eq, cst2_eq, cst3_eq, cst4_eq, cst5_eq]
  simp only [← List.sum_map_mul_left, ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun ε hε => ?_)
  have h5 := sum_eq_five ε hε
  rw [Fin.sum_univ_four] at h5
  obtain ⟨n, hn⟩ : ∃ n, n = ε 0 + ε 1 := ⟨_, rfl⟩
  have h2 : ε 2 + ε 3 = 5 - n := by omega
  have h3 : n ≤ 5 := by omega
  rw [wE, h2, ← hn]
  interval_cases n <;> simp <;> ring

/-- The polynomial with all coefficients `1`. -/
noncomputable def ones6 : MvPolynomial (Fin 4) ℕ := (1 + X 0 + X 0 ^ 2) * (1 + X 1)

theorem nocc_eq : nocc = val fun ε => ones6 * C (if occ ε then 0 else 2 ^ 200) := by
  have h : eval pk1 ones6 = (1 + 2 ^ 320 + (2 ^ 320) ^ 2) * (1 + 2 ^ 960) := by
    simp only [ones6, map_mul, map_add, map_pow, map_one, eval_X, pk1_zero, pk1_one, Leaf.pt0, Leaf.pt1]
  rw [val_mul, h, ← val_const (n := (fty.map fun ε => (if occ ε then 0 else 2 ^ 200) * 2 ^ (1920 * idx ε)).sum) _ rfl]
  decide +kernel

end PowersFive.Low
