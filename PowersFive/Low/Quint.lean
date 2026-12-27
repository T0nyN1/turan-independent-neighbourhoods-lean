import PowersFive.Low.Lift

/-!
# The last step of the checker: a quintic form in the weights of the atoms

`last_sound`: if the bit test succeeds, then `Σ_ε q_ε(θ, α) u ^ ε ≥ (2 ^ 120 + sg) N ^ 5` for all points of the box, where `q_ε` is the interpolation of the four
corner values and `u` are the weights of the atoms times `N = 2097152000`.
-/

namespace PowersFive.Low

open Finset PowersFive.Dual MvPolynomial Kron Turan5.Checker

/-! ## Degrees -/

/-- Bounds for the degrees. -/
def DegLe (d : Fin 4 → ℕ) (P : MvPolynomial (Fin 4) ℕ) : Prop := ∀ i, degreeOf i P ≤ d i

theorem DegLe.mono {d d' : Fin 4 → ℕ} {P : MvPolynomial (Fin 4) ℕ} (h : DegLe d P) (hd : ∀ i, d i ≤ d' i) : DegLe d' P := fun i => (h i).trans (hd i)

theorem DegLe.add {d : Fin 4 → ℕ} {P Q : MvPolynomial (Fin 4) ℕ} (h : DegLe d P) (h' : DegLe d Q) : DegLe d (P + Q) := fun i =>
  (degreeOf_add_le i P Q).trans (max_le (h i) (h' i))

theorem DegLe.mul {d d' : Fin 4 → ℕ} {P Q : MvPolynomial (Fin 4) ℕ} (h : DegLe d P) (h' : DegLe d' Q) : DegLe (d + d') (P * Q) := fun i =>
  (degreeOf_mul_le i P Q).trans (Nat.add_le_add (h i) (h' i))

theorem DegLe.pow {d : Fin 4 → ℕ} {P : MvPolynomial (Fin 4) ℕ} (h : DegLe d P) (n : ℕ) : DegLe (n • d) (P ^ n) := fun i =>
  (degreeOf_pow_le i P n).trans (Nat.mul_le_mul_left n (h i))

theorem DegLe.C (d : Fin 4 → ℕ) (c : ℕ) : DegLe d (C c) := fun i => by rw [degreeOf_C]; exact Nat.zero_le _

theorem DegLe.one (d : Fin 4 → ℕ) : DegLe d 1 := fun i => by rw [← C_1, degreeOf_C]; exact Nat.zero_le _

theorem DegLe.X {d : Fin 4 → ℕ} {j : Fin 4} (h : 1 ≤ d j) : DegLe d (X j) := fun i => by
  classical
  rw [degreeOf_X]; split_ifs with hi
  · rw [hi]; exact h
  · exact Nat.zero_le _

theorem DegLe.sum {ι : Type*} {s : Finset ι} {d : Fin 4 → ℕ} {f : ι → MvPolynomial (Fin 4) ℕ} (h : ∀ j ∈ s, DegLe d (f j)) : DegLe d (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, ← C_0]; exact DegLe.C _ _
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem DegLe.inBox {D d : Fin 4 → ℕ} {P : MvPolynomial (Fin 4) ℕ} (h : DegLe d P) (hd : ∀ i, d i < D i) : InBox D P :=
  inBox_of_degree fun i => (h i).trans_lt (hd i)

/-! ## The Horner form -/

/-- The monomial of a type. -/
def mon {R : Type*} [CommSemiring R] (u : Fin 4 → R) (ε : Fin 4 → ℕ) : R := ∏ i, u i ^ ε i

set_option maxHeartbeats 1000000 in
theorem ev_eq (c : ℕ → ℕ) (u : Fin 4 → ℕ) (k : ℕ → Bool) : ev c (u 0) (u 1) (u 2) (u 3) k = k (fty.map fun ε => c (idx ε) * mon u ε).sum := by
  have h : fty.map idx = List.range 56 := by decide +kernel
  have h' : (fty.map fun ε => c (idx ε) * mon u ε) = List.zipWith (fun i ε => c i * mon u ε) (List.range 56) fty := by
    rw [← h, List.zipWith_map_left, List.zipWith_self]
  rw [h', show List.range 56 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35,
    36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55] from rfl]
  unfold ev
  simp only [force_eq, Nat.add_eq, Nat.mul_eq]
  refine congrArg k ?_
  simp only [fty, List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil, mon, Fin.prod_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-! ## Corner values -/

/-- The polynomial with the corner values as coefficients. -/
noncomputable def Quad.pol (q : Quad) : MvPolynomial (Fin 4) ℕ := C q.a + C q.b * X 0 + (C q.c * X 1 + C q.d * (X 0 * X 1))

/-- The interpolation of the corner values. -/
def Quad.int (q : Quad) (θ α : ℝ) : ℝ := (1 - θ) * (1 - α) * q.a + θ * (1 - α) * q.b + ((1 - θ) * α * q.c + θ * α * q.d)

/-- The sum of the corner values. -/
def Quad.sum (q : Quad) : ℕ := q.a + q.b + (q.c + q.d)

theorem Quad.pk_eq (q : Quad) : q.pk = q.a + q.b * 2 ^ 320 + (q.c * 2 ^ 960 + q.d * 2 ^ 1280) := by
  unfold Quad.pk
  rw [Nat.add_eq, Nat.add_eq, Nat.add_eq, shl, shl, shl]

/-- The box of degrees `θ, α, ζ, τ` and the point where the numbers are values of polynomials. -/
def D2 : Fin 4 → ℕ := ![3, 7, 6, 6]

theorem stride2 : stride D2 = ![1, 3, 21, 126] := by
  funext i; fin_cases i <;> rfl

theorem degLe_quad (q : Quad) : DegLe ![1, 1, 0, 0] q.pol := by
  have h0 : DegLe ![1, 1, 0, 0] (X 0) := DegLe.X (by simp)
  have h1 : DegLe ![1, 1, 0, 0] (X 1) := DegLe.X (by simp)
  have h2 : DegLe ![1, 1, 0, 0] (X 0 * X 1) := by
    refine ((DegLe.X (d := ![1, 0, 0, 0]) (j := 0) (by simp)).mul (DegLe.X (d := ![0, 1, 0, 0]) (j := 1) (by simp))).mono fun i => ?_
    fin_cases i <;> simp
  have hc : ∀ c {P : MvPolynomial (Fin 4) ℕ}, DegLe ![1, 1, 0, 0] P → DegLe ![1, 1, 0, 0] (C c * P) := fun c P hP =>
    ((DegLe.C 0 c).mul hP).mono fun i => by simp
  exact ((DegLe.C _ _).add (hc _ h0)).add ((hc _ h1).add (hc _ h2))

/-! ## The weights as polynomials -/

namespace Leaf

variable (L : Leaf)

/-- `1000 b`. -/
noncomputable def bp : MvPolynomial (Fin 4) ℕ := C (1000 - L.a0) + C (1000 - L.a1) * X 1
noncomputable def zp : MvPolynomial (Fin 4) ℕ := C L.z0 + C L.z1 * X 2
noncomputable def zq : MvPolynomial (Fin 4) ℕ := C (1024 - L.z0) + C (1024 - L.z1) * X 2
noncomputable def tp : MvPolynomial (Fin 4) ℕ := C L.t0 + C L.t1 * X 3
noncomputable def op : MvPolynomial (Fin 4) ℕ := C 2048 * (1 + X 3)

/-- The corner values of the first weight. -/
def u0c (a z t : ℕ) : ℕ := a * 2097152 - (1000 - a) * z * t

/-- The four weights. -/
noncomputable def up : Fin 4 → MvPolynomial (Fin 4) ℕ :=
  ![C (u0c L.a0 L.z0 L.t0) + C (u0c L.a1 L.z0 L.t0) * X 1 + (C (u0c L.a0 L.z1 L.t0) + C (u0c L.a1 L.z1 L.t0) * X 1) * X 2 +
      ((C (u0c L.a0 L.z0 L.t1) + C (u0c L.a1 L.z0 L.t1) * X 1) + (C (u0c L.a0 L.z1 L.t1) + C (u0c L.a1 L.z1 L.t1) * X 1) * X 2) * X 3,
    L.bp * L.zp * L.tp, L.bp * L.zp * op, L.bp * L.zq * op]

/-- The box is ordered, and `X ≥ 0`. -/
structure Box : Prop where
  a : L.a0 ≤ L.a1
  a' : L.a1 ≤ 1000
  z : L.z0 ≤ L.z1
  z' : L.z1 ≤ 1024
  t : L.t0 ≤ L.t1
  nn : (1000 - L.a0) * L.z1 * L.t1 ≤ L.a0 * 2097152

variable {L}

theorem u0c_add {a z t : ℕ} (h : (1000 - a) * z * t ≤ a * 2097152) : u0c a z t + (1000 - a) * z * t = a * 2097152 := Nat.sub_add_cancel h

theorem Box.le (h : L.Box) {a z t : ℕ} (ha : L.a0 ≤ a) (hz : z ≤ L.z1) (ht : t ≤ L.t1) : (1000 - a) * z * t ≤ a * 2097152 :=
  (Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le_sub_left ha _) hz) ht).trans (h.nn.trans (Nat.mul_le_mul_right _ ha))

theorem Box.up01 (h : L.Box) : L.up 0 + L.up 1 = (C L.a0 + C L.a1 * X 1) * (C 1024 * (1 + X 2)) * op := by
  have e : ∀ a z t : ℕ, L.a0 ≤ a → z ≤ L.z1 → t ≤ L.t1 → (C (u0c a z t) : MvPolynomial (Fin 4) ℕ) + C (1000 - a) * C z * C t = C a * C 1024 * C 2048 := by
    intro a z t ha hz ht
    rw [← C_mul, ← C_mul, ← C_add, u0c_add (h.le ha hz ht), ← C_mul, ← C_mul, show a * 2097152 = a * 1024 * 2048 by ring]
  have h1 := e _ _ _ le_rfl h.z h.t
  have h2 := e _ _ _ h.a h.z h.t
  have h3 := e _ _ _ le_rfl le_rfl h.t
  have h4 := e _ _ _ h.a le_rfl h.t
  have h5 := e _ _ _ le_rfl h.z le_rfl
  have h6 := e _ _ _ h.a h.z le_rfl
  have h7 := e _ _ _ le_rfl le_rfl le_rfl
  have h8 := e _ _ _ h.a le_rfl le_rfl
  calc L.up 0 + L.up 1 = (C (u0c L.a0 L.z0 L.t0) + C (1000 - L.a0) * C L.z0 * C L.t0) + (C (u0c L.a1 L.z0 L.t0) + C (1000 - L.a1) * C L.z0 * C L.t0) * X 1 +
        ((C (u0c L.a0 L.z1 L.t0) + C (1000 - L.a0) * C L.z1 * C L.t0) + (C (u0c L.a1 L.z1 L.t0) + C (1000 - L.a1) * C L.z1 * C L.t0) * X 1) * X 2 +
        (((C (u0c L.a0 L.z0 L.t1) + C (1000 - L.a0) * C L.z0 * C L.t1) + (C (u0c L.a1 L.z0 L.t1) + C (1000 - L.a1) * C L.z0 * C L.t1) * X 1) +
        ((C (u0c L.a0 L.z1 L.t1) + C (1000 - L.a0) * C L.z1 * C L.t1) + (C (u0c L.a1 L.z1 L.t1) + C (1000 - L.a1) * C L.z1 * C L.t1) * X 1) * X 2) * X 3 := by
        simp only [up, bp, zp, tp, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    _ = (C L.a0 + C L.a1 * X 1) * (C 1024 * (1 + X 2)) * op := by rw [h1, h2, h3, h4, h5, h6, h7, h8]; unfold op; ring

theorem Box.up_sum (h : L.Box) : ∑ i, L.up i = C 2097152000 * ((1 + X 1) * (1 + X 2) * (1 + X 3)) := by
  have e : ∀ x n : ℕ, x ≤ n → (C x : MvPolynomial (Fin 4) ℕ) + C (n - x) = C n := fun x n hx => by rw [← C_add, Nat.add_sub_cancel' hx]
  have h1 := e _ _ (h.a.trans h.a')
  have h2 := e _ _ h.a'
  have h3 := e _ _ (h.z.trans h.z')
  have h4 := e _ _ h.z'
  have h5 : L.up 2 + L.up 3 = L.bp * (C 1024 * (1 + X 2)) * op := by
    calc L.up 2 + L.up 3 = L.bp * ((C L.z0 + C (1024 - L.z0)) + (C L.z1 + C (1024 - L.z1)) * X 2) * op := by
          simp only [up, zp, zq, Matrix.cons_val]; ring
      _ = L.bp * (C 1024 * (1 + X 2)) * op := by rw [h3, h4]; ring
  rw [Fin.sum_univ_four, h.up01, add_assoc, h5]
  calc (C L.a0 + C L.a1 * X 1) * (C 1024 * (1 + X 2)) * op + L.bp * (C 1024 * (1 + X 2)) * op = ((C L.a0 + C (1000 - L.a0)) + (C L.a1 + C (1000 - L.a1)) * X 1) * (C 1024 * (1 + X 2)) * op := by unfold bp; ring
    _ = C 2097152000 * ((1 + X 1) * (1 + X 2) * (1 + X 3)) := by
      have h6 : (C 2097152000 : MvPolynomial (Fin 4) ℕ) = C 1000 * C 1024 * C 2048 := by rw [← C_mul, ← C_mul]; norm_num
      rw [h1, h2, h6]; unfold op; ring

theorem degLe_up (L : Leaf) (i : Fin 4) : DegLe ![0, 1, 1, 1] (L.up i) := by
  have x1 : ∀ x y : ℕ, DegLe ![0, 1, 0, 0] (C x + C y * X 1) := fun x y =>
    (DegLe.C _ _).add (((DegLe.C 0 _).mul (DegLe.X (d := ![0, 1, 0, 0]) (j := 1) (by simp))).mono fun i => by simp)
  have x2 : ∀ x y : ℕ, DegLe ![0, 0, 1, 0] (C x + C y * X 2) := fun x y =>
    (DegLe.C _ _).add (((DegLe.C 0 _).mul (DegLe.X (d := ![0, 0, 1, 0]) (j := 2) (by simp))).mono fun i => by simp)
  have x3 : ∀ x y : ℕ, DegLe ![0, 0, 0, 1] (C x + C y * X 3) := fun x y =>
    (DegLe.C _ _).add (((DegLe.C 0 _).mul (DegLe.X (d := ![0, 0, 0, 1]) (j := 3) (by simp))).mono fun i => by simp)
  have o : DegLe ![0, 0, 0, 1] op := by
    have := x3 2048 2048
    unfold op; rwa [mul_add, mul_one]
  have tri : ∀ {P Q R : MvPolynomial (Fin 4) ℕ}, DegLe ![0, 1, 0, 0] P → DegLe ![0, 0, 1, 0] Q → DegLe ![0, 0, 0, 1] R → DegLe ![0, 1, 1, 1] (P * Q * R) :=
    fun hP hQ hR => ((hP.mul hQ).mul hR).mono fun i => by fin_cases i <;> simp
  have X2 : DegLe ![0, 0, 1, 0] (X 2 : MvPolynomial (Fin 4) ℕ) := DegLe.X (by simp)
  have X3 : DegLe ![0, 0, 0, 1] (X 3 : MvPolynomial (Fin 4) ℕ) := DegLe.X (by simp)
  have two : ∀ x y z w : ℕ, DegLe ![0, 1, 1, 0] (C x + C y * X 1 + (C z + C w * X 1) * X 2) := fun x y z w =>
    ((x1 x y).mono fun i => by fin_cases i <;> simp).add (((x1 z w).mul X2).mono fun i => by fin_cases i <;> simp)
  fin_cases i
  · exact ((two _ _ _ _).mono fun i => by fin_cases i <;> simp).add (((two _ _ _ _).mul X3).mono fun i => by fin_cases i <;> simp)
  · exact tri (x1 _ _) (x2 _ _) (x3 _ _)
  · exact tri (x1 _ _) (x2 _ _) o
  · exact tri (x1 _ _) (x2 _ _) o

/-! ## The kernel test -/

/-- The point where the packed numbers are the values of polynomials. -/
def pt : Fin 4 → ℕ := fun i => (2 ^ (319 + 1)) ^ stride D2 i

theorem pt0 : pt 0 = 2 ^ 320 := by rw [pt, stride2]; exact pow_one _
theorem pt1 : pt 1 = 2 ^ 960 := by rw [pt, stride2]; exact (pow_mul 2 320 3).symm
theorem pt2 : pt 2 = 2 ^ 6720 := by rw [pt, stride2]; exact (pow_mul 2 320 21).symm
theorem pt3 : pt 3 = 2 ^ 40320 := by rw [pt, stride2]; exact (pow_mul 2 320 126).symm

theorem topk (n N : ℕ) (hN : N = 320 * n) : Nat.mul (Nat.pow 2 319) (Nat.div (Nat.pred (Nat.pow 2 N)) (Nat.pred (Nat.pow 2 320))) = num (2 ^ (319 + 1)) (fun _ => 2 ^ 319) n := by
  have h := Nat.geomSum_eq (m := 2 ^ (319 + 1)) (by rw [Nat.pow_succ]; have : 0 < 2 ^ 319 := by positivity
                                                    omega) n
  subst hN
  rw [num, ← mul_sum, h, ← pow_mul]
  rfl

theorem top2_eq : top2 = num (2 ^ (319 + 1)) (fun _ => 2 ^ 319) (size D2) := by
  rw [show size D2 = 756 by decide]
  unfold top2
  have h := topk 756 241920 (by norm_num)
  convert h using 1

/-- The form as a polynomial. -/
noncomputable def form (L : Leaf) (q : (Fin 4 → ℕ) → MvPolynomial (Fin 4) ℕ) : MvPolynomial (Fin 4) ℕ := ∑ ε ∈ fty.toFinset, q ε * mon L.up ε

/-- The right side as a polynomial. -/
noncomputable def low (L : Leaf) : MvPolynomial (Fin 4) ℕ :=
  (C (2 ^ 120) * (1 + X 0) + (C L.sg + C L.sg' * X 0)) * C (2097152000 ^ 5) * (((1 + X 1) * (1 + X 2) * (1 + X 3)) ^ 5 * ((1 + X 0) * (1 + X 1)))

theorem map_mon {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (u : Fin 4 → R) (ε : Fin 4 → ℕ) : φ (mon u ε) = mon (fun i => φ (u i)) ε := by
  simp only [mon, map_prod, map_pow]

theorem degLe_mon (L : Leaf) {ε : Fin 4 → ℕ} (h : ε ∈ fty) : DegLe ![0, 5, 5, 5] (mon L.up ε) := by
  have h5 := sum_eq_five ε h
  have : ∀ s : Finset (Fin 4), DegLe ((∑ i ∈ s, ε i) • ![0, 1, 1, 1]) (∏ i ∈ s, L.up i ^ ε i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [prod_empty]; exact DegLe.one _
    | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha, add_smul]
      exact ((degLe_up L a).pow _).mul ih
  refine (this univ).mono fun i => ?_
  rw [h5]
  fin_cases i <;> simp

theorem stride2' : stride D2 = ![1, 3, 21, 126] := stride2

theorem inBox_form (L : Leaf) {q : (Fin 4 → ℕ) → MvPolynomial (Fin 4) ℕ} (hq : ∀ ε ∈ fty, DegLe ![2, 1, 0, 0] (q ε)) : InBox D2 (form L q) := by
  refine DegLe.inBox (d := ![2, 6, 5, 5]) (DegLe.sum fun ε hε => ?_) fun i => by fin_cases i <;> simp [D2]
  exact ((hq ε (List.mem_toFinset.1 hε)).mul (degLe_mon L (List.mem_toFinset.1 hε))).mono fun i => by fin_cases i <;> simp

theorem inBox_low (L : Leaf) : InBox D2 (low L) := by
  have x : ∀ (d : Fin 4 → ℕ) (j : Fin 4), 1 ≤ d j → DegLe d (1 + X j) := fun d j h => (DegLe.one _).add (DegLe.X h)
  refine DegLe.inBox (d := ![2, 6, 5, 5]) ?_ fun i => by fin_cases i <;> simp [D2]
  have h1 := ((((x ![0, 1, 0, 0] 1 (by simp)).mul (x ![0, 0, 1, 0] 2 (by simp))).mul (x ![0, 0, 0, 1] 3 (by simp))).pow 5).mul
    ((x ![1, 0, 0, 0] 0 (by simp)).mul (x ![0, 1, 0, 0] 1 (by simp)))
  have h2 : DegLe ![1, 0, 0, 0] (C (2 ^ 120) * (1 + X 0) + (C L.sg + C L.sg' * X 0) : MvPolynomial (Fin 4) ℕ) :=
    (((DegLe.C 0 _).mul (x ![1, 0, 0, 0] 0 (by simp))).mono fun i => by simp).add ((DegLe.C _ _).add
      (((DegLe.C 0 _).mul (DegLe.X (d := ![1, 0, 0, 0]) (j := 0) (by simp))).mono fun i => by simp))
  exact ((h2.mul (DegLe.C 0 _)).mul h1).mono fun i => by fin_cases i <;> simp

theorem one_form (h : L.Box) (q : (Fin 4 → ℕ) → MvPolynomial (Fin 4) ℕ) (hq : ∑ ε ∈ fty.toFinset, eval (fun _ => 1) (q ε) ≤ 2 ^ 140) : eval (fun _ => 1) (form L q) < 2 ^ 319 := by
  have h1 : ∀ i, eval (fun _ => 1) (L.up i) ≤ 2 ^ 34 := fun i => by
    have h2 := congrArg (eval fun _ => (1 : ℕ)) h.up_sum
    simp only [map_sum, map_mul, map_add, eval_C, eval_X, map_one] at h2
    have h3 := single_le_sum (f := fun i => eval (fun _ => (1 : ℕ)) (L.up i)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    simp only [h2] at h3
    exact h3.trans (by norm_num)
  have h2 : ∀ ε ∈ fty, eval (fun _ => 1) (mon L.up ε) ≤ 2 ^ 170 := fun ε hε => by
    rw [map_mon, mon]
    calc _ ≤ ∏ i, (2 ^ 34) ^ ε i := prod_le_prod fun i _ => Nat.pow_le_pow_left (h1 i) _
      _ = 2 ^ 170 := by rw [prod_pow_eq_pow_sum, sum_eq_five ε hε, ← pow_mul]
  calc eval (fun _ => 1) (form L q) ≤ ∑ ε ∈ fty.toFinset, eval (fun _ => 1) (q ε) * 2 ^ 170 := by
        rw [form, map_sum]
        exact sum_le_sum fun ε hε => by rw [map_mul]; exact Nat.mul_le_mul_left _ (h2 ε (List.mem_toFinset.1 hε))
    _ ≤ 2 ^ 140 * 2 ^ 170 := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ hq
    _ < 2 ^ 319 := by rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by norm_num)

theorem one_low (h : L.sg + L.sg' ≤ 2 ^ 40) : eval (fun _ => 1) (low L) < 2 ^ 319 := by
  have h1 : eval (fun _ => 1) (low L) = (2 ^ 121 + (L.sg + L.sg')) * 2097152000 ^ 5 * 2 ^ 17 := by
    rw [low]; simp only [map_mul, map_add, map_pow, eval_C, eval_X, map_one]; ring
  rw [h1]
  calc _ ≤ (2 ^ 121 + 2 ^ 40) * 2097152000 ^ 5 * 2 ^ 17 := by gcongr
    _ < 2 ^ 319 := by decide +kernel

theorem eval_up (h : L.Box) : eval pt (L.up 1) = (1000 - L.a0 + (1000 - L.a1) * pt 1) * (L.z0 + L.z1 * pt 2) * (L.t0 + L.t1 * pt 3) ∧
    eval pt (L.up 2) = (1000 - L.a0 + (1000 - L.a1) * pt 1) * (L.z0 + L.z1 * pt 2) * (2048 * (1 + pt 3)) ∧
    eval pt (L.up 3) = (1000 - L.a0 + (1000 - L.a1) * pt 1) * (1024 - L.z0 + (1024 - L.z1) * pt 2) * (2048 * (1 + pt 3)) ∧
    eval pt (L.up 0) = (L.a0 + L.a1 * pt 1) * (1024 * (1 + pt 2)) * (2048 * (1 + pt 3)) - eval pt (L.up 1) := by
  have h1 := congrArg (eval pt) h.up01
  refine ⟨?_, ?_, ?_, Nat.eq_sub_of_add_eq ?_⟩
  · simp [up, bp, zp, tp]
  · simp [up, bp, zp, op]
  · simp [up, bp, zq, op]
  · rw [map_add] at h1
    rw [h1]
    simp [op]

theorem pr_eq (x x' : ℕ) : pr x x' = x + x' * pt 0 := by
  unfold pr
  rw [Nat.add_eq, shl, pt0]

theorem eval_pol (q : Quad) : eval pt q.pol = q.pk := by
  rw [Quad.pk_eq]
  simp only [Quad.pol, map_add, map_mul, eval_C, eval_X, pt0, pt1, ← pow_add]

theorem ones5_eq : ones5 = ((1 + pt 1) * (1 + pt 2) * (1 + pt 3)) ^ 5 * ((1 + pt 0) * (1 + pt 1)) := by
  rw [pt0, pt1, pt2, pt3]
  decide +kernel

/-- What the test says about the coefficients. -/
theorem last_coeff {Kt : ℕ} {q : (Fin 4 → ℕ) → MvPolynomial (Fin 4) ℕ} (hd : ∀ ε ∈ fty, DegLe ![2, 1, 0, 0] (q ε))
    (hq : ∀ ε ∈ fty, Nat.mod (Nat.shiftRight Kt (Nat.mul 1920 (idx ε))) (Nat.pow 2 1920) = eval pt (q ε))
    (hs : ∑ ε ∈ fty.toFinset, eval (fun _ => 1) (q ε) ≤ 2 ^ 140) (hg : L.sg + L.sg' ≤ 2 ^ 40) (h : last L Kt = true) :
    L.Box ∧ ∀ m ∈ (low L).support, (low L).coeff m ≤ (form L q).coeff m := by
  unfold last at h
  obtain ⟨h1, h⟩ := bool_and h
  obtain ⟨h2, h3⟩ := bool_and h1
  obtain ⟨b1, b2⟩ := bool_and h2
  obtain ⟨h4, h5⟩ := bool_and h3
  obtain ⟨b3, b4⟩ := bool_and h4
  obtain ⟨b5, b6⟩ := bool_and h5
  have hB : L.Box := ⟨Nat.le_of_ble_eq_true b1, Nat.le_of_ble_eq_true b2, Nat.le_of_ble_eq_true b3, Nat.le_of_ble_eq_true b4, Nat.le_of_ble_eq_true b5,
    Nat.le_of_ble_eq_true b6⟩
  refine ⟨hB, ?_⟩
  obtain ⟨e1, e2, e3, e0⟩ := eval_up hB
  simp only [force_eq] at h
  have k1 : Nat.add (Nat.sub 1000 L.a0) (Nat.shiftLeft (Nat.sub 1000 L.a1) 960) = 1000 - L.a0 + (1000 - L.a1) * pt 1 := by rw [shl, pt1]; rfl
  have k2 : Nat.add L.z0 (Nat.shiftLeft L.z1 6720) = L.z0 + L.z1 * pt 2 := by rw [shl, pt2]; rfl
  have k3 : Nat.add L.t0 (Nat.shiftLeft L.t1 40320) = L.t0 + L.t1 * pt 3 := by rw [shl, pt3]; rfl
  have k4 : Nat.mul 2048 (Nat.succ (Nat.pow 2 40320)) = 2048 * (1 + pt 3) := by rw [pt3, add_comm, Nat.mul_eq, Nat.succ_eq_add_one, Nat.pow_eq]
  have k5 : Nat.add (Nat.sub 1024 L.z0) (Nat.shiftLeft (Nat.sub 1024 L.z1) 6720) = 1024 - L.z0 + (1024 - L.z1) * pt 2 := by rw [shl, pt2]; rfl
  have k6 : Nat.add L.a0 (Nat.shiftLeft L.a1 960) = L.a0 + L.a1 * pt 1 := by rw [shl, pt1]; rfl
  have k7 : Nat.mul 1024 (Nat.succ (Nat.pow 2 6720)) = 1024 * (1 + pt 2) := by rw [pt2, add_comm, Nat.mul_eq, Nat.succ_eq_add_one, Nat.pow_eq]
  simp only [k1, k2, k3, k4, k5, k6, k7] at h
  simp only [Nat.mul_eq, Nat.sub_eq] at h
  rw [← e2, ← e3, ← e1, ← e0, ev_eq (u := fun i => eval pt (L.up i))] at h
  have h7 := Nat.eq_of_beq_eq_true h
  have h8 : (fty.map fun ε => Nat.mod (Nat.shiftRight Kt (Nat.mul 1920 (idx ε))) (Nat.pow 2 1920) * mon (fun i => eval pt (L.up i)) ε).sum = eval pt (form L q) := by
    rw [form, map_sum, ← List.sum_toFinset _ fty_nodup]
    refine sum_congr rfl fun ε hε => ?_
    rw [hq ε (List.mem_toFinset.1 hε), map_mul, map_mon]
  have h9 : Nat.mul (Nat.mul (Nat.add (Nat.mul (Nat.pow 2 120) (Nat.succ (Nat.pow 2 320))) (pr L.sg L.sg')) (Nat.pow 2097152000 5)) ones5 = eval pt (low L) := by
    have e320 : Nat.succ (Nat.pow 2 320) = 1 + pt 0 := by rw [pt0, add_comm, Nat.succ_eq_add_one, Nat.pow_eq]
    rw [ones5_eq, pr_eq, e320, low]
    simp only [map_mul, map_add, map_pow, eval_C, eval_X, map_one, Nat.mul_eq, Nat.add_eq, Nat.pow_eq]
  simp only [Nat.mul_eq] at h7 h8 h9
  rw [h8, h9, top2_eq] at h7
  exact coeff_le' (inBox_low L) (inBox_form L hd) (coeff_lt (one_low hg)) (coeff_lt (one_form hB q hs)) h7

/-! ## Real points -/

/-- The point of the interval with the parameter `t`. -/
def mix (x y : ℕ) (t : ℝ) : ℝ := (1 - t) * x + t * y

/-- `1000 b` for the parameter `α`. -/
def bR (L : Leaf) (α : ℝ) : ℝ := 1000 - mix L.a0 L.a1 α

/-- The weights of the atoms times `2097152000`. -/
def uR (L : Leaf) (α ζ τ : ℝ) : Fin 4 → ℝ :=
  ![mix L.a0 L.a1 α * 2097152 - L.bR α * mix L.z0 L.z1 ζ * mix L.t0 L.t1 τ, L.bR α * mix L.z0 L.z1 ζ * mix L.t0 L.t1 τ, L.bR α * mix L.z0 L.z1 ζ * 2048,
    L.bR α * (1024 - mix L.z0 L.z1 ζ) * 2048]

theorem up_one (L : Leaf) : L.up 1 = L.bp * L.zp * L.tp := rfl
theorem up_two (L : Leaf) : L.up 2 = L.bp * L.zp * op := rfl
theorem up_three (L : Leaf) : L.up 3 = L.bp * L.zq * op := rfl

theorem mon_smul (c : ℝ) (u : Fin 4 → ℝ) {ε : Fin 4 → ℕ} (h : ε ∈ fty) : mon (fun i => c * u i) ε = c ^ 5 * mon u ε := by
  simp only [mon, mul_pow, prod_mul_distrib]
  rw [prod_pow_eq_pow_sum, sum_eq_five ε h]

theorem cancel (K : ℝ) {d0 d1 d2 d3 g0 g1 g2 g3 : ℝ} (h0 : d0 * g0 = 1) (h1 : d1 * g1 = 1) (h2 : d2 * g2 = 1) (h3 : d3 * g3 = 1) :
    d0 * d1 * (d1 * d2 * d3) ^ 5 * (K * ((g1 * g2 * g3) ^ 5 * (g0 * g1))) = K := by
  calc _ = K * ((d1 * g1) ^ 6 * (d2 * g2) ^ 5 * (d3 * g3) ^ 5 * (d0 * g0)) := by ring
    _ = K := by rw [h0, h1, h2, h3]; ring

/-- The value of a polynomial at the point with the parameters `θ`, `α`; `s = θ / (1 - θ)`. -/
noncomputable def ph (θ α : ℝ) : MvPolynomial (Fin 4) ℕ →+* ℝ := eval₂Hom (Nat.castRingHom ℝ) ![θ / (1 - θ), α / (1 - α), 0, 0]

theorem ph_C (θ α : ℝ) (n : ℕ) : ph θ α (C n) = n := by simp [ph]
theorem ph_zero (θ α : ℝ) : ph θ α (X 0) = θ / (1 - θ) := by simp [ph]
theorem ph_one (θ α : ℝ) : ph θ α (X 1) = α / (1 - α) := by simp [ph]

theorem ph_quad {θ α : ℝ} (hθ : θ < 1) (hα : α < 1) (q : Quad) : (1 - θ) * (1 - α) * ph θ α q.pol = q.int θ α := by
  have h1 : (1 - θ) * (θ / (1 - θ)) = θ := mul_div_cancel₀ _ (by linarith)
  have h2 : (1 - α) * (α / (1 - α)) = α := mul_div_cancel₀ _ (by linarith)
  simp only [Quad.pol, Quad.int, map_add, map_mul, ph_C, ph_zero, ph_one]
  linear_combination (q.b * (1 - α) + q.d * (1 - α) * (α / (1 - α))) * h1 + (q.c * (1 - θ) + q.d * θ) * h2

theorem ph_flat {θ α : ℝ} {P : MvPolynomial (Fin 4) ℕ} (h : DegLe ![2, 1, 0, 0] P) {s : Fin 4 → ℝ} (h0 : s 0 = θ / (1 - θ)) (h1 : s 1 = α / (1 - α)) :
    eval₂ (Nat.castRingHom ℝ) s P = ph θ α P := by
  change _ = eval₂ _ _ P
  rw [eval₂_eq', eval₂_eq']
  refine sum_congr rfl fun m hm => ?_
  have e2 : m 2 = 0 := Nat.le_zero.1 ((monomial_le_degreeOf 2 hm).trans (h 2))
  have e3 : m 3 = 0 := Nat.le_zero.1 ((monomial_le_degreeOf 3 hm).trans (h 3))
  rw [Fin.prod_univ_four, Fin.prod_univ_four, e2, e3, h0, h1]
  simp

/-- The left side of the last inequality at a point. -/
def lowR (L : Leaf) (θ : ℝ) : ℝ := ((1 - θ) * (2 ^ 120 + L.sg) + θ * (2 ^ 120 + L.sg')) * 2097152000 ^ 5

theorem inside (hB : L.Box) {q : (Fin 4 → ℕ) → MvPolynomial (Fin 4) ℕ} (hd : ∀ ε ∈ fty, DegLe ![2, 1, 0, 0] (q ε))
    (h : ∀ m ∈ (low L).support, (low L).coeff m ≤ (form L q).coeff m) {v : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ v i) (h1 : ∀ i, v i < 1) :
    L.lowR (v 0) ≤ ∑ ε ∈ fty.toFinset, (1 - v 0) ^ 2 * (1 - v 1) * ph (v 0) (v 1) (q ε) * mon (L.uR (v 1) (v 2) (v 3)) ε := by
  have hd' : ∀ i, 0 < 1 - v i := fun i => sub_pos.2 (h1 i)
  obtain ⟨s, hs⟩ : ∃ s : Fin 4 → ℝ, ∀ i, s i = v i / (1 - v i) := ⟨_, fun _ => rfl⟩
  have hs1 : ∀ i, (1 - v i) * s i = v i := fun i => by rw [hs, mul_div_cancel₀ _ (hd' i).ne']
  have key := real_le h (s := s) fun i => by rw [hs]; exact div_nonneg (h0 i) (hd' i).le
  let φ := eval₂Hom (Nat.castRingHom ℝ) s
  have fC : ∀ n : ℕ, φ (C n) = n := fun n => by simp [φ]
  have fX : ∀ i, φ (X i) = s i := fun i => by simp [φ]
  change φ (low L) ≤ φ (form L q) at key
  set c := (1 - v 1) * (1 - v 2) * (1 - v 3) with hc
  have hc0 : 0 < c := mul_pos (mul_pos (hd' 1) (hd' 2)) (hd' 3)
  have ea := hB.a.trans hB.a'
  have ez := hB.z.trans hB.z'
  have hbz : ∀ x y : ℕ, (1 - v 1) * (1 - v 2) * (φ L.bp * ((x : ℝ) + y * s 2)) = L.bR (v 1) * mix x y (v 2) := fun x y => by
    simp only [bp, bR, mix, map_add, map_mul, fC, fX, Nat.cast_sub ea, Nat.cast_sub hB.a']
    push_cast
    linear_combination (((1000 : ℝ) - L.a1) * ((1 - v 2) * (x + y * s 2))) * hs1 1 + ((1 - v 1) * (1000 - L.a0) + v 1 * (1000 - L.a1)) * y * hs1 2
  have e2 : ∀ i, c * φ (L.up i) = L.uR (v 1) (v 2) (v 3) i := by
    have h3 : c * φ (L.up 1) = L.bR (v 1) * mix L.z0 L.z1 (v 2) * mix L.t0 L.t1 (v 3) := by
      have := hbz L.z0 L.z1
      calc c * φ (L.up 1) = ((1 - v 1) * (1 - v 2) * (φ L.bp * ((L.z0 : ℝ) + L.z1 * s 2))) * ((1 - v 3) * (L.t0 + L.t1 * s 3)) := by
            simp only [up_one, zp, tp, map_add, map_mul, fC, fX, hc]; ring
        _ = L.bR (v 1) * mix L.z0 L.z1 (v 2) * mix L.t0 L.t1 (v 3) := by
            rw [this]; unfold mix; linear_combination (L.bR (v 1) * ((1 - v 2) * L.z0 + v 2 * L.z1) * L.t1) * hs1 3
    have h4 : c * φ (L.up 0) + c * φ (L.up 1) = mix L.a0 L.a1 (v 1) * 2097152 := by
      rw [← mul_add, ← map_add, hB.up01]
      simp only [op, map_add, map_mul, fC, fX, map_one, hc, mix]
      push_cast
      have g1 : (1 - v 2) * (1 + s 2) = 1 := by linear_combination hs1 2
      have g2 : (1 - v 3) * (1 + s 3) = 1 := by linear_combination hs1 3
      calc _ = ((1 - v 1) * L.a0 + ((1 - v 1) * s 1) * L.a1) * 2097152 * ((1 - v 2) * (1 + s 2)) * ((1 - v 3) * (1 + s 3)) := by ring
        _ = _ := by rw [g1, g2, hs1]; ring
    have h5 : c * φ (L.up 2) = L.bR (v 1) * mix L.z0 L.z1 (v 2) * 2048 := by
      have := hbz L.z0 L.z1
      calc c * φ (L.up 2) = ((1 - v 1) * (1 - v 2) * (φ L.bp * ((L.z0 : ℝ) + L.z1 * s 2))) * (2048 * ((1 - v 3) * (1 + s 3))) := by
            simp only [up_two, zp, op, map_add, map_mul, fC, fX, map_one, hc]; push_cast; ring
        _ = L.bR (v 1) * mix L.z0 L.z1 (v 2) * 2048 := by
            rw [this]; linear_combination (L.bR (v 1) * mix L.z0 L.z1 (v 2) * 2048) * hs1 3
    have h6 : c * φ (L.up 3) = L.bR (v 1) * (1024 - mix L.z0 L.z1 (v 2)) * 2048 := by
      have := hbz (1024 - L.z0) (1024 - L.z1)
      calc c * φ (L.up 3) = ((1 - v 1) * (1 - v 2) * (φ L.bp * (((1024 - L.z0 : ℕ) : ℝ) + (1024 - L.z1 : ℕ) * s 2))) * (2048 * ((1 - v 3) * (1 + s 3))) := by
            simp only [up_three, zq, op, map_add, map_mul, fC, fX, map_one, hc]; push_cast; ring
        _ = L.bR (v 1) * (1024 - mix L.z0 L.z1 (v 2)) * 2048 := by
            rw [this]; unfold mix; rw [Nat.cast_sub ez, Nat.cast_sub hB.z']; push_cast
            linear_combination (L.bR (v 1) * ((1 - v 2) * (1024 - L.z0) + v 2 * (1024 - L.z1)) * 2048) * hs1 3
    intro i
    fin_cases i
    · change c * φ (L.up 0) = mix L.a0 L.a1 (v 1) * 2097152 - L.bR (v 1) * mix L.z0 L.z1 (v 2) * mix L.t0 L.t1 (v 3)
      linarith
    · exact h3
    · exact h5
    · exact h6
  have e3 : (1 - v 0) * ((1 - v 0) * (1 - v 1) * c ^ 5 * φ (low L)) = L.lowR (v 0) := by
    have g0 : φ (low L) = (((2 ^ 120 : ℕ) : ℝ) * (1 + s 0) + (L.sg + L.sg' * s 0)) * ((2097152000 ^ 5 : ℕ) : ℝ) *
        (((1 + s 1) * (1 + s 2) * (1 + s 3)) ^ 5 * ((1 + s 0) * (1 + s 1))) := by
      rw [low]
      simp only [map_mul, map_pow (φ), map_add, map_one, fX, fC]
    rw [g0]
    have g : ∀ i, (1 - v i) * (1 + s i) = 1 := fun i => by linear_combination hs1 i
    rw [hc, cancel _ (g 0) (g 1) (g 2) (g 3), lowR]
    push_cast
    linear_combination (((2 : ℝ) ^ 120 + L.sg') * 2097152000 ^ 5) * hs1 0
  have e4 : (1 - v 0) * ((1 - v 0) * (1 - v 1) * c ^ 5 * φ (form L q)) =
      ∑ ε ∈ fty.toFinset, (1 - v 0) ^ 2 * (1 - v 1) * ph (v 0) (v 1) (q ε) * mon (L.uR (v 1) (v 2) (v 3)) ε := by
    rw [form, map_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun ε hε => ?_
    have hε := List.mem_toFinset.1 hε
    rw [map_mul, map_mon, ← funext e2, mon_smul c (fun i => φ (L.up i)) hε, ← ph_flat (hd ε hε) (hs 0) (hs 1)]
    change _ = (1 - v 0) ^ 2 * (1 - v 1) * φ (q ε) * _
    ring
  rw [← e3, ← e4]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key (mul_nonneg (mul_nonneg (hd' 0).le (hd' 1).le) (pow_nonneg hc0.le 5))) (hd' 0).le

theorem cont_uR (L : Leaf) (α : ℝ) (i : Fin 4) : Continuous fun p : ℝ × ℝ => L.uR α p.1 p.2 i := by
  have h1 : Continuous fun p : ℝ × ℝ => mix L.z0 L.z1 p.1 := by unfold mix; fun_prop
  have h2 : Continuous fun p : ℝ × ℝ => mix L.t0 L.t1 p.2 := by unfold mix; fun_prop
  fin_cases i
  · exact continuous_const.sub ((continuous_const.mul h1).mul h2)
  · exact (continuous_const.mul h1).mul h2
  · exact (continuous_const.mul h1).mul continuous_const
  · exact (continuous_const.mul (continuous_const.sub h1)).mul continuous_const

theorem cont_mon (L : Leaf) (α : ℝ) (ε : Fin 4 → ℕ) : Continuous fun p : ℝ × ℝ => mon (L.uR α p.1 p.2) ε := by
  unfold mon
  exact continuous_finsetProd _ fun i _ => (cont_uR L α i).pow (ε i)

theorem le_closed {F : ℝ → ℝ → ℝ} (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2) {K : ℝ} (h : ∀ x y, 0 ≤ x → 0 ≤ y → x < 1 → y < 1 → K ≤ F x y) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx1 : x ≤ 1) (hy1 : y ≤ 1) : K ≤ F x y := by
  have ht : Filter.Tendsto (fun r : ℝ => F (r * x) (r * y)) (nhdsWithin 1 (Set.Iio 1)) (nhds (F x y)) := by
    have hc : Continuous fun r : ℝ => (r * x, r * y) := by fun_prop
    have h2 := (hF.comp hc).tendsto 1
    simp only [Function.comp_def, one_mul] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  have : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), r ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  filter_upwards [this] with r hr
  exact h _ _ (mul_nonneg hr.1.le hx) (mul_nonneg hr.1.le hy) (by nlinarith [hr.1, hr.2]) (by nlinarith [hr.1, hr.2])

/-- What the last step of the checker proves: `θ, α < 1`, and `ζ`, `τ` in the closed interval. -/
theorem last_sound {Kt : ℕ} {q : (Fin 4 → ℕ) → MvPolynomial (Fin 4) ℕ} (hd : ∀ ε ∈ fty, DegLe ![2, 1, 0, 0] (q ε))
    (hq : ∀ ε ∈ fty, Nat.mod (Nat.shiftRight Kt (Nat.mul 1920 (idx ε))) (Nat.pow 2 1920) = eval pt (q ε))
    (hs : ∑ ε ∈ fty.toFinset, eval (fun _ => 1) (q ε) ≤ 2 ^ 140) (hg : L.sg + L.sg' ≤ 2 ^ 40) (h : last L Kt = true) :
    L.Box ∧ ∀ θ α ζ τ : ℝ, 0 ≤ θ → θ < 1 → 0 ≤ α → α < 1 → 0 ≤ ζ → ζ ≤ 1 → 0 ≤ τ → τ ≤ 1 →
      L.lowR θ ≤ ∑ ε ∈ fty.toFinset, (1 - θ) ^ 2 * (1 - α) * ph θ α (q ε) * mon (L.uR α ζ τ) ε := by
  obtain ⟨hB, h1⟩ := last_coeff hd hq hs hg h
  refine ⟨hB, fun θ α ζ τ hθ hθ1 hα hα1 hζ hζ1 hτ hτ1 => ?_⟩
  refine le_closed (F := fun ζ τ => ∑ ε ∈ fty.toFinset, (1 - θ) ^ 2 * (1 - α) * ph θ α (q ε) * mon (L.uR α ζ τ) ε) ?_ ?_ hζ hτ hζ1 hτ1
  · exact continuous_finsetSum _ fun ε _ => continuous_const.mul (cont_mon L α ε)
  · intro x y hx hy hx1 hy1
    exact inside hB hd h1 (v := ![θ, α, x, y]) (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)

end Leaf

end PowersFive.Low
