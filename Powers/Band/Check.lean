import Powers.Adm.Check
import Powers.Band.Poly
import Powers.Band.Real
import Powers.Band.Reduce

/-!
# The checker for one cell `[r₀, r₁] × [a₀, a₁]`, `r = p - 1`, and its soundness

The first variable of the polynomials is the position of `a` in the cell, the second one the position of `r` (or `v` in `three`), the
third one the position of `Z` or `u`. `r₀, r₁` are hundredths, `f₀ = y₀ / b` and `f₁ = y₁ / b` as well; all other numbers are millionths.
-/

namespace Powers.Band

open Powers.AdmPart (pw pw_sound pw_sound_low)

structure Cell where
  r0 : ℕ
  r1 : ℕ
  a0 : ℕ
  a1 : ℕ
  f0 : ℕ
  f1 : ℕ
  n2 : ℕ
  au : ℕ
  am : ℕ
  ac : ℕ
  K0 : ℕ
  u0 : ℕ
  u1 : ℕ
  K1 : ℕ
  v0 : ℕ
  v1 : ℕ
  k1 : ℕ
  w0 : ℕ
  w1 : ℕ
  d00 : ℕ
  d01 : ℕ
  d10 : ℕ
  d11 : ℕ
  p1 : ℕ
  p2 : ℕ
  q1 : ℕ
  q2 : ℕ
  L00 : ℕ
  L01 : ℕ
  L10 : ℕ
  L11 : ℕ

/-! ## The polynomials -/

def one' : D := cst 1 0
def tY : D := linY 0 0 1
def bil (x00 x01 x10 x11 : ℕ) : D := linX 6 x00 x01 * (one' - tY) + linX 6 x10 x11 * tY

def qqD (a B : D) : D := a - (one' - a) * B
def DKD (a B y₁ : D) : D := (a - y₁) * (qqD a B + cst 33 2 * B * a) - qqD a B * (one' - a)
def DGD (a B y₁ v Z : D) : D := qqD a B * Z - (a - y₁) * (cst 33 2 * B * (Z + (cst 2 0 * a - one') * v) + qqD a B * v)
def E3D (a B y₁ v Z : D) : D :=
  cst 3 0 * ((a - Z - (cst 2 0 * a - one') * v) * (a - Z - (cst 2 0 * a - one') * v) * Z * (DKD a B y₁ + cst 2 0 * DGD a B y₁ v Z) -
    a * a * (one' - a) * DGD a B y₁ v Z) + qqD a B * Z * Z * Z * (one' - v) * (a - y₁)
def T1D (a δ Z : D) : D := cst 2 0 * a - one' + δ * (a - cst 2 0 * (a - Z))
def V0D (a δ Z : D) : D :=
  cst 3 0 * a * (one' - a) * (a - δ * (a - Z)) - cst 3 0 * (a - Z) * Z * T1D a δ Z + (one' - a) * (one' - a) * (one' - a) - Z * Z * Z
def V1D (a δ Z : D) : D := cst 3 0 * Z * T1D a δ Z + cst 6 0 * (a - Z) * Z * (one' - δ) - cst 3 0 * a * (one' - a) * (one' - δ)
def V2D (a δ M y₁ u : D) : D :=
  cst 3 0 * a * (one' - a) * M - cst 3 0 * (u * (a - y₁)) * (one' - a - u * (one' - a - y₁)) *
      (M - (one' - δ) * (one' - u * (a - y₁) - (one' - a - u * (one' - a - y₁))) - δ * (one' - a - (one' - a - u * (one' - a - y₁)))) +
    (one' - a) * (one' - a) * (one' - a) -
    (one' - a - u * (one' - a - y₁)) * (one' - a - u * (one' - a - y₁)) * (one' - a - u * (one' - a - y₁))

/-- `x ^ (r / 100) ≤ U`, multiplied by the denominators -/
def upD (a U : D) (au r K : ℕ) : D :=
  if Nat.ble r 100 then
    U * a * (one' - cst au 6) - cst K 6 * ((one' - cst r 2) * a * (one' - cst au 6) + cst r 2 * (one' - a) * cst au 6)
  else U * a * a * (one' - cst au 6) -
    cst K 6 * ((one' - cst (r - 100) 2) * a * (one' - cst au 6) + cst (r - 100) 2 * (one' - a) * cst au 6) * (one' - a)

/-- `W ≤ x ^ (r / 100)`, multiplied by the denominators -/
def lowD (a W : D) (am r k : ℕ) : D :=
  cst k 6 * ((one' + cst r 2) * (one' - a) * cst am 6 - cst r 2 * (one' - cst am 6) * a) - W * (one' - a) * cst am 6

def Cell.a (c : Cell) : D := linX 6 c.a0 c.a1
def Cell.r (c : Cell) : D := linY 2 c.r0 c.r1
def Cell.U (c : Cell) : D := linX 6 c.u0 c.u1
def Cell.V (c : Cell) : D := linX 6 c.v0 c.v1
def Cell.W (c : Cell) : D := linX 6 c.w0 c.w1
def Cell.d (c : Cell) : D := bil c.d00 c.d01 c.d10 c.d11
def Cell.L (c : Cell) : D := bil c.L00 c.L01 c.L10 c.L11
def Cell.y0 (c : Cell) : D := cst c.f0 2 * (one' - c.a)
def Cell.y1 (c : Cell) : D := cst c.f1 2 * (one' - c.a)
/-- the position between `y₀` and `b` -/
def Cell.Z (c : Cell) : D := c.y0 + (one' - c.a - c.y0) * linZ 0 0 1
/-- the position below the segment -/
def Cell.Z3 (c : Cell) : D := linZ 0 0 1 * (c.y1 + tY * (one' - c.a - c.y1))

def LamD (c : Cell) : D :=
  ((cst 3 0 * cst c.ac 6 * cst c.ac 6 * (one' - cst c.ac 6) + (one' - cst c.ac 6) * (one' - cst c.ac 6) * (one' - cst c.ac 6)) * cst c.ac 6 *
      ((cst (c.r1 + 5) 2 - c.r) * cst c.p1 6 - (cst c.r1 2 - c.r) * cst c.p2 6) +
    (cst c.ac 6 * cst c.ac 6 * cst c.ac 6 + cst 3 0 * cst c.ac 6 * (one' - cst c.ac 6) * (one' - cst c.ac 6)) * (one' - cst c.ac 6) *
      ((cst (c.r1 + 5) 2 - c.r) * cst c.q1 6 - (cst c.r1 2 - c.r) * cst c.q2 6)) * (cst c.am 6 - c.r * (c.a - cst c.am 6)) -
    cst c.am 6 * (cst (c.r1 + 5) 2 - cst c.r1 2) * c.L

/-! ## The checks -/

/-- Comparisons of the numbers. -/
def Cell.side (c : Cell) : Bool :=
  Nat.blt c.r0 c.r1 && Nat.blt 0 c.r0 && Nat.ble c.r1 150 && Nat.blt c.a0 c.a1 && Nat.ble 500000 c.a0 && Nat.ble c.a1 800000 &&
  Nat.ble c.f0 90 && Nat.ble c.f1 90 && Nat.blt 0 c.n2 && Nat.beq (c.n2 * (1000 / c.n2)) 1000 &&
  Nat.blt 0 c.au && Nat.blt c.au 1000000 && Nat.ble 500000 c.am && Nat.blt c.am 1000000 && Nat.blt 0 c.ac && Nat.blt c.ac 1000000 &&
  Nat.blt 0 c.d01 && Nat.blt 0 c.d11 && Nat.blt c.d00 1000000 && Nat.blt c.d01 1000000 && Nat.blt c.d10 1000000 && Nat.blt c.d11 1000000 &&
  ((Nat.blt 500000 c.a0 && Nat.blt 0 c.d00 && Nat.blt 0 c.d10) || (Nat.beq c.a0 500000 && Nat.ble 501000 c.L00 && Nat.ble 501000 c.L10))

/-- `k / 10 ^ 6 ≤ (X / Y) ^ (r / 100)` -/
def pwL (X Y r k : ℕ) : Bool := Nat.ble (k ^ 100 * Y ^ r) (X ^ r * 1000000 ^ 100)
/-- `(X / Y) ^ (r / 100) ≤ k / 10 ^ 6` -/
def pwU (X Y r k : ℕ) : Bool := pw 100 r 1000000 X Y k

/-- The rational powers. -/
def Cell.pows (c : Cell) : Bool :=
  pwU (1000000 - c.au) c.au (if Nat.ble c.r0 100 then c.r0 else c.r0 - 100) c.K0 &&
  pwU (1000000 - c.au) c.au (if Nat.ble c.r1 100 then c.r1 else c.r1 - 100) c.K1 &&
  pwL (1000000 - c.am) c.am c.r1 c.k1 && pwL c.ac c.am c.r1 c.p1 && pwU c.ac c.am (c.r1 + 5) c.p2 &&
  pwL (1000000 - c.ac) c.am c.r1 c.q1 && pwU (1000000 - c.ac) c.am (c.r1 + 5) c.q2

/-- The bounds for `B`, `δ` and `Λ`. -/
def Cell.bounds (c : Cell) : Bool :=
  (upD c.a c.U c.au c.r0 c.K0).pos && (upD c.a c.V c.au c.r1 c.K1).pos && (lowD c.a c.W c.am c.r1 c.k1).pos &&
  (one' - (one' - tY) * c.U - tY * c.V - (cst 4 0 + c.r) * c.d).pos && (LamD c).pos

def Cell.small (c : Cell) : Bool := (cst 2 0 * c.a - one' - c.d * (c.a - c.y0)).pos
def Cell.corner (c : Cell) : Bool := (DKD c.a c.U c.y1).pos && (DKD c.a c.W c.y1).pos
def Cell.one (c : Cell) : Bool :=
  (c.L - cst 1 3 - V0D c.a c.d c.Z).pos &&
  ((one' - c.d) * (c.L - cst 1 3 - V0D c.a c.d c.Z) - c.d * (c.Z - c.y0) * V1D c.a c.d c.Z).pos
def Cell.two (c : Cell) : Bool :=
  (List.range c.n2).all fun i =>
    (c.L - cst 1 3 - V2D c.a c.d (c.a - c.d * (c.a - c.y0)) c.y1 (linZ 3 (i * (1000 / c.n2)) (i * (1000 / c.n2) + 1000 / c.n2))).pos
def Cell.three (c : Cell) : Bool := (E3D c.a c.U c.y1 tY c.Z3).pos && (E3D c.a c.W c.y1 tY c.Z3).pos

def Cell.ok (c : Cell) : Bool := c.side && c.pows && c.bounds && c.small && c.corner && c.one && c.two && c.three

/-- The cells of a row cover `a` from `A` to `E`. -/
def chain (r0 r1 : ℕ) : ℕ → List Cell → ℕ → Bool
  | A, [], E => Nat.beq A E
  | A, c :: l, E => Nat.beq c.r0 r0 && Nat.beq c.r1 r1 && Nat.beq c.a0 A && c.ok && chain r0 r1 c.a1 l E

def rowOK (r0 r1 : ℕ) (l : List Cell) : Bool := chain r0 r1 500000 l 722000

/-! ## Values -/

variable {x y z : ℝ}

theorem val_one : val x y z one' = 1 := by rw [one', val_cst]; norm_num
theorem val_two : val x y z (cst 2 0) = 2 := by rw [val_cst]; norm_num
theorem val_three : val x y z (cst 3 0) = 3 := by rw [val_cst]; norm_num
theorem val_four : val x y z (cst 4 0) = 4 := by rw [val_cst]; norm_num
theorem val_six : val x y z (cst 6 0) = 6 := by rw [val_cst]; norm_num
theorem val_33 : val x y z (cst 33 2) = 33 / 100 := by rw [val_cst]; norm_num
theorem val_tY : val x y z tY = y := by rw [tY, val_linY]; norm_num
theorem val_tZ : val x y z (linZ 0 0 1) = z := by rw [val_linZ]; norm_num
theorem val_eta : val x y z (cst 1 3) = 1 / 1000 := by rw [val_cst]; norm_num

theorem val_qq (a B : D) : val x y z (qqD a B) = qq (val x y z a) (val x y z B) := by
  simp only [qqD, qq, val_sub, val_mul, val_one]
theorem val_DK (a B y₁ : D) : val x y z (DKD a B y₁) = DK (val x y z a) (val x y z B) (val x y z y₁) := by
  simp only [DKD, DK, val_sub, val_add, val_mul, val_one, val_qq, val_33]
theorem val_DG (a B y₁ v Z : D) :
    val x y z (DGD a B y₁ v Z) = DG (val x y z a) (val x y z B) (val x y z y₁) (val x y z v) (val x y z Z) := by
  simp only [DGD, DG, val_sub, val_add, val_mul, val_one, val_two, val_qq, val_33]
theorem val_E3 (a B y₁ v Z : D) :
    val x y z (E3D a B y₁ v Z) = E3 (val x y z a) (val x y z B) (val x y z y₁) (val x y z v) (val x y z Z) := by
  simp only [E3D, E3, val_sub, val_add, val_mul, val_one, val_two, val_three, val_qq, val_DK, val_DG]
theorem val_T1 (a δ Z : D) : val x y z (T1D a δ Z) = T1 (val x y z a) (val x y z δ) (val x y z Z) := by
  simp only [T1D, T1, val_sub, val_add, val_mul, val_one, val_two]
theorem val_V0 (a δ Z : D) : val x y z (V0D a δ Z) = V0 (val x y z a) (val x y z δ) (val x y z Z) := by
  simp only [V0D, V0, val_sub, val_add, val_mul, val_one, val_three, val_T1]
theorem val_V1 (a δ Z : D) : val x y z (V1D a δ Z) = V1 (val x y z a) (val x y z δ) (val x y z Z) := by
  simp only [V1D, V1, val_sub, val_add, val_mul, val_one, val_three, val_six, val_T1]
theorem val_V2 (a δ M y₁ u : D) :
    val x y z (V2D a δ M y₁ u) = V2 (val x y z a) (val x y z δ) (val x y z M) (val x y z y₁) (val x y z u) := by
  simp only [V2D, V2, val_sub, val_add, val_mul, val_one, val_three]
theorem val_bil (x00 x01 x10 x11 : ℕ) : val x y z (bil x00 x01 x10 x11) =
    (x00 + x * ((x01 : ℝ) - x00)) / 10 ^ 6 * (1 - y) + (x10 + x * ((x11 : ℝ) - x10)) / 10 ^ 6 * y := by
  simp only [bil, val_sub, val_add, val_mul, val_one, val_tY, val_linX]

/-! ## Rational powers -/

theorem pwU_sound {X Y r k : ℕ} (hY : 0 < Y) (h : pwU X Y r k = true) : ((X : ℝ) / Y) ^ ((r : ℝ) / 100) ≤ (k : ℝ) / 10 ^ 6 := by
  have := pw_sound (by norm_num : 0 < 100) (by norm_num : 0 < 1000000) hY h
  norm_num at this ⊢; exact this

theorem pwL_sound {X Y r k : ℕ} (hY : 0 < Y) (h : pwL X Y r k = true) : (k : ℝ) / 10 ^ 6 ≤ ((X : ℝ) / Y) ^ ((r : ℝ) / 100) := by
  have h1 : k ^ 100 * Y ^ r ≤ X ^ r * 1000000 ^ 100 := Nat.le_of_ble_eq_true h
  have := pw_sound_low (by norm_num : 0 < 100) (by norm_num : 0 < 1000000) hY h1
  norm_num at this ⊢; exact this

theorem frac_eq {X Y : ℕ} : ((X : ℝ) / 10 ^ 6) / ((Y : ℝ) / 10 ^ 6) = (X : ℝ) / Y := by
  rw [div_div_div_cancel_right₀ (by norm_num)]

theorem compl_cast {X : ℕ} (h : X < 1000000) : ((1000000 - X : ℕ) : ℝ) / 10 ^ 6 = 1 - (X : ℝ) / 10 ^ 6 := by
  rw [Nat.cast_sub h.le]; push_cast; ring

theorem upD_sound {a U : D} {au r K : ℕ} (h0 : 0 < val x y z a) (h1 : val x y z a < 1) (hau : 0 < au) (hau1 : au < 1000000) (hr : r ≤ 200)
    (hK : pwU (1000000 - au) au (if Nat.ble r 100 then r else r - 100) K = true) (h : 0 ≤ val x y z (upD a U au r K)) :
    ((1 - val x y z a) / val x y z a) ^ ((r : ℝ) / 100) ≤ val x y z U := by
  set A := val x y z a
  set W := val x y z U
  have hb : 0 < 1 - A := by linarith
  have hx : 0 < (1 - A) / A := div_pos hb h0
  have hu0 : (0 : ℝ) < (au : ℝ) / 10 ^ 6 := by positivity
  have hu1 : (au : ℝ) / 10 ^ 6 < 1 := by rw [div_lt_one (by norm_num)]; exact_mod_cast hau1
  have hx0 : 0 < (1 - (au : ℝ) / 10 ^ 6) / ((au : ℝ) / 10 ^ 6) := div_pos (by linarith) hu0
  have hK' := pwU_sound hau hK
  rw [← frac_eq, compl_cast hau1] at hK'
  set u := (au : ℝ) / 10 ^ 6
  set k := (K : ℝ) / 10 ^ 6 with hk
  by_cases hr1 : Nat.ble r 100 = true
  · rw [ite_eq_left hr1] at hK'
    have hr2 : (r : ℝ) / 100 ≤ 1 := by
      rw [div_le_one (by norm_num)]; exact_mod_cast Nat.le_of_ble_eq_true hr1
    have h2 := pow_le_tangent hx hx0 (by positivity) hr2 hK'
    refine h2.trans ?_
    rw [upD, ite_eq_left hr1] at h
    simp only [val_sub, val_add, val_mul, val_one, val_cst] at h
    rw [show ((10 : ℝ) ^ 2) = 100 by norm_num] at h
    have h3 : k * (1 - (r : ℝ) / 100 + (r : ℝ) / 100 * ((1 - A) / A / ((1 - u) / u))) =
        k * ((1 - (r : ℝ) / 100) * A * (1 - u) + (r : ℝ) / 100 * (1 - A) * u) / (A * (1 - u)) := by
      have : 1 - u ≠ 0 := by linarith
      field_simp
    rw [h3, div_le_iff₀ (mul_pos h0 (by linarith))]
    change 0 ≤ W * A * (1 - u) - k * ((1 - (r : ℝ) / 100) * A * (1 - u) + (r : ℝ) / 100 * (1 - A) * u) at h
    linarith
  · rw [ite_eq_right hr1] at hK'
    have hr2 : 100 ≤ r := by
      by_contra h2
      exact hr1 (by rw [Nat.ble_eq]; omega)
    have hc : ((r - 100 : ℕ) : ℝ) / 100 = (r : ℝ) / 100 - 1 := by rw [Nat.cast_sub hr2]; push_cast; ring
    have hr3 : ((r - 100 : ℕ) : ℝ) / 100 ≤ 1 := by
      rw [div_le_one (by norm_num)]; exact_mod_cast (by omega : r - 100 ≤ 100)
    have h2 := pow_le_tangent hx hx0 (by positivity) hr3 hK'
    have h4 : ((1 - A) / A) ^ ((r : ℝ) / 100) = (1 - A) / A * ((1 - A) / A) ^ (((r - 100 : ℕ) : ℝ) / 100) := by
      rw [hc, Real.rpow_sub_one hx.ne']; field_simp
    rw [h4]
    refine (mul_le_mul_of_nonneg_left h2 hx.le).trans ?_
    rw [upD, ite_eq_right hr1] at h
    simp only [val_sub, val_add, val_mul, val_one, val_cst] at h
    rw [show ((10 : ℝ) ^ 2) = 100 by norm_num] at h
    generalize ((r - 100 : ℕ) : ℝ) / 100 = ρ at h
    have h3 : (1 - A) / A * (k * (1 - ρ + ρ * ((1 - A) / A / ((1 - u) / u)))) =
        k * ((1 - ρ) * A * (1 - u) + ρ * (1 - A) * u) * (1 - A) / (A * A * (1 - u)) := by
      have : 1 - u ≠ 0 := by linarith
      field_simp
    rw [h3, div_le_iff₀ (mul_pos (mul_pos h0 h0) (by linarith))]
    change 0 ≤ W * A * A * (1 - u) - k * ((1 - ρ) * A * (1 - u) + ρ * (1 - A) * u) * (1 - A) at h
    linarith

theorem lowD_sound {a W : D} {am r k : ℕ} (h0 : 0 < val x y z a) (h1 : val x y z a < 1) (ham : 0 < am) (ham1 : am < 1000000)
    (hK : pwL (1000000 - am) am r k = true) (h : 0 ≤ val x y z (lowD a W am r k)) :
    val x y z W ≤ ((1 - val x y z a) / val x y z a) ^ ((r : ℝ) / 100) := by
  set A := val x y z a
  set w := val x y z W
  have hb : 0 < 1 - A := by linarith
  have hx : 0 < (1 - A) / A := div_pos hb h0
  have hu0 : (0 : ℝ) < (am : ℝ) / 10 ^ 6 := by positivity
  have hu1 : (am : ℝ) / 10 ^ 6 < 1 := by rw [div_lt_one (by norm_num)]; exact_mod_cast ham1
  have hx0 : 0 < (1 - (am : ℝ) / 10 ^ 6) / ((am : ℝ) / 10 ^ 6) := div_pos (by linarith) hu0
  have hK' := pwL_sound ham hK
  rw [← frac_eq, compl_cast ham1] at hK'
  have h2 := le_pow hx hx0 (show 0 ≤ (r : ℝ) / 100 by positivity) (by positivity) hK'
  refine le_trans ?_ h2
  simp only [lowD, val_sub, val_add, val_mul, val_one, val_cst] at h
  rw [show ((10 : ℝ) ^ 2) = 100 by norm_num] at h
  generalize (am : ℝ) / 10 ^ 6 = u at *
  generalize (k : ℝ) / 10 ^ 6 = k' at *
  have h3 : k' * (1 + (r : ℝ) / 100 - (r : ℝ) / 100 * ((1 - u) / u / ((1 - A) / A))) =
      k' * ((1 + (r : ℝ) / 100) * (1 - A) * u - (r : ℝ) / 100 * (1 - u) * A) / ((1 - A) * u) := by
    field_simp
  rw [h3, le_div_iff₀ (mul_pos hb hu0)]
  linarith

theorem piece {n : ℕ} (hn : 0 < n) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : ∃ i < n, 0 ≤ u * n - i ∧ u * n - i ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases lt_or_ge ⌊u * n⌋₊ n with h | h
  · refine ⟨_, h, ?_, ?_⟩
    · have := Nat.floor_le (show 0 ≤ u * n by positivity); linarith
    · have := Nat.lt_floor_add_one (u * n); linarith
  · refine ⟨n - 1, by omega, ?_, ?_⟩
    · have h2 : (n : ℝ) ≤ u * n := (Nat.cast_le.2 h).trans (Nat.floor_le (by positivity))
      rw [Nat.cast_sub hn]; push_cast; linarith
    · have h2 := mul_le_mul_of_nonneg_right h1 hn'.le
      rw [Nat.cast_sub hn]; push_cast; linarith

/-! ## One cell -/

theorem and4 {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := Bool.and_eq_true_iff

theorem pos_of_blt {n : ℕ} (h : Nat.blt 0 n = true) : 0 < n := AdmPart.blt_iff.1 h

/-- the bilinear interpolation of numbers in `(0, 1)` -/
theorem bil_lt {x00 x01 x10 x11 : ℕ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) (h1 : x00 < 1000000) (h2 : x01 < 1000000)
    (h3 : x10 < 1000000) (h4 : x11 < 1000000) :
    0 ≤ val x y z (bil x00 x01 x10 x11) ∧ val x y z (bil x00 x01 x10 x11) < 1 := by
  rw [val_bil]
  have key : ∀ {m n : ℕ}, m < 1000000 → n < 1000000 → 0 ≤ ((m : ℝ) + x * ((n : ℝ) - m)) / 10 ^ 6 ∧
      ((m : ℝ) + x * ((n : ℝ) - m)) / 10 ^ 6 ≤ 999999 / 1000000 := by
    intro m n hm hn
    have hm' : (m : ℝ) ≤ 999999 := by exact_mod_cast Nat.le_of_lt_succ hm
    have hn' : (n : ℝ) ≤ 999999 := by exact_mod_cast Nat.le_of_lt_succ hn
    have e : (m : ℝ) + x * ((n : ℝ) - m) = (1 - x) * m + x * n := by ring
    have h5 := mul_le_mul_of_nonneg_left hm' (show 0 ≤ 1 - x by linarith)
    have h6 := mul_le_mul_of_nonneg_left hn' hx
    have h7 : 0 ≤ (1 - x) * (m : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have h8 : 0 ≤ x * (n : ℝ) := by positivity
    rw [e]
    constructor
    · positivity
    · rw [div_le_iff₀ (by norm_num)]; norm_num; linarith
  obtain ⟨a1, a2⟩ := key h1 h2
  obtain ⟨b1, b2⟩ := key h3 h4
  have h5 := mul_le_mul_of_nonneg_right a2 (show 0 ≤ 1 - y by linarith)
  have h6 := mul_le_mul_of_nonneg_right b2 hy
  have h7 := mul_nonneg a1 (show 0 ≤ 1 - y by linarith)
  have h8 := mul_nonneg b1 hy
  constructor <;> linarith

/-- the bilinear interpolation is positive away from `x = 0` -/
theorem bil_pos {x00 x01 x10 x11 : ℕ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) (h2 : 0 < x01) (h4 : 0 < x11)
    (h : 0 < x ∨ (0 < x00 ∧ 0 < x10)) : 0 < val x y z (bil x00 x01 x10 x11) := by
  rw [val_bil]
  have key : ∀ {m n : ℕ}, 0 < n → (0 < x ∨ 0 < m) → 0 < ((m : ℝ) + x * ((n : ℝ) - m)) / 10 ^ 6 := by
    intro m n hn hm
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have e : (m : ℝ) + x * ((n : ℝ) - m) = (1 - x) * m + x * n := by ring
    rw [e]
    refine div_pos ?_ (by norm_num)
    rcases hx.eq_or_lt with h0 | h0
    · have : 0 < m := hm.resolve_left (by rw [← h0]; exact lt_irrefl _)
      have : (0 : ℝ) < m := by exact_mod_cast this
      rw [← h0]; linarith
    · have h7 : 0 ≤ (1 - x) * (m : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      have h8 : 0 < x * (n : ℝ) := by positivity
      linarith
  have a1 := key (m := x00) h2 (h.imp_right And.left)
  have b1 := key (m := x10) h4 (h.imp_right And.right)
  rcases hy.eq_or_lt with h0 | h0
  · rw [← h0]; linarith
  · have h7 := mul_nonneg a1.le (show 0 ≤ 1 - y by linarith)
    have h8 := mul_pos b1 h0
    linarith

theorem cell_sound {c : Cell} (h : c.ok = true) {r a : ℝ} (hr0 : (c.r0 : ℝ) / 100 ≤ r) (hr1 : r ≤ (c.r1 : ℝ) / 100)
    (ha0 : (c.a0 : ℝ) / 10 ^ 6 ≤ a) (ha1 : a ≤ (c.a1 : ℝ) / 10 ^ 6) :
    ∃ B δ Λ y₀ y₁ m l₁ l₂ : ℝ, B * a ^ r = (1 - a) ^ r ∧ δ * (4 + r) ≤ 1 - B ∧ Λ * a ^ r ≤ 6 * lam 4 (1 + r) ∧ 0 ≤ l₁ ∧
      3 * l₁ ≤ (1 - 1 / 100) * B ∧ m ≤ 10 ∧ 0 ≤ l₂ ∧ l₂ ≤ 10 ∧ High.Good a B δ Λ y₀ y₁ m l₁ l₂ (1 / 1000) := by
  simp only [Cell.ok, and4] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hside, hpow⟩, hbd⟩, hsm⟩, hco⟩, hone⟩, htwo⟩, hthree⟩ := h
  simp only [Cell.side, and4, Bool.or_eq_true, AdmPart.ble_iff, AdmPart.blt_iff, AdmPart.beq_iff'] at hside
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩, s8⟩, s9⟩, s10⟩, s11⟩, s12⟩, s13⟩, s14⟩, s15⟩, s16⟩, s17⟩, s18⟩, s19⟩, s20⟩, s21⟩, s22⟩, s23⟩ := hside
  simp only [Cell.pows, and4] at hpow
  obtain ⟨⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩, w7⟩ := hpow
  simp only [Cell.bounds, and4] at hbd
  obtain ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩ := hbd
  simp only [Cell.corner, and4] at hco
  simp only [Cell.one, and4] at hone
  simp only [Cell.three, and4] at hthree
  -- the position in the cell
  have g1 : (0 : ℝ) < (c.a1 : ℝ) / 10 ^ 6 - (c.a0 : ℝ) / 10 ^ 6 := by
    have : (c.a0 : ℝ) < c.a1 := by exact_mod_cast s4
    have := div_lt_div_of_pos_right this (show (0 : ℝ) < 10 ^ 6 by norm_num)
    linarith
  have g2 : (0 : ℝ) < (c.r1 : ℝ) / 100 - (c.r0 : ℝ) / 100 := by
    have : (c.r0 : ℝ) < c.r1 := by exact_mod_cast s1
    have := div_lt_div_of_pos_right this (show (0 : ℝ) < 100 by norm_num)
    linarith
  obtain ⟨x, hx⟩ : ∃ x, x = (a - (c.a0 : ℝ) / 10 ^ 6) / ((c.a1 : ℝ) / 10 ^ 6 - (c.a0 : ℝ) / 10 ^ 6) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (r - (c.r0 : ℝ) / 100) / ((c.r1 : ℝ) / 100 - (c.r0 : ℝ) / 100) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact div_nonneg (by linarith) g1.le
  have hx1 : x ≤ 1 := by rw [hx]; exact (div_le_one g1).2 (by linarith)
  have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg (by linarith) g2.le
  have ht1 : t ≤ 1 := by rw [ht]; exact (div_le_one g2).2 (by linarith)
  have hxa : x * ((c.a1 : ℝ) / 10 ^ 6 - (c.a0 : ℝ) / 10 ^ 6) = a - (c.a0 : ℝ) / 10 ^ 6 := by rw [hx]; exact div_mul_cancel₀ _ g1.ne'
  have htr : t * ((c.r1 : ℝ) / 100 - (c.r0 : ℝ) / 100) = r - (c.r0 : ℝ) / 100 := by rw [ht]; exact div_mul_cancel₀ _ g2.ne'
  have va : ∀ y z, val x y z c.a = a := fun y z => by
    rw [Cell.a, val_linX]
    linear_combination hxa
  have vr : ∀ z, val x t z c.r = r := fun z => by
    rw [Cell.r, val_linY]
    linear_combination htr
  -- simple bounds
  have hr0' : 0 < r := by
    have : (0 : ℝ) < (c.r0 : ℝ) / 100 := by have : (0 : ℝ) < c.r0 := by exact_mod_cast s2
                                            positivity
    linarith
  have hr2 : r ≤ 3 / 2 := by
    have : (c.r1 : ℝ) ≤ 150 := by exact_mod_cast s3
    linarith
  have ha2 : 1 / 2 ≤ a := by
    have : (500000 : ℝ) ≤ c.a0 := by exact_mod_cast s5
    have := div_le_div_of_nonneg_right this (show (0 : ℝ) ≤ 10 ^ 6 by norm_num)
    norm_num at this ha0 ⊢; linarith
  have ha3 : a ≤ 4 / 5 := by
    have : (c.a1 : ℝ) ≤ 800000 := by exact_mod_cast s6
    have := div_le_div_of_nonneg_right this (show (0 : ℝ) ≤ 10 ^ 6 by norm_num)
    norm_num at this ha1 ⊢; linarith
  have hapos : 0 < a := by linarith
  have ha4 : a < 1 := by linarith
  have hxx : 0 < (1 - a) / a := div_pos (by linarith) hapos
  have hxx1 : (1 - a) / a ≤ 1 := (div_le_one hapos).2 (by linarith)
  -- the bounds for `B`
  obtain ⟨B, hB⟩ : ∃ B, B = ((1 - a) / a) ^ r := ⟨_, rfl⟩
  have hBpos : 0 < B := by rw [hB]; exact Real.rpow_pos_of_pos hxx r
  have hB1 : B ≤ 1 := by rw [hB]; exact Real.rpow_le_one hxx.le hxx1 hr0'.le
  obtain ⟨U, hU⟩ : ∃ U, U = val x t 0 c.U := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = val x t 0 c.V := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = val x t 0 c.W := ⟨_, rfl⟩
  have vU : ∀ y z, val x y z c.U = U := fun y z => by rw [hU, Cell.U, val_linX, val_linX]
  have vV : ∀ y z, val x y z c.V = V := fun y z => by rw [hV, Cell.V, val_linX, val_linX]
  have vW : ∀ y z, val x y z c.W = W := fun y z => by rw [hW, Cell.W, val_linX, val_linX]
  have pU : ((1 - a) / a) ^ ((c.r0 : ℝ) / 100) ≤ U := by
    have := upD_sound (x := x) (y := t) (z := 0) (a := c.a) (U := c.U) (by rw [va]; exact hapos) (by rw [va]; exact ha4) s11 s12 (by omega) w1
      (D.pos_sound b1 hx0 hx1 ht0 ht1 le_rfl zero_le_one)
    rwa [va, vU] at this
  have pV : ((1 - a) / a) ^ ((c.r1 : ℝ) / 100) ≤ V := by
    have := upD_sound (x := x) (y := t) (z := 0) (a := c.a) (U := c.V) (by rw [va]; exact hapos) (by rw [va]; exact ha4) s11 s12 (by omega) w2
      (D.pos_sound b2 hx0 hx1 ht0 ht1 le_rfl zero_le_one)
    rwa [va, vV] at this
  have pW : W ≤ ((1 - a) / a) ^ ((c.r1 : ℝ) / 100) := by
    have := lowD_sound (x := x) (y := t) (z := 0) (a := c.a) (W := c.W) (by rw [va]; exact hapos) (by rw [va]; exact ha4) (by omega) s14 w3
      (D.pos_sound b3 hx0 hx1 ht0 ht1 le_rfl zero_le_one)
    rwa [va, vW] at this
  have hBU : B ≤ U := by
    rw [hB]; exact (Real.rpow_le_rpow_of_exponent_ge hxx hxx1 hr0).trans pU
  have hBW : W ≤ B := by
    rw [hB]; exact pW.trans (Real.rpow_le_rpow_of_exponent_ge hxx hxx1 hr1)
  -- `δ` and `Λ`
  obtain ⟨d, hd⟩ : ∃ d, d = val x t 0 c.d := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = val x t 0 c.L := ⟨_, rfl⟩
  have vd : ∀ z, val x t z c.d = d := fun z => by rw [hd, Cell.d, val_bil, val_bil]
  have vL : ∀ z, val x t z c.L = Λ := fun z => by rw [hΛ, Cell.L, val_bil, val_bil]
  have hd01 : 0 ≤ d ∧ d < 1 := by rw [hd]; exact bil_lt hx0 hx1 ht0 ht1 s19 s20 s21 s22
  have hdB : d * (4 + r) ≤ 1 - B := by
    have h1 := D.pos_sound b4 hx0 hx1 ht0 ht1 le_rfl zero_le_one
    simp only [val_sub, val_add, val_mul, val_one, val_four, val_tY, vU, vV, vr, vd] at h1
    have h2 : B ≤ (1 - t) * U + t * V := by
      have h3 := chord (r₀ := (c.r0 : ℝ) / 100) (r₁ := (c.r1 : ℝ) / 100) hxx ht0 ht1
      rw [htr, add_sub_cancel, ← hB] at h3
      have h4 := mul_le_mul_of_nonneg_left pU (show 0 ≤ 1 - t by linarith)
      have h5 := mul_le_mul_of_nonneg_left pV ht0
      linarith
    linarith
  have hLam : Λ * a ^ r ≤ 6 * lam 4 (1 + r) := by
    have h1 := D.pos_sound b5 hx0 hx1 ht0 ht1 le_rfl zero_le_one
    simp only [LamD, val_sub, val_add, val_mul, val_one, va, vr, vL, val_cst] at h1
    rw [show ((10 : ℝ) ^ 2) = 100 by norm_num, show (((3 : ℕ) : ℝ) / 10 ^ 0) = 3 by norm_num] at h1
    have ham : (0 : ℝ) < (c.am : ℝ) / 10 ^ 6 := by
      have : (0 : ℝ) < c.am := by exact_mod_cast (by omega : 0 < c.am)
      positivity
    have ham2 : (1 / 2 : ℝ) ≤ (c.am : ℝ) / 10 ^ 6 := by
      have : (500000 : ℝ) ≤ c.am := by exact_mod_cast s13
      have := div_le_div_of_nonneg_right this (show (0 : ℝ) ≤ 10 ^ 6 by norm_num)
      norm_num at this ⊢; linarith
    have hac : (0 : ℝ) < (c.ac : ℝ) / 10 ^ 6 := by
      have : (0 : ℝ) < c.ac := by exact_mod_cast s15
      positivity
    have hac1 : (c.ac : ℝ) / 10 ^ 6 < 1 := by rw [div_lt_one (by norm_num)]; exact_mod_cast s16
    have e5 : ((c.r1 + 5 : ℕ) : ℝ) / 100 = (c.r1 : ℝ) / 100 + 1 / 20 := by push_cast; ring
    have x1 := pwL_sound (by omega : 0 < c.am) w4
    have x2 := pwU_sound (by omega : 0 < c.am) w5
    have x3 := pwL_sound (by omega : 0 < c.am) w6
    have x4 := pwU_sound (by omega : 0 < c.am) w7
    rw [← frac_eq] at x1 x2 x3 x4
    rw [compl_cast s16] at x3 x4
    refine Lam_le hr0' hr1 (r₂ := ((c.r1 + 5 : ℕ) : ℝ) / 100) (by rw [e5]; linarith) hapos ham hac hac1 x1 x2 x3 x4 ?_ h1
    have h6 : r * (a - (c.am : ℝ) / 10 ^ 6) ≤ 3 / 2 * (3 / 10) := by
      rcases le_or_gt (a - (c.am : ℝ) / 10 ^ 6) 0 with h7 | h7
      · exact (mul_nonpos_of_nonneg_of_nonpos hr0'.le h7).trans (by norm_num)
      · exact mul_le_mul hr2 (by linarith) h7.le (by norm_num)
    linarith
  -- the free numbers
  have hf0 : (c.f0 : ℝ) / 10 ^ 2 ≤ 9 / 10 := by
    have : (c.f0 : ℝ) ≤ 90 := by exact_mod_cast s7
    rw [div_le_iff₀ (by norm_num)]; norm_num; linarith
  have hf1 : (c.f1 : ℝ) / 10 ^ 2 ≤ 9 / 10 := by
    have : (c.f1 : ℝ) ≤ 90 := by exact_mod_cast s8
    rw [div_le_iff₀ (by norm_num)]; norm_num; linarith
  have hf0' : 0 ≤ (c.f0 : ℝ) / 10 ^ 2 := by positivity
  have hf1' : 0 ≤ (c.f1 : ℝ) / 10 ^ 2 := by positivity
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ = (c.f0 : ℝ) / 10 ^ 2 * (1 - a) := ⟨_, rfl⟩
  obtain ⟨y₁, hy₁⟩ : ∃ y₁, y₁ = (c.f1 : ℝ) / 10 ^ 2 * (1 - a) := ⟨_, rfl⟩
  have vy0 : ∀ y z, val x y z c.y0 = y₀ := fun y z => by rw [Cell.y0, val_mul, val_sub, val_one, va, val_cst, hy₀]
  have vy1 : ∀ y z, val x y z c.y1 = y₁ := fun y z => by rw [Cell.y1, val_mul, val_sub, val_one, va, val_cst, hy₁]
  have hb : 0 < 1 - a := by linarith
  have hy00 : 0 ≤ y₀ := by rw [hy₀]; exact mul_nonneg hf0' hb.le
  have hy10 : 0 ≤ y₁ := by rw [hy₁]; exact mul_nonneg hf1' hb.le
  have hy01 : y₀ ≤ 9 / 10 * (1 - a) := by rw [hy₀]; exact mul_le_mul_of_nonneg_right hf0 hb.le
  have hy11 : y₁ ≤ 9 / 10 * (1 - a) := by rw [hy₁]; exact mul_le_mul_of_nonneg_right hf1 hb.le
  have hBa : B * a ^ r = (1 - a) ^ r := by
    rw [hB, Real.div_rpow hb.le hapos.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hapos r).ne']
  have key : ∃ m l₁ l₂ : ℝ, 0 ≤ l₁ ∧ 3 * l₁ ≤ (1 - 1 / 100) * B ∧ m ≤ 10 ∧ 0 ≤ l₂ ∧ l₂ ≤ 10 ∧ High.Good a B d Λ y₀ y₁ m l₁ l₂ (1 / 1000) := by
    refine good_of ha2 ha4 hBpos.le hB1 (by rw [hB]; exact one_sub_pow_le ha2 ha4 (by linarith)) hd01.2 hd01.1 ?_ ?_ hy00 (by linarith) hy10
      (by linarith) (by linarith) ?_ ?_ ?_ ?_ ?_
    · intro h2
      rw [hd]
      refine bil_pos hx0 hx1 ht0 ht1 s17 s18 ?_
      rcases s23 with h3 | h3
      · exact Or.inr ⟨h3.1.2, h3.2⟩
      · rcases hx0.eq_or_lt with h4 | h4
        · exfalso
          rw [← h4, h3.1.1] at hxa
          norm_num at hxa; linarith
        · exact Or.inl h4
    · intro h2
      rcases s23 with h3 | h3
      · exfalso
        have h4 : (500000 : ℝ) < c.a0 := by exact_mod_cast h3.1.1
        have h5 := div_lt_div_of_pos_right h4 (show (0 : ℝ) < 10 ^ 6 by norm_num)
        norm_num at h5 ha0; linarith
      · have h4 : x = 0 := by
          rw [hx, h3.1.1, h2]; norm_num
        have h5 : (501000 : ℝ) ≤ c.L00 := by exact_mod_cast h3.1.2
        have h6 : (501000 : ℝ) ≤ c.L10 := by exact_mod_cast h3.2
        have h7 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ 1 - t by linarith)
        have h8 := mul_le_mul_of_nonneg_right h6 ht0
        have h9 : Λ = ((c.L00 : ℝ) * (1 - t) + c.L10 * t) / 10 ^ 6 := by rw [hΛ, Cell.L, val_bil, h4]; ring
        rw [h9, le_div_iff₀ (by norm_num)]
        norm_num; linarith
    · have h1 := D.pos_sound hsm hx0 hx1 ht0 ht1 le_rfl zero_le_one
      simp only [val_sub, val_mul, val_one, val_two, va, vd, vy0] at h1
      exact h1
    · have h1 := D.pos_sound hco.1 hx0 hx1 ht0 ht1 le_rfl zero_le_one
      have h2 := D.pos_sound hco.2 hx0 hx1 ht0 ht1 le_rfl zero_le_one
      rw [val_DK, va, vy1] at h1 h2
      rw [vU] at h1
      rw [vW] at h2
      exact DK_affine hBW hBU h2 h1
    · intro Z hZ0 hZ1
      obtain ⟨z, hz0, hz1, hz⟩ : ∃ z, 0 ≤ z ∧ z ≤ 1 ∧ y₀ + (1 - a - y₀) * z = Z := by
        have h0 : 0 < 1 - a - y₀ := by linarith
        exact ⟨(Z - y₀) / (1 - a - y₀), div_nonneg (by linarith) h0.le, (div_le_one h0).2 (by linarith), by rw [mul_div_cancel₀ _ h0.ne']; ring⟩
      have vZ : val x t z c.Z = Z := by rw [Cell.Z, val_add, val_mul, val_sub, val_sub, val_one, va, vy0, val_tZ, hz]
      have h1 := D.pos_sound hone.1 hx0 hx1 ht0 ht1 hz0 hz1
      have h2 := D.pos_sound hone.2 hx0 hx1 ht0 ht1 hz0 hz1
      simp only [val_sub, val_mul, val_one, val_eta, val_V0, val_V1, va, vd, vL, vZ, vy0] at h1 h2
      exact ⟨h1, h2⟩
    · intro u hu0 hu1
      obtain ⟨i, hi, i0, i1⟩ := piece s9 hu0 hu1
      have h1 := D.pos_sound (List.all_eq_true.1 htwo i (List.mem_range.2 hi)) hx0 hx1 ht0 ht1 i0 i1
      have hw : (c.n2 : ℝ) * ((1000 / c.n2 : ℕ) : ℝ) = 1000 := by exact_mod_cast s10
      have vu : val x t (u * c.n2 - i) (linZ 3 (i * (1000 / c.n2)) (i * (1000 / c.n2) + 1000 / c.n2)) = u := by
        rw [val_linZ, div_eq_iff (by norm_num)]
        rw [Nat.cast_add, Nat.cast_mul]
        linear_combination u * hw
      simp only [val_sub, val_mul, val_eta, val_V2, va, vd, vL, vy0, vy1, vu] at h1
      exact h1
    · intro v Z hv0 hv1 hZ0 hZ1
      obtain ⟨z, hz0, hz1, hz⟩ : ∃ z, 0 ≤ z ∧ z ≤ 1 ∧ z * (y₁ + v * (1 - a - y₁)) = Z := by
        rcases (hZ0.trans hZ1).eq_or_lt with h0 | h0
        · exact ⟨0, le_rfl, zero_le_one, by rw [zero_mul]; linarith⟩
        · exact ⟨Z / (y₁ + v * (1 - a - y₁)), div_nonneg hZ0 h0.le, (div_le_one h0).2 hZ1, div_mul_cancel₀ _ h0.ne'⟩
      have vZ : val x v z c.Z3 = Z := by
        rw [Cell.Z3, val_mul, val_add, val_mul, val_sub, val_sub, val_one, va, vy1, val_tZ, val_tY, hz]
      have h1 := D.pos_sound hthree.1 hx0 hx1 hv0 hv1 hz0 hz1
      have h2 := D.pos_sound hthree.2 hx0 hx1 hv0 hv1 hz0 hz1
      rw [val_E3, va, vy1, val_tY, vZ] at h1 h2
      rw [vU] at h1
      rw [vW] at h2
      exact E3_affine hBW hBU h2 h1
  obtain ⟨m, l₁, l₂, key⟩ := key
  exact ⟨B, d, Λ, y₀, y₁, m, l₁, l₂, hBa, hdB, hLam, key⟩

end Powers.Band
