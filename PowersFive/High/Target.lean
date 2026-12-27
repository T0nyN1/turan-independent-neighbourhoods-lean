import PowersFive.High.Power

/-!
# The lower bound for `L(p)` in units of `a ^ (p - 1)`

`L(p) ≥ F_p(c)` for a fixed `c`, with a secant in `p` and a tangent in `a`.
-/

namespace PowersFive.High

open PowersFive.Dual Powers

/-- The value of `F_p` at `c`, `p = 1 + r`. -/
theorem lam_five {r c : ℝ} (hr : 0 < r) (h0 : 0 < c) (h1 : c < 1) :
    (4 * c ^ 3 * (1 - c) + 4 * c * (1 - c) ^ 3) * c * c ^ r + (c ^ 4 + 6 * c ^ 2 * (1 - c) ^ 2) * (1 - c) * (1 - c) ^ r ≤ 24 * Powers.lam 5 (1 + r) := by
  refine targetS (1 + r) c _ (by linarith) h0.le h1.le (le_of_eq ?_)
  rw [Real.rpow_add h0, Real.rpow_add (by linarith : 0 < 1 - c), Real.rpow_one, Real.rpow_one]; ring

/-- `r ≤ r₁ < r₂`. The numbers `p₁, q₁` are lower bounds at `r₁`, `p₂, q₂` upper bounds at `r₂`. -/
theorem lam5_le {r r₁ r₂ a a₀ c p₁ p₂ q₁ q₂ Λ : ℝ} (hr : 0 < r) (h1 : r ≤ r₁) (h2 : r₁ < r₂) (ha : 0 < a) (ha₀ : 0 < a₀) (h0 : 0 < c)
    (hc : c < 1) (hp₁ : p₁ ≤ (c / a₀) ^ r₁) (hp₂ : (c / a₀) ^ r₂ ≤ p₂) (hq₁ : q₁ ≤ ((1 - c) / a₀) ^ r₁) (hq₂ : ((1 - c) / a₀) ^ r₂ ≤ q₂)
    (hpos : 0 ≤ a₀ - r * (a - a₀))
    (h : 0 ≤ ((4 * c ^ 3 * (1 - c) + 4 * c * (1 - c) ^ 3) * c * ((r₂ - r) * p₁ - (r₁ - r) * p₂) +
      (c ^ 4 + 6 * c ^ 2 * (1 - c) ^ 2) * (1 - c) * ((r₂ - r) * q₁ - (r₁ - r) * q₂)) * (a₀ - r * (a - a₀)) - a₀ * (r₂ - r₁) * Λ) :
    Λ * a ^ r ≤ 24 * Powers.lam 5 (1 + r) := by
  have hc' : 0 < 1 - c := by linarith
  have hy : 0 < c / a₀ := div_pos h0 ha₀
  have hy' : 0 < (1 - c) / a₀ := div_pos hc' ha₀
  have hlam := lam_five hr h0 hc
  set P := (4 * c ^ 3 * (1 - c) + 4 * c * (1 - c) ^ 3) * c with hP
  set Q := (c ^ 4 + 6 * c ^ 2 * (1 - c) ^ 2) * (1 - c) with hQ
  have hP0 : 0 ≤ P := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have e1 : (r₂ - r) * p₁ - (r₁ - r) * p₂ ≤ (r₂ - r₁) * (c / a₀) ^ r := by
    have h3 := Band.secant hy h1 h2
    have h4 := mul_le_mul_of_nonneg_left hp₁ (show 0 ≤ r₂ - r by linarith)
    have h5 := mul_le_mul_of_nonneg_left hp₂ (show 0 ≤ r₁ - r by linarith)
    linarith
  have e2 : (r₂ - r) * q₁ - (r₁ - r) * q₂ ≤ (r₂ - r₁) * ((1 - c) / a₀) ^ r := by
    have h3 := Band.secant hy' h1 h2
    have h4 := mul_le_mul_of_nonneg_left hq₁ (show 0 ≤ r₂ - r by linarith)
    have h5 := mul_le_mul_of_nonneg_left hq₂ (show 0 ≤ r₁ - r by linarith)
    linarith
  set W := P * (c / a₀) ^ r + Q * ((1 - c) / a₀) ^ r with hW
  have hW0 : 0 ≤ W := by positivity
  have h3 : (r₂ - r₁) * (a₀ * Λ) ≤ (r₂ - r₁) * (W * (a₀ - r * (a - a₀))) := by
    have h4 := mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left e1 hP0) (mul_le_mul_of_nonneg_left e2 hQ0)) hpos
    have h5 : (P * ((r₂ - r₁) * (c / a₀) ^ r) + Q * ((r₂ - r₁) * ((1 - c) / a₀) ^ r)) * (a₀ - r * (a - a₀)) =
        (r₂ - r₁) * (W * (a₀ - r * (a - a₀))) := by rw [hW]; ring
    linarith
  have h4 : a₀ * Λ ≤ W * (a₀ - r * (a - a₀)) := le_of_mul_le_mul_left h3 (by linarith)
  have har : 0 < a ^ r := Real.rpow_pos_of_pos ha r
  have h5 : (a₀ - r * (a - a₀)) * a ^ r ≤ a₀ * a₀ ^ r := by
    have h6 := Band.tangent_neg (div_pos ha ha₀) hr.le
    rw [Real.div_rpow ha.le ha₀.le] at h6
    have h7 : 0 < a₀ ^ r := Real.rpow_pos_of_pos ha₀ r
    have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ a₀ * a₀ ^ r by positivity)
    refine le_trans (le_of_eq ?_) (h8.trans (le_of_eq (mul_one _)))
    field_simp
  have h6 : W * a₀ ^ r = P * c ^ r + Q * (1 - c) ^ r := by
    have h7 : 0 < a₀ ^ r := Real.rpow_pos_of_pos ha₀ r
    rw [hW, Real.div_rpow h0.le ha₀.le, Real.div_rpow hc'.le ha₀.le]
    field_simp
  have h7 : a₀ * (Λ * a ^ r) ≤ a₀ * (P * c ^ r + Q * (1 - c) ^ r) := by
    calc a₀ * (Λ * a ^ r) = a₀ * Λ * a ^ r := by ring
      _ ≤ W * (a₀ - r * (a - a₀)) * a ^ r := mul_le_mul_of_nonneg_right h4 har.le
      _ = W * ((a₀ - r * (a - a₀)) * a ^ r) := by ring
      _ ≤ W * (a₀ * a₀ ^ r) := mul_le_mul_of_nonneg_left h5 hW0
      _ = a₀ * (W * a₀ ^ r) := by ring
      _ = _ := by rw [h6]
  exact (le_of_mul_le_mul_left h7 ha₀).trans hlam

/-! ## Computation -/

/-- The data for the target: `10⁶ c`, bounds for the four powers, and the correction for the interpolation. -/
structure Tgt where
  c : ℕ
  p1 : ℕ
  p2 : ℕ
  q1 : ℕ
  q2 : ℕ
  e : ℕ

/-- `H` at an end with `r₂ - r = u / 100` and `r₁ - r = v / 100`. -/
def hEnd (g : Tgt) (u v : ℕ) : ℕ :=
  let d := 1000000 - g.c
  sb ((4 * g.c ^ 3 * d + 4 * g.c * d ^ 3) * g.c * (u * g.p1) + (g.c ^ 4 + 6 * g.c ^ 2 * d ^ 2) * d * (u * g.q1))
    ((4 * g.c ^ 3 * d + 4 * g.c * d ^ 3) * g.c * (v * g.p2) + (g.c ^ 4 + 6 * g.c ^ 2 * d ^ 2) * d * (v * g.q2))

/-- `r₀ = P₀ - 100`, `r₁ = P₁ - 100`; `T0`, `T1` are the targets at the two ends, `A` the number for `a`, `A1` the right end of its interval. -/
def tgtB (g : Tgt) (r0 r1 am A A1 T0 T1 : ℕ) : Bool :=
  let H0 := hEnd g (r1 + 5 - r0) (r1 - r0)
  let H1 := hEnd g 5 0
  let f := fun r => sb (ml ((100 + r) * am) b1) (ml r A)
  let L := fun T => ml (am * 5 * 10 ^ 32) (Nat.add T (ml g.e b1))
  Nat.blt 0 g.c && Nat.blt g.c 1000000 && Nat.ble r0 r1 && Nat.blt 0 r0 && Nat.ble r1 420 && Nat.ble (r1 * A1) ((100 + r1) * am) &&
    Nat.ble g.p1 2000000 && Nat.ble g.p2 2000000 && Nat.ble g.q1 2000000 && Nat.ble g.q2 2000000 && Nat.ble g.e 1000000 &&
    pwL g.c am r1 g.p1 && pwU g.c am (r1 + 5) g.p2 && pwL (1000000 - g.c) am r1 g.q1 && pwU (1000000 - g.c) am (r1 + 5) g.q2 &&
    nn (sb (ml H0 (f r0)) (L T0)) && nn (sb (Nat.add (ml H0 (f r1)) (ml H1 (f r0))) (Nat.add (L T0) (L T1))) && nn (sb (ml H1 (f r1)) (L T1)) &&
    nn (sb (ml (4 * (400 + (100 + r0))) (ml g.e b1)) (ml (r1 - r0) (sb T1 T0)))

attribute [local irreducible] Wm H H1 ml ng sb ps mx nn ln iz b1 b4 b5 b8 b10

variable {t a : ℝ}

theorem hEnd_Pk {g : Tgt} (hc : g.c < 1000000) (h1 : g.p1 ≤ 2000000) (h2 : g.p2 ≤ 2000000) (h3 : g.q1 ≤ 2000000) (h4 : g.q2 ≤ 2000000) {u v : ℕ} (hu : u ≤ 2 ^ 10)
    (hv : v ≤ 2 ^ 10) :
    Pk t 140 0 (hEnd g u v) (10 ^ 38 * ((4 * (g.c / 10 ^ 6) ^ 3 * (1 - g.c / 10 ^ 6) + 4 * (g.c / 10 ^ 6) * (1 - g.c / 10 ^ 6) ^ 3) * (g.c / 10 ^ 6) *
        (u / 100 * (g.p1 / 10 ^ 6) - v / 100 * (g.p2 / 10 ^ 6)) +
      ((g.c / 10 ^ 6) ^ 4 + 6 * (g.c / 10 ^ 6) ^ 2 * (1 - g.c / 10 ^ 6) ^ 2) * (1 - g.c / 10 ^ 6) * (u / 100 * (g.q1 / 10 ^ 6) - v / 100 * (g.q2 / 10 ^ 6)))) := by
  have hd : ((1000000 - g.c : ℕ) : ℝ) = 1000000 - g.c := by rw [Nat.cast_sub hc.le]; norm_num
  have hd' : 1000000 - g.c ≤ 1000000 := Nat.sub_le _ _
  have key {x y w : ℕ} (hx : x ≤ 2000000) (hy : y ≤ 2000000) (hw : w ≤ 2 ^ 10) :
      (4 * g.c ^ 3 * (1000000 - g.c) + 4 * g.c * (1000000 - g.c) ^ 3) * g.c * (w * x) + (g.c ^ 4 + 6 * g.c ^ 2 * (1000000 - g.c) ^ 2) * (1000000 - g.c) * (w * y) ≤ 2 ^ 139 := by
    generalize 1000000 - g.c = d at hd'
    have c1 := hc.le
    calc (4 * g.c ^ 3 * d + 4 * g.c * d ^ 3) * g.c * (w * x) + (g.c ^ 4 + 6 * g.c ^ 2 * d ^ 2) * d * (w * y)
        ≤ (4 * 1000000 ^ 3 * 1000000 + 4 * 1000000 * 1000000 ^ 3) * 1000000 * (2 ^ 10 * 2000000) + (1000000 ^ 4 + 6 * 1000000 ^ 2 * 1000000 ^ 2) * 1000000 * (2 ^ 10 * 2000000) := by
          gcongr
      _ ≤ 2 ^ 139 := by norm_num
  unfold hEnd
  refine ((Pk.const (t := t) (key h1 h3 hu)).sub (Pk.const (t := t) (key h2 h4 hv))).eq ?_
  push_cast
  rw [hd]
  ring

theorem tgt_lin {v r0 r1 : ℝ} (h0 : 0 < r0) (h1 : r0 ≤ r1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    0 < (1 - v) * (r0 / 100) + v * (r1 / 100) ∧ (1 - v) * (r0 / 100) + v * (r1 / 100) ≤ r1 / 100 := by
  constructor
  · have := mul_nonneg hv (sub_nonneg.2 h1); linarith
  · have := mul_nonneg (sub_nonneg.2 hv1) (sub_nonneg.2 h1); linarith

theorem tgt_pos {r r1 a A1 am : ℝ} (hr : 0 < r) (hr' : r ≤ r1 / 100) (h1 : a ≤ A1 / 10 ^ 6) (h2 : r1 * A1 ≤ (100 + r1) * am) (h3 : 0 < am) :
    0 ≤ am / 10 ^ 6 - r * (a - am / 10 ^ 6) := by
  have h4 : 0 < am / 10 ^ 6 := by positivity
  rcases le_total a (am / 10 ^ 6) with h5 | h5
  · have := mul_nonneg hr.le (sub_nonneg.2 h5)
    linarith
  · have h6 : r * (a - am / 10 ^ 6) ≤ r1 / 100 * (A1 / 10 ^ 6 - am / 10 ^ 6) := mul_le_mul hr' (by linarith) (by linarith) (by linarith)
    have h7 : r1 / 100 * (A1 / 10 ^ 6 - am / 10 ^ 6) = (r1 * A1 - r1 * am) / 10 ^ 8 := by ring
    have h8 : (r1 * A1 - r1 * am) / 10 ^ 8 ≤ am / 10 ^ 6 := by rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
    linarith

theorem tgt_comb {v w C1 C2 p1 p2 q1 q2 r0 r1 a am s0 s1 e : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 1) (hw : 0 < w)
    (h0 : 0 ≤ 10 ^ 38 * (C1 * ((r1 + 5 - r0) / 100 * p1 - (r1 - r0) / 100 * p2) + C2 * ((r1 + 5 - r0) / 100 * q1 - (r1 - r0) / 100 * q2)) *
      ((100 + r0) * am * w - r0 * (10 ^ 6 * w * a)) - am * 5 * 100000000000000000000000000000000 * (10 ^ 6 * w * s0 + e * w))
    (h1 : 0 ≤ 10 ^ 38 * (C1 * ((r1 + 5 - r0) / 100 * p1 - (r1 - r0) / 100 * p2) + C2 * ((r1 + 5 - r0) / 100 * q1 - (r1 - r0) / 100 * q2)) *
        ((100 + r1) * am * w - r1 * (10 ^ 6 * w * a)) + 10 ^ 38 * (C1 * (5 / 100 * p1 - 0 / 100 * p2) + C2 * (5 / 100 * q1 - 0 / 100 * q2)) *
        ((100 + r0) * am * w - r0 * (10 ^ 6 * w * a)) - (am * 5 * 100000000000000000000000000000000 * (10 ^ 6 * w * s0 + e * w) + am * 5 * 100000000000000000000000000000000 * (10 ^ 6 * w * s1 + e * w)))
    (h2 : 0 ≤ 10 ^ 38 * (C1 * (5 / 100 * p1 - 0 / 100 * p2) + C2 * (5 / 100 * q1 - 0 / 100 * q2)) * ((100 + r1) * am * w - r1 * (10 ^ 6 * w * a)) -
      am * 5 * 100000000000000000000000000000000 * (10 ^ 6 * w * s1 + e * w)) {r : ℝ} (hr : r = (1 - v) * (r0 / 100) + v * (r1 / 100)) :
    0 ≤ (C1 * (((r1 + 5) / 100 - r) * p1 - (r1 / 100 - r) * p2) + C2 * (((r1 + 5) / 100 - r) * q1 - (r1 / 100 - r) * q2)) * (am / 10 ^ 6 - r * (a - am / 10 ^ 6)) -
      am / 10 ^ 6 * ((r1 + 5) / 100 - r1 / 100) * ((1 - v) * s0 + v * s1 + e / 10 ^ 6) := by
  have hv' : 0 ≤ 1 - v := by linarith
  have k := add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hv' hv') h0) (mul_nonneg (mul_nonneg hv hv') h1)) (mul_nonneg (mul_nonneg hv hv) h2)
  refine (mul_nonneg_iff_of_pos_left (show 0 < 10 ^ 46 * w by positivity)).1 (k.trans (le_of_eq ?_))
  rw [hr]
  ring

theorem tgtB_ok {A B : ℕ} (h : AOk t a A B) {g : Tgt} {r0 r1 am A1 T0 T1 : ℕ} {s0 s1 : ℝ} (hT0 : Pk t 23 1 T0 (10 ^ 6 * (1 + t) * s0))
    (hT1 : Pk t 23 1 T1 (10 ^ 6 * (1 + t) * s1)) (ham : 0 < am) (ham1 : am < 1000000) (hA1 : a ≤ A1 / 10 ^ 6) (hc : tgtB g r0 r1 am A A1 T0 T1 = true) :
    (s1 - s0) * ((r1 : ℝ) / 100 - r0 / 100) ≤ 4 * (5 + r0 / 100) * (g.e / 10 ^ 6) ∧
      ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ((1 - v) * s0 + v * s1 + g.e / 10 ^ 6) * a ^ ((1 - v) * ((r0 : ℝ) / 100) + v * (r1 / 100)) ≤
        24 * Powers.lam 5 (1 + ((1 - v) * ((r0 : ℝ) / 100) + v * (r1 / 100))) := by
  simp only [tgtB, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, d1⟩, d2⟩, d3⟩, d4⟩, e1⟩, e2⟩, e3⟩, e4⟩ := hc
  have g0 : 0 < g.c := by simpa [Nat.blt_eq] using c1
  have g1 : g.c < 1000000 := by simpa [Nat.blt_eq] using c2
  have r01 : r0 ≤ r1 := Nat.le_of_ble_eq_true c3
  have r00 : 0 < r0 := by simpa [Nat.blt_eq] using c4
  have r1' : r1 ≤ 420 := Nat.le_of_ble_eq_true c5
  have r1A : r1 * A1 ≤ (100 + r1) * am := Nat.le_of_ble_eq_true c6
  have hp1 : g.p1 ≤ 2000000 := Nat.le_of_ble_eq_true c7
  have hp2 : g.p2 ≤ 2000000 := Nat.le_of_ble_eq_true c8
  have hq1 : g.q1 ≤ 2000000 := Nat.le_of_ble_eq_true c9
  have hq2 : g.q2 ≤ 2000000 := Nat.le_of_ble_eq_true c10
  have he : g.e ≤ 2 ^ 20 := (Nat.le_of_ble_eq_true c11).trans (by norm_num)
  have ht := h.ht
  have w0 : 0 < 1 + t := by linarith
  have a0 : 0 < a := by linarith [h.a0]
  have ha0 : (0 : ℝ) < am := by exact_mod_cast ham
  have hd : ((1000000 - g.c : ℕ) : ℝ) = 1000000 - g.c := by rw [Nat.cast_sub g1.le]; norm_num
  -- the numbers
  have H0 := hEnd_Pk (t := t) g1 hp1 hp2 hq1 hq2 (u := r1 + 5 - r0) (v := r1 - r0) (by omega) (by omega)
  have H1 := hEnd_Pk (t := t) g1 hp1 hp2 hq1 hq2 (u := 5) (v := 0) (by omega) (by omega)
  have f (r : ℕ) (hr : r ≤ 420) := ((((Pk.const (t := t) (e := 30) (c := (100 + r) * am) ((Nat.mul_le_mul (show 100 + r ≤ 520 by omega) ham1.le).trans (by norm_num))).mul b1_Pk).mono
    (e' := 31) (d' := 1) (by norm_num) (by norm_num)).sub (((Pk.const (t := t) (e := 9) (hr.trans (by norm_num))).mul h.ha).mono (e' := 31) (d' := 1) (by norm_num) (by norm_num)))
  have L {T : ℕ} {s : ℝ} (hT : Pk t 23 1 T (10 ^ 6 * (1 + t) * s)) := ((Pk.const (t := t) (e := 130) (c := am * 5 * 10 ^ 32)
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 5 ham1.le)).trans (by norm_num))).mul (hT.add (((Pk.const (t := t) he).mul b1_Pk).mono (e' := 23) (d' := 1) (by norm_num) (by norm_num)))).mono
      (e' := 172) (d' := 1) (by norm_num) (by norm_num)
  have r0' : r0 ≤ 420 := r01.trans r1'
  have m {X Y : ℕ} {x y : ℝ} (hX : Pk t 140 0 X x) (hY : Pk t 32 1 Y y) := (hX.mul hY).mono (e' := 172) (d' := 1) (by norm_num) (by norm_num)
  have q0 := ((m H0 (f r0 r0')).sub (L hT0)).nn (by norm_num) (by norm_num) ht e1
  have q1 := (((m H0 (f r1 r1')).add (m H1 (f r0 r0'))).sub ((L hT0).add (L hT1))).nn (by norm_num) (by norm_num) ht e2
  have q2 := ((m H1 (f r1 r1')).sub (L hT1)).nn (by norm_num) (by norm_num) ht e3
  have q3 := ((((Pk.const (t := t) (e := 12) (c := 4 * (400 + (100 + r0))) (by omega)).mul ((Pk.const (t := t) he).mul b1_Pk)).mono (e' := 40) (d' := 1) (by norm_num) (by norm_num)).sub
    (((Pk.const (t := t) (e := 9) (c := r1 - r0) (by omega)).mul (hT1.sub hT0)).mono (e' := 40) (d' := 1) (by norm_num) (by norm_num))).nn (by norm_num) (by norm_num) ht e4
  have r5 : ((r1 + 5 - r0 : ℕ) : ℝ) = r1 + 5 - r0 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have r6 : ((r1 - r0 : ℕ) : ℝ) = r1 - r0 := Nat.cast_sub r01
  rw [r5, r6] at q0 q1
  rw [r6] at q3
  push_cast at q0 q1 q2 q3
  constructor
  · have e : 4 * (400 + (100 + (r0 : ℝ))) * (g.e * (1 + t)) - (r1 - r0) * (10 ^ 6 * (1 + t) * s1 - 10 ^ 6 * (1 + t) * s0) =
        10 ^ 8 * (1 + t) * (4 * (5 + r0 / 100) * (g.e / 10 ^ 6) - (s1 - s0) * ((r1 : ℝ) / 100 - r0 / 100)) := by ring
    rw [e] at q3
    have := (mul_nonneg_iff_of_pos_left (by positivity)).1 q3
    linarith
  · intro v hv0 hv1
    have hr0 : (0 : ℝ) < r0 := by exact_mod_cast r00
    have hr01 : (r0 : ℝ) ≤ r1 := by exact_mod_cast r01
    obtain ⟨hr, hr'⟩ := tgt_lin hr0 hr01 hv0 hv1
    have g0' : (0 : ℝ) < g.c := by exact_mod_cast g0
    have g1' : (g.c : ℝ) < 1000000 := by exact_mod_cast g1
    have k1 := pwL_ok ham d1
    have k2 := pwU_ok ham d2
    have k3 := pwL_ok ham d3
    have k4 := pwU_ok ham d4
    rw [hd] at k3 k4
    have fr (x : ℝ) : x / 10 ^ 6 / (am / 10 ^ 6) = x / am := by field_simp
    have fr' : (1 - (g.c : ℝ) / 10 ^ 6) / (am / 10 ^ 6) = (1000000 - g.c) / am := by field_simp; norm_num
    have r7 : (((r1 + 5 : ℕ) : ℝ)) / 100 = (r1 + 5) / 100 := by push_cast; ring
    rw [r7] at k2 k4
    have r1A' : (r1 : ℝ) * A1 ≤ (100 + r1) * am := by exact_mod_cast r1A
    refine lam5_le (r₁ := r1 / 100) (r₂ := (r1 + 5) / 100) (a₀ := am / 10 ^ 6) (c := g.c / 10 ^ 6) (p₁ := g.p1 / 10 ^ 6) (p₂ := g.p2 / 10 ^ 6) (q₁ := g.q1 / 10 ^ 6)
      (q₂ := g.q2 / 10 ^ 6) hr hr' (by linarith) a0 (by positivity) (by positivity) (by rw [div_lt_one (by norm_num)]; linarith) (by rw [fr]; exact k1) (by rw [fr]; exact k2)
      (by rw [fr']; exact k3) (by rw [fr']; exact k4) ?_ ?_
    · exact tgt_pos hr hr' hA1 r1A' ha0
    · exact tgt_comb hv0 hv1 w0 q0 q1 q2 rfl

end PowersFive.High
