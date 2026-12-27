import PowersFive.High.Two

/-!
# Type E with separate bounds for `(1 / (2 a)) ^ (p - 1)` at the two ends

In `Two.lean` a leaf of type E uses one bound for `(1 / (2 a)) ^ (p - 1)` on `P0 / 100 ≤ p ≤ P1 / 100`. The loss does not become smaller
when `p` goes to 1. Here the bounds `Y0` and `Y1` at the ends are used with a common shift `s`, which pays for the difference between the
position of `p` and the position of `((1 - a) / a) ^ (p - 1)` between the ends. The field `g` of the leaf holds the numbers for this:
`g.c` and `(g.p1, g.p2)` give the lower bound at `P0`, `g.q1` is the shift.
-/

namespace PowersFive.High

open PowersFive.Dual Powers

set_option exponentiation.threshold 600

/-! ## The estimate -/

/-- If `ρ = (1 - v) up + v dn` is the power at the position `u`, then `v - u` is small. -/
theorem shift_real {x q0 q1 u v up dn lo e g G m D s : ℝ} (hx : 0 < x) (u0 : 0 ≤ u) (u1 : u ≤ 1) (hlo : lo ≤ x ^ q0) (hdn : dn ≤ x ^ q1) (m0 : 0 < m) (hm : m ≤ dn)
    (hld : dn ≤ lo) (hlu : lo ≤ up) (he : up - lo ≤ e) (g0 : 0 < g) (hg : g ≤ up - dn) (hG : lo - dn ≤ G) (D0 : 0 ≤ D) (s0 : 0 ≤ s)
    (hs : D * (4 * m * e + g * G) ≤ 4 * g * m * s) (hv : x ^ ((1 - u) * q0 + u * q1) = (1 - v) * up + v * dn) : (v - u) * D ≤ s := by
  rcases le_or_gt v u with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) D0).trans s0
  have dn0 : 0 < dn := by linarith
  have lo0 : 0 < lo := by linarith
  have hu : 0 ≤ 1 - u := by linarith
  set R := x ^ ((1 - u) * q0 + u * q1) with hR
  have R0 : 0 < R := Real.rpow_pos_of_pos hx _
  -- harmonic mean
  have k1 := pow_interp (q0 := q0) (q1 := q1) (inv_pos.2 hx) u0 u1
  rw [Real.inv_rpow hx.le, Real.inv_rpow hx.le, Real.inv_rpow hx.le, ← hR] at k1
  have k2 : R⁻¹ ≤ (1 - u) * lo⁻¹ + u * dn⁻¹ :=
    k1.trans (add_le_add (mul_le_mul_of_nonneg_left (inv_anti₀ lo0 hlo) hu) (mul_le_mul_of_nonneg_left (inv_anti₀ dn0 hdn) u0))
  have k3 : lo * dn ≤ R * ((1 - u) * dn + u * lo) := by
    have := mul_le_mul_of_nonneg_left k2 (mul_pos R0 (mul_pos lo0 dn0)).le
    have e1 : R * (lo * dn) * R⁻¹ = lo * dn := by field_simp
    have e2 : R * (lo * dn) * ((1 - u) * lo⁻¹ + u * dn⁻¹) = R * ((1 - u) * dn + u * lo) := by field_simp
    rwa [e1, e2] at this
  have G0 : 0 ≤ lo - dn := by linarith
  have hw : 0 < up - dn := by linarith
  have k4 : (lo - dn) * (lo - dn) ≤ G * (up - dn) := mul_le_mul hG (by linarith) G0 (by linarith)
  -- the distance to the arithmetic mean
  have k5 : 4 * m * ((1 - u) * lo + u * dn - R) ≤ G * (up - dn) := by
    rcases le_or_gt ((1 - u) * lo + u * dn - R) 0 with h' | h'
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) h').trans (mul_nonneg (by linarith) hw.le)
    · have h1 : m ≤ (1 - u) * dn + u * lo := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 h'.le
      have h3 : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
      have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg G0 G0)
      nlinarith
  have k6 : (v - u) * (up - dn) ≤ up - lo + ((1 - u) * lo + u * dn - R) := by
    have : u * (lo - dn) ≤ u * (up - dn) := mul_le_mul_of_nonneg_left (by linarith) u0
    rw [hv]; linarith
  have k7 : (4 * m * (v - u) - G) * (up - dn) ≤ 4 * m * e := by
    have h1 := mul_le_mul_of_nonneg_left k6 (show 0 ≤ 4 * m by linarith)
    have h2 := mul_le_mul_of_nonneg_left he (show 0 ≤ 4 * m by linarith)
    linarith
  have e0 : 0 ≤ e := by linarith
  have k8 : 4 * m * ((v - u) * g) ≤ 4 * m * e + g * G := by
    rcases le_or_gt (4 * m * (v - u) - G) 0 with h' | h'
    · have h1 := mul_nonpos_of_nonpos_of_nonneg h' g0.le
      have h2 : 0 ≤ 4 * m * e := by positivity
      linarith
    · have h1 := (mul_le_mul_of_nonneg_left hg h'.le).trans k7
      linarith
  have k9 := (mul_le_mul_of_nonneg_left k8 D0).trans hs
  have gm : 0 < 4 * g * m := by positivity
  refine le_of_mul_le_mul_left ?_ gm
  linarith

/-! ## The check -/

/-- The condition on the shift; `up`, `dn`, `lo` are bounds for `((1 - a) / a) ^ (p - 1)`: above at `P0`, below at `P1`, below at `P0`. -/
def shB (up dn lo Y0 Y1 : ℕ × ℕ) (s : ℕ) : Bool :=
  let e := max (up.1 - lo.1) (up.2 - lo.2)
  let g := min (up.1 - dn.1) (up.2 - dn.2)
  let G := max (lo.1 - dn.1) (lo.2 - dn.2)
  let m := min dn.1 dn.2
  let D := max (Y0.1 - Y1.1) (Y0.2 - Y1.2)
  Nat.ble lo.1 up.1 && Nat.ble lo.2 up.2 && Nat.ble dn.1 lo.1 && Nat.ble dn.2 lo.2 && Nat.ble Y1.1 Y0.1 && Nat.ble Y1.2 Y0.2 && Nat.blt 0 g && Nat.blt 0 m &&
    Nat.ble (D * (4 * m * e + g * G)) (4 * g * m * s)

def dn2 (x : ℕ × ℕ) (s : ℕ) : ℕ × ℕ := (x.1 - s, x.2 - s)

/-- Everything about the powers for a leaf of type E. -/
def powS (P0 P1 : ℕ) (B : Box) (d : LDat) : Bool :=
  let a := ln B.A0 B.A1
  let b := ln (1000000 - B.A0) (1000000 - B.A1)
  let n0 := (P0 - 100) / 100
  let f0 := (P0 - 100) % 100
  let n1 := (P1 - 100) / 100
  let f1 := (P1 - 100) % 100
  let s := d.g.q1
  let lo := (d.g.p1, d.g.p2)
  Nat.ble 101 P0 && Nat.blt P0 P1 && Nat.ble P1 511 && Nat.blt 0 d.am && Nat.blt d.am 1000000 && edB d.E0 && edB d.E1 &&
    (Nat.ble s d.E0.r2.1 && Nat.ble s d.E0.r2.2 && Nat.ble s d.E1.r2.1 && Nat.ble s d.E1.r2.2 && Nat.ble (d.g.p1 + d.g.p2) 8388608 && Nat.ble d.g.c 2097152) &&
    up1 n0 f0 d.am d.E0.K1 a b (lp d.E0.r1) && up2 n0 f0 d.am d.E0.K2 a (lp (dn2 d.E0.r2 s)) && up2 n1 f1 d.am d.E1.K2 a (lp (dn2 d.E1.r2 s)) &&
    low1 (P1 - 100) d.am d.E1.K1 a b (lp d.E1.r1) && low1 (P0 - 100) d.am d.g.c a b (lp lo) &&
    lin1 a b (lp d.E0.r1) (lp d.E0.m1) (lp d.E0.m2) (lp d.E0.r2) && lin1 a b (lp d.E1.r1) (lp d.E1.m1) (lp d.E1.m2) (lp d.E1.r2) &&
    shB d.E0.r1 d.E1.r1 lo (dn2 d.E0.r2 s) (dn2 d.E1.r2 s) s

/-- The check for a leaf of type E. -/
def leafS (o : ℕ) (h : HP) (C : Con) (k P0 P1 : ℕ) (B : Box) (d : LDat) (c0 c1 : ℕ) : Bool :=
  boxB k B && powS P0 P1 B d && finW o h true C (mkGeo k B) (mkEnd P0 d.E0) (lp d.E0.r1) (lp d.E0.r2) c0 &&
    finW o h true C (mkGeo k B) (mkEnd P1 d.E1) (lp d.E0.r1) (lp d.E0.r2) c1

/-! ## Soundness -/

section
variable {t : ℝ} (ht : 0 ≤ t)
include ht

theorem vl_sub_le {x y : ℕ × ℕ} {c : ℕ} (h1 : x.1 - y.1 ≤ c) (h2 : x.2 - y.2 ≤ c) : vl t x - vl t y ≤ c / 10 ^ 6 := by
  have w : 0 < 1 + t := by linarith
  have h1 : (x.1 : ℝ) ≤ y.1 + c := by exact_mod_cast (show x.1 ≤ y.1 + c by omega)
  have h2 : (x.2 : ℝ) ≤ y.2 + c := by exact_mod_cast (show x.2 ≤ y.2 + c by omega)
  have h3 := mul_le_mul_of_nonneg_right h2 ht
  unfold vl
  rw [← sub_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem le_vl_sub {x y : ℕ × ℕ} {c : ℕ} (h1 : y.1 + c ≤ x.1) (h2 : y.2 + c ≤ x.2) : (c : ℝ) / 10 ^ 6 ≤ vl t x - vl t y := by
  have w : 0 < 1 + t := by linarith
  have h1 : (y.1 : ℝ) + c ≤ x.1 := by exact_mod_cast h1
  have h2 : (y.2 : ℝ) + c ≤ x.2 := by exact_mod_cast h2
  have h3 := mul_le_mul_of_nonneg_right h2 ht
  unfold vl
  rw [← sub_div, div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

theorem vl_dn2 {x : ℕ × ℕ} {s : ℕ} (h1 : s ≤ x.1) (h2 : s ≤ x.2) : vl t x = vl t (dn2 x s) + s / 10 ^ 6 := by
  have w : 0 < 1 + t := by linarith
  unfold vl dn2
  simp only
  rw [Nat.cast_sub h1, Nat.cast_sub h2]
  field_simp; ring

theorem le_vl {x : ℕ × ℕ} {c : ℕ} (h1 : c ≤ x.1) (h2 : c ≤ x.2) : (c : ℝ) / 10 ^ 6 ≤ vl t x := by
  have := le_vl_sub ht (x := x) (y := (0, 0)) (c := c) (by simpa using h1) (by simpa using h2)
  simpa [vl] using this

theorem shB_ok {up dn lo Y0 Y1 : ℕ × ℕ} {s : ℕ} (h : shB up dn lo Y0 Y1 s = true) {x q0 q1 u v : ℝ} (hx : 0 < x) (u0 : 0 ≤ u) (u1 : u ≤ 1) (hlo : vl t lo ≤ x ^ q0)
    (hdn : vl t dn ≤ x ^ q1) (hv : x ^ ((1 - u) * q0 + u * q1) = (1 - v) * vl t up + v * vl t dn) :
    (1 - u) * vl t Y0 + u * vl t Y1 ≤ (1 - v) * (vl t Y0 + s / 10 ^ 6) + v * (vl t Y1 + s / 10 ^ 6) := by
  simp only [shB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have h3 := Nat.le_of_ble_eq_true h3
  have h4 := Nat.le_of_ble_eq_true h4
  have h5 := Nat.le_of_ble_eq_true h5
  have h6 := Nat.le_of_ble_eq_true h6
  have h9 := Nat.le_of_ble_eq_true h9
  generalize he : max (up.1 - lo.1) (up.2 - lo.2) = e at h9
  generalize hg : min (up.1 - dn.1) (up.2 - dn.2) = g at h7 h9
  generalize hG : max (lo.1 - dn.1) (lo.2 - dn.2) = G at h9
  generalize hm : min dn.1 dn.2 = m at h8 h9
  generalize hD : max (Y0.1 - Y1.1) (Y0.2 - Y1.2) = D at h9
  have h7 : 0 < g := by simpa [Nat.blt_eq] using h7
  have h8 : 0 < m := by simpa [Nat.blt_eq] using h8
  have g0 : (0 : ℝ) < g := by exact_mod_cast h7
  have m0 : (0 : ℝ) < m := by exact_mod_cast h8
  have h9 : (D : ℝ) * (4 * m * e + g * G) ≤ 4 * g * m * s := by exact_mod_cast h9
  have hYY : vl t Y1 ≤ vl t Y0 := by have := le_vl_sub ht (x := Y0) (y := Y1) (c := 0) (by omega) (by omega); push_cast at this; linarith
  have hDY : vl t Y0 - vl t Y1 ≤ D / 10 ^ 6 := vl_sub_le ht (by omega) (by omega)
  have hld : vl t dn ≤ vl t lo := by have := le_vl_sub ht (x := lo) (y := dn) (c := 0) (by omega) (by omega); push_cast at this; linarith
  have hlu : vl t lo ≤ vl t up := by have := le_vl_sub ht (x := up) (y := lo) (c := 0) (by omega) (by omega); push_cast at this; linarith
  have key := shift_real (D := (D : ℝ) / 10 ^ 6) (s := (s : ℝ) / 10 ^ 6) (e := (e : ℝ) / 10 ^ 6) (g := (g : ℝ) / 10 ^ 6) (G := (G : ℝ) / 10 ^ 6) (m := (m : ℝ) / 10 ^ 6)
    hx u0 u1 hlo hdn (by positivity) (le_vl ht (by omega) (by omega)) hld hlu (vl_sub_le ht (by omega) (by omega)) (by positivity)
    (le_vl_sub ht (by omega) (by omega)) (vl_sub_le ht (by omega) (by omega)) (by positivity) (by positivity) (by
      have := div_le_div_of_nonneg_right h9 (show (0 : ℝ) ≤ (10 ^ 6) ^ 3 by positivity)
      calc _ = (D : ℝ) * (4 * m * e + g * G) / (10 ^ 6) ^ 3 := by ring
        _ ≤ _ := this
        _ = _ := by ring) hv
  have : (v - u) * (vl t Y0 - vl t Y1) ≤ s / 10 ^ 6 := by
    rcases le_or_gt v u with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans (by positivity)
    · exact (mul_le_mul_of_nonneg_left hDY (by linarith)).trans key
  linarith

end

attribute [local irreducible] Wm H H1 ml ng sb ps mx nn ln iz b1 b4 b5 b8 b10 up1 up2 lin1 low1 tgtB finW

theorem leafS_ok {o : ℕ} {h1p : HP} {C : Con} (hC : conW o h1p true C = true) {k P0 P1 : ℕ} {B : Box} {d : LDat} {c0 c1 : ℕ} (hc : leafS o h1p C k P0 P1 B d c0 c1 = true)
    {p a ze th X Z : ℝ} (hp0 : (P0 : ℝ) / 100 ≤ p) (hp1 : p ≤ P1 / 100) (hM : B.Mem k a ze th) (_hz0 : 0 ≤ ze) (_hz1 : ze ≤ 1) (_hth : 1 ≤ th) (hZ : Z = ze * (1 - a))
    (hX : X = a - th * Z) : Cert 11 (1 / 10 ^ 5) 1 (1 / 100) p a (k / 1000) X Z [(h1p.kc / 1000, hcR h1p a)] := by
  obtain ⟨hOk, hedge, hE, ho, hh⟩ := conW_ok hC
  simp only [leafS, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := hc
  obtain ⟨x, y, t, env, aok⟩ := env_ok b1 hM
  have ht := aok.ht
  simp only [powS, Bool.and_eq_true] at b2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩, ⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩⟩, d1⟩, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩, d8⟩ := b2
  have p0 : 101 ≤ P0 := Nat.le_of_ble_eq_true q1
  have p01 : P0 < P1 := by simpa [Nat.blt_eq] using q2
  have p1 : P1 ≤ 511 := Nat.le_of_ble_eq_true q3
  have am0 : 0 < d.am := by simpa [Nat.blt_eq] using q4
  have am1 : d.am < 1000000 := by simpa [Nat.blt_eq] using q5
  obtain ⟨e0, sk0, k1, k2, z0⟩ := edB_ok ht (show P0 ≤ 511 by omega) q6
  obtain ⟨e1, sk1, k3, k4, z1⟩ := edB_ok ht p1 q7
  have s1 := Nat.le_of_ble_eq_true s1
  have s2 := Nat.le_of_ble_eq_true s2
  have s3 := Nat.le_of_ble_eq_true s3
  have s4 := Nat.le_of_ble_eq_true s4
  have x0 := pexp (show 100 ≤ P0 by omega)
  have x1 := pexp (show 100 ≤ P1 by omega)
  have y0 := sub100 (show 100 ≤ P0 by omega)
  have y1 := sub100 (show 100 ≤ P1 by omega)
  have a12 := aok.a0
  have a1 := aok.a1
  have a0 : 0 < a := by linarith
  have b0 : 0 < 1 - a := by linarith
  -- the powers at the ends
  have u1 : ((1 - a) / a) ^ ((P0 : ℝ) / 100 - 1) ≤ vl t d.E0.r1 := by rw [← x0]; exact up1_ok aok e0.r1 am0 am1 k1 d1
  have w0 : (1 / (2 * a)) ^ ((P0 : ℝ) / 100 - 1) ≤ vl t (dn2 d.E0.r2 d.g.q1) := by
    rw [← x0]; exact up2_ok aok (lp_Pk ht (by simp only [dn2]; omega)) am0 am1 k2 d2
  have w1 : (1 / (2 * a)) ^ ((P1 : ℝ) / 100 - 1) ≤ vl t (dn2 d.E1.r2 d.g.q1) := by
    rw [← x1]; exact up2_ok aok (lp_Pk ht (by simp only [dn2]; omega)) am0 am1 k4 d3
  have l1 : vl t d.E1.r1 ≤ ((1 - a) / a) ^ ((P1 : ℝ) / 100 - 1) := by rw [← y1]; exact low1_ok aok e1.r1 am0 am1 k3 d4
  have l0 : vl t (d.g.p1, d.g.p2) ≤ ((1 - a) / a) ^ ((P0 : ℝ) / 100 - 1) := by
    rw [← y0]; exact low1_ok aok (lp_Pk ht (Nat.le_of_ble_eq_true s5)) am0 am1 ((Nat.le_of_ble_eq_true s6).trans (by norm_num)) d5
  have L0 := lin1_ok aok e0.r1 e0.m1 e0.m2 sk0 d6
  have L1 := lin1_ok aok e1.r1 e1.m1 e1.m2 sk1 d7
  have hk : ((mkGeo k B).k : ℝ) / 1000 = k / 1000 := rfl
  have hPa : ((mkEnd P0 d.E0).P : ℝ) = P0 := rfl
  have hPb : ((mkEnd P1 d.E1).P : ℝ) = P1 := rfl
  obtain ⟨M, m1, m2⟩ := finW_sound env hOk e0 e0.r1 sk0 ho hh true c0 b3
  obtain ⟨M', m1', m2'⟩ := finW_sound env hOk e1 e0.r1 sk0 ho hh true c1 b4
  rw [hk] at m1 m1'
  rw [hPa] at m1 m2
  rw [hPb] at m1' m2'
  have hXe : a - th * (ze * (1 - a)) = X := by rw [hX, hZ]
  have hXe' : th * (ze * (1 - a)) = a - X := by rw [hX, hZ]; ring
  rw [← hZ] at m1 m2 m1' m2' hXe hXe'
  rw [hXe] at m1 m2 m1' m2'
  rw [hXe'] at m2 m2'
  have q0 : (101 : ℝ) ≤ P0 := by exact_mod_cast p0
  have q01 : (P0 : ℝ) < P1 := by exact_mod_cast p01
  have q1 : (P1 : ℝ) ≤ 511 := by exact_mod_cast p1
  have hp : 1 ≤ p := by linarith
  have hp6 : p ≤ 6 := by linarith
  have hg := unitOk p a hp hp6 a12.le
  have hx1 : (1 - a) / a ≤ 1 := by rw [div_le_one a0]; linarith
  have hy1 : 1 / (2 * a) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hx0 : 0 < (1 - a) / a := div_pos b0 a0
  have hy0 : 0 < 1 / (2 * a) := by positivity
  have hρ1 : ((1 - a) / a) ^ (p - 1) ≤ vl t d.E0.r1 := (Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)).trans u1
  have hρ2 : (1 / (2 * a)) ^ (p - 1) ≤ vl t d.E0.r2 := by
    have := (Real.rpow_le_rpow_of_exponent_ge hy0 hy1 (show (P0 : ℝ) / 100 - 1 ≤ p - 1 by linarith)).trans w0
    rw [vl_dn2 ht s1 s2]
    have : (0 : ℝ) ≤ (d.g.q1 : ℝ) / 10 ^ 6 := by positivity
    linarith
  -- lines between the ends
  have lines : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      ((1 - v) * vl t d.E0.r2 + v * vl t d.E1.r2) / 2 ≤ ((1 - v) * vl t d.E0.m1 + v * vl t d.E1.m1) * (1 / 2) +
        ((1 - v) * vl t d.E0.r1 + v * vl t d.E1.r1 - ((1 - v) * vl t d.E0.m1 + v * vl t d.E1.m1)) * (1 - a) ∧
      ((1 - v) * vl t d.E0.r2 + v * vl t d.E1.r2) / 2 ≤ ((1 - v) * vl t d.E0.m2 + v * vl t d.E1.m2) * (1 / 2) + (1 - ((1 - v) * vl t d.E0.m2 + v * vl t d.E1.m2)) * a := by
    intro v h0 h1
    have g1 := interp_le h0 h1 L0.1 L1.1
    have g2 := interp_le h0 h1 L0.2 L1.2
    constructor <;> linarith
  obtain ⟨wJ, mu0, mu1⟩ := hE rfl
  have hr1 : vl t d.E1.r1 ≤ ((1 - a) / a) ^ (p - 1) := l1.trans (Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith))
  obtain ⟨v, h0, h1, hv⟩ := exists_interp (Or.inr ⟨hr1, hρ1⟩)
  obtain ⟨u, u0, u1', hu⟩ := exists_interp (Or.inl ⟨hp0, hp1⟩)
  have hup : p - 1 = (1 - u) * ((P0 : ℝ) / 100 - 1) + u * (P1 / 100 - 1) := by rw [hu]; ring
  have hy : (1 / (2 * a)) ^ (p - 1) ≤ (1 - v) * vl t d.E0.r2 + v * vl t d.E1.r2 := by
    rw [vl_dn2 ht s1 s2, vl_dn2 ht s3 s4]
    refine le_trans ?_ (shB_ok ht d8 hx0 u0 u1' l0 l1 (by rw [← hup]; exact hv))
    rw [hup]
    exact (pow_interp hy0 u0 u1').trans (interp_le u0 u1' w0 w1)
  have L := linW_of_ends hOk hh hedge a0.le a1.le m1 m1' h0 h1 (p := p) (Or.inr ⟨mu0, mu1⟩)
  have cov := covers_ok hp a12 a1 (r2 := (1 - v) * vl t d.E0.r2 + v * vl t d.E1.r2) (le_of_eq hv) hy (lines v h0 h1).1 (lines v h0 h1).2 hρ1 hρ2
  simp only [ite_true] at L m2 m2'
  have hw : (1 : ℝ) ≤ C.wJ / 10 ^ 5 := by
    rw [le_div_iff₀ (by norm_num)]; have : (100000 : ℝ) ≤ C.wJ := by exact_mod_cast wJ
    linarith
  have hden : (mkW o h1p C a fun n => (1 - v) * M n + v * M' n).den p a X Z = C.wJ / 10 ^ 5 := by rw [denW_eq, mu0, mu1]; simp
  refine L.certE hg hp cov (T := Ftar a (((1 - a) / a) ^ (p - 1))) ?_ (by rw [hden]; exact hw) ?_
  · refine targetE p a _ hp a0 a1.le (le_of_eq ?_)
    rw [← Real.mul_rpow hx0.le a0.le]; congr 1; field_simp
  · rw [hden, rhsW_eq, hsum_combW, hv]
    have g := interp_le h0 h1 m2 m2'
    have e : (1 - v) * (Ftar a (vl t d.E0.r1) * (C.wJ / 10 ^ 5)) + v * (Ftar a (vl t d.E1.r1) * (C.wJ / 10 ^ 5)) =
        Ftar a ((1 - v) * vl t d.E0.r1 + v * vl t d.E1.r1) * (C.wJ / 10 ^ 5) := by unfold Ftar; ring
    rw [e] at g
    linarith

/-! ## Trees and parts -/

def okS (f o : ℕ) (h1p : HP) (C : Con) (k P0 P1 : ℕ) : Tree → Box → Bool
  | .leaf d c0 c1, B => (skipB h1p k B || skipF f k B || leafS o h1p C k P0 P1 B d c0 c1)
  | .sa m l r, B => okS f o h1p C k P0 P1 l { B with A1 := m } && okS f o h1p C k P0 P1 r { B with A0 := m }
  | .sz m l r, B => okS f o h1p C k P0 P1 l { B with z1 := m } && okS f o h1p C k P0 P1 r { B with z0 := m }
  | .sv m l r, B => okS f o h1p C k P0 P1 l { B with v1 := m } && okS f o h1p C k P0 P1 r { B with v0 := m }

theorem okS_sound {f o : ℕ} {h1p : HP} {C : Con} (hC : conW o h1p true C = true) {k P0 P1 : ℕ} {p a ze th X Z : ℝ} (hp0 : (P0 : ℝ) / 100 ≤ p) (hp1 : p ≤ P1 / 100) (hz0 : 0 ≤ ze) (hz1 : ze ≤ 1)
    (hth : 1 ≤ th) (hZ : Z = ze * (1 - a)) (hX : X = a - th * Z) (hk0 : 0 < k) (hk1 : k < 1000)
    (ha1 : a ≤ 1) (hcut : h1p.kc / 1000 * X + Z ≤ hcR h1p a) (hfar : (f : ℝ) / 10 ^ 6 ≤ a - X) :
    ∀ (T : Tree) (B : Box), okS f o h1p C k P0 P1 T B = true → B.Mem k a ze th → Cert 11 (1 / 10 ^ 5) 1 (1 / 100) p a (k / 1000) X Z [(h1p.kc / 1000, hcR h1p a)] := by
  intro T
  induction T with
  | leaf d c0 c1 =>
    intro B h hM
    simp only [okS, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact absurd h (skipB_sound (conW_ok hC).2.2.2.2 hk0 hk1 hM hz0 hth ha1 hZ hX hcut)
    · exact absurd h (skipF_sound hk0 hk1 hM hz0 hth hZ hX hfar)
    · exact leafS_ok hC h hp0 hp1 hM hz0 hz1 hth hZ hX
  | sa m l r hl hr =>
    intro B h hM
    simp only [okS, Bool.and_eq_true] at h
    rcases lt_or_ge (10 ^ 6 * a) (m : ℝ) with g | g
    · exact hl _ h.1 ⟨hM.a0, g, hM.z0, hM.z1, hM.v0, hM.v1⟩
    · exact hr _ h.2 ⟨g, hM.a1, hM.z0, hM.z1, hM.v0, hM.v1⟩
  | sz m l r hl hr =>
    intro B h hM
    simp only [okS, Bool.and_eq_true] at h
    rcases lt_or_ge (1024 * ze) (m : ℝ) with g | g
    · exact hl _ h.1 ⟨hM.a0, hM.a1, hM.z0, g, hM.v0, hM.v1⟩
    · exact hr _ h.2 ⟨hM.a0, hM.a1, g, hM.z1, hM.v0, hM.v1⟩
  | sv m l r hl hr =>
    intro B h hM
    simp only [okS, Bool.and_eq_true] at h
    rcases lt_or_ge (1024 * (th - 1) * k / (1000 - k)) (m : ℝ) with g | g
    · exact hl _ h.1 ⟨hM.a0, hM.a1, hM.z0, hM.z1, hM.v0, g⟩
    · exact hr _ h.2 ⟨hM.a0, hM.a1, hM.z0, hM.z1, g, hM.v1⟩

/-- A part of type E; the field `q.E` is not used. -/
def partS (kc d f k P0 P1 A0 A1 z0 z1 : ℕ) (q : PartW) : Bool := conW q.o ⟨kc, d, q.W⟩ true q.C && okS f q.o ⟨kc, d, q.W⟩ q.C k P0 P1 q.T ⟨A0, A1, z0, z1, 0, 1025⟩

theorem UpNear.stepS {kc d f k P0 P1 A0 A1 z z' : ℕ} (h : UpNear kc d f k P0 P1 A0 A1 z) (hk : Nat.blt 0 k && Nat.blt k 1000 && Nat.ble A1 1000000 = true) {q : PartW}
    (h' : partS kc d f k P0 P1 A0 A1 z z' q = true) : UpNear kc d f k P0 P1 A0 A1 z' := by
  intro p a ze th X Z hq z0 z1 t0 t1 hZ hX hX0 hd hf hz
  rcases lt_or_ge (1024 * ze) (z : ℝ) with g | g
  · exact h p a ze th X Z hq z0 z1 t0 t1 hZ hX hX0 hd hf g
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨k0, k1⟩, k4⟩ := hk
  have k0' : 0 < k := by simpa [Nat.blt_eq] using k0
  have k1' : k < 1000 := by simpa [Nat.blt_eq] using k1
  have k1 : (k : ℝ) < 1000 := by exact_mod_cast k1'
  have k4 : (A1 : ℝ) ≤ 1000000 := by exact_mod_cast Nat.le_of_ble_eq_true k4
  have d0 : (0 : ℝ) < 1000 - k := by linarith
  obtain ⟨g1, g2, g3, g4⟩ := hq
  simp only at g1 g2 g3 g4
  simp only [partS, Bool.and_eq_true] at h'
  have v0 : ((0 : ℕ) : ℝ) ≤ 1024 * (th - 1) * k / (1000 - k) := by
    have : 0 ≤ th - 1 := by linarith
    push_cast; positivity
  have v1 : 1024 * (th - 1) * k / (1000 - k) < ((1025 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ d0]
    have : th * k ≤ 1000 := by linarith
    push_cast; nlinarith
  exact okS_sound (h1p := ⟨kc, d, q.W⟩) h'.1 (by linarith) (by linarith) z0 z1 t0 hZ hX k0' k1' (by linarith) hd hf _ _ h'.2 ⟨g3, g4, g, hz, v0, v1⟩

end PowersFive.High
