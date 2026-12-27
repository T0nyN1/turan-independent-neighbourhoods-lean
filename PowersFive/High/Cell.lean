import PowersFive.High.Box

/-!
# Leaves, trees and cells

`cellB` is the whole check for one cell `[P0, P1] × [A0, A1)`, `cell_ok` gives `RangeOn` for it.
-/

namespace PowersFive.High

open PowersFive.Dual Powers

set_option exponentiation.threshold 600

/-- The value of an affine function given by its values at the ends. -/
noncomputable def vl (t : ℝ) (x : ℕ × ℕ) : ℝ := (x.1 + x.2 * t) / (10 ^ 6 * (1 + t))

theorem lp_Pk {t : ℝ} (ht : 0 ≤ t) {x : ℕ × ℕ} (h : x.1 + x.2 ≤ 8388608) : Pk t 23 1 (lp x) (10 ^ 6 * (1 + t) * vl t x) := by
  have : 0 < 1 + t := by linarith
  exact (Pk.ln (x := x.1) (y := x.2) (by norm_num; exact h)).eq (by unfold vl; field_simp)

theorem pexp {P : ℕ} (h : 100 ≤ P) : (((P - 100) / 100 : ℕ) : ℝ) + (((P - 100) % 100 : ℕ) : ℝ) / 100 = P / 100 - 1 := by
  have h1 : 100 * ((P - 100) / 100) + (P - 100) % 100 + 100 = P := by omega
  have h2 : (100 : ℝ) * (((P - 100) / 100 : ℕ) : ℝ) + (((P - 100) % 100 : ℕ) : ℝ) + 100 = P := by exact_mod_cast h1
  linarith

theorem sub100 {P : ℕ} (h : 100 ≤ P) : ((P - 100 : ℕ) : ℝ) / 100 = P / 100 - 1 := by rw [Nat.cast_sub h]; push_cast; ring

/-- The facts about the powers. -/
structure Pows (E : Bool) (P0 P1 : ℕ) (t a : ℝ) (d : LDat) : Prop where
  p0 : 101 ≤ P0
  p01 : P0 < P1
  p1 : P1 ≤ 511
  e0 : EndOk t (mkEnd P0 d.E0) (vl t d.E0.r1) (vl t d.E0.m1) (vl t d.E0.m2) (vl t d.E0.T)
  e1 : EndOk t (mkEnd P1 d.E1) (vl t d.E1.r1) (vl t d.E1.m1) (vl t d.E1.m2) (vl t d.E1.T)
  s0 : Pk t 23 1 (lp d.E0.r2) (10 ^ 6 * (1 + t) * vl t d.E0.r2)
  u1 : ((1 - a) / a) ^ ((P0 : ℝ) / 100 - 1) ≤ vl t d.E0.r1
  u2 : (1 / (2 * a)) ^ ((P0 : ℝ) / 100 - 1) ≤ vl t d.E0.r2
  l0 : vl t d.E0.r2 / 2 ≤ vl t d.E0.m1 * (1 / 2) + (vl t d.E0.r1 - vl t d.E0.m1) * (1 - a) ∧ vl t d.E0.r2 / 2 ≤ vl t d.E0.m2 * (1 / 2) + (1 - vl t d.E0.m2) * a
  l1 : vl t d.E1.r2 / 2 ≤ vl t d.E1.m1 * (1 / 2) + (vl t d.E1.r1 - vl t d.E1.m1) * (1 - a) ∧ vl t d.E1.r2 / 2 ≤ vl t d.E1.m2 * (1 / 2) + (1 - vl t d.E1.m2) * a
  tE : E = true → vl t d.E1.r1 ≤ ((1 - a) / a) ^ ((P1 : ℝ) / 100 - 1) ∧ vl t d.E1.r2 = vl t d.E0.r2
  tS : E = false → ((1 - a) / a) ^ ((P1 : ℝ) / 100 - 1) ≤ vl t d.E1.r1 ∧ (1 / (2 * a)) ^ ((P1 : ℝ) / 100 - 1) ≤ vl t d.E1.r2 ∧
    (vl t d.E1.T - vl t d.E0.T) * ((P1 : ℝ) / 100 - P0 / 100) ≤ 4 * (4 + P0 / 100) * (d.g.e / 10 ^ 6) ∧
      ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ((1 - v) * vl t d.E0.T + v * vl t d.E1.T + d.g.e / 10 ^ 6) * a ^ ((1 - v) * ((P0 : ℝ) / 100) + v * (P1 / 100) - 1) ≤
        24 * Powers.lam 5 ((1 - v) * ((P0 : ℝ) / 100) + v * (P1 / 100))

theorem lp_inj {t : ℝ} {x y : ℕ × ℕ} (hx : x.1 + x.2 ≤ 8388608) (hy : y.1 + y.2 ≤ 8388608) (h : lp x = lp y) : vl t x = vl t y := by
  have e : ∀ z : ℕ × ℕ, lp z = z.1 + z.2 * 2 ^ 512 := fun _ => rfl
  have hb : (8388608 : ℕ) < 2 ^ 512 := by
    calc (8388608 : ℕ) = 2 ^ 23 := by norm_num
      _ < 2 ^ 512 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  rw [e, e] at h
  generalize 2 ^ 512 = W at h hb
  have h1 : x.1 = y.1 := by
    have h2 := congrArg (· % W) h
    simp only [Nat.add_mul_mod_self_right] at h2
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  have h3 : x.2 = y.2 := by
    rw [h1] at h
    exact Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel h)
  rw [Prod.ext h1 h3]

attribute [local irreducible] Wm H H1 ml ng sb ps mx nn ln iz b1 b4 b5 b8 b10 up1 up2 lin1 low1 tgtB fin

theorem edB_ok {t : ℝ} (ht : 0 ≤ t) {P : ℕ} (hP : P ≤ 511) {e : EDat} (h : edB e = true) :
    EndOk t (mkEnd P e) (vl t e.r1) (vl t e.m1) (vl t e.m2) (vl t e.T) ∧ Pk t 23 1 (lp e.r2) (10 ^ 6 * (1 + t) * vl t e.r2) ∧ e.K1 ≤ 2 ^ 21 ∧ e.K2 ≤ 2 ^ 21 ∧
      e.r2.1 + e.r2.2 ≤ 8388608 := by
  simp only [edB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨⟨hP, lp_Pk ht (Nat.le_of_ble_eq_true h1), lp_Pk ht (Nat.le_of_ble_eq_true h2), lp_Pk ht (Nat.le_of_ble_eq_true h3), lp_Pk ht (Nat.le_of_ble_eq_true h4)⟩,
    lp_Pk ht (Nat.le_of_ble_eq_true h5), (Nat.le_of_ble_eq_true h6).trans (by norm_num), (Nat.le_of_ble_eq_true h7).trans (by norm_num), Nat.le_of_ble_eq_true h5⟩

theorem pows_ok {E : Bool} {P0 P1 : ℕ} {B : Box} {d : LDat} {t a : ℝ} (h : AOk t a (ln B.A0 B.A1) (ln (1000000 - B.A0) (1000000 - B.A1))) (hA : a ≤ B.A1 / 10 ^ 6)
    (hc : powB E P0 P1 B d = true) : Pows E P0 P1 t a d := by
  simp only [powB, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, d1⟩, d2⟩, d3⟩, d4⟩, d5⟩ := hc
  have p0 : 101 ≤ P0 := Nat.le_of_ble_eq_true c1
  have p01 : P0 < P1 := by simpa [Nat.blt_eq] using c2
  have p1 : P1 ≤ 511 := Nat.le_of_ble_eq_true c3
  have am0 : 0 < d.am := by simpa [Nat.blt_eq] using c4
  have am1 : d.am < 1000000 := by simpa [Nat.blt_eq] using c5
  have ht := h.ht
  obtain ⟨e0, s0, k1, k2, z0⟩ := edB_ok ht (show P0 ≤ 511 by omega) c6
  obtain ⟨e1, s1, k3, k4, z1⟩ := edB_ok ht p1 c7
  have x0 := pexp (show 100 ≤ P0 by omega)
  have x1 := pexp (show 100 ≤ P1 by omega)
  have y0 := sub100 (show 100 ≤ P0 by omega)
  have y1 := sub100 (show 100 ≤ P1 by omega)
  refine ⟨p0, p01, p1, e0, e1, s0, ?_, ?_, lin1_ok h e0.r1 e0.m1 e0.m2 s0 d3, lin1_ok h e1.r1 e1.m1 e1.m2 s1 d4, fun hE => ?_, fun hE => ?_⟩
  · rw [← x0]; exact up1_ok h e0.r1 am0 am1 k1 d1
  · rw [← x0]; exact up2_ok h s0 am0 am1 k2 d2
  · rw [hE] at d5
    simp only [ite_true, Bool.and_eq_true] at d5
    refine ⟨?_, lp_inj z1 z0 (Nat.eq_of_beq_eq_true d5.2)⟩
    rw [← y1]; exact low1_ok h e1.r1 am0 am1 k3 d5.1
  · rw [hE] at d5
    simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at d5
    obtain ⟨⟨q1, q2⟩, q3⟩ := d5
    obtain ⟨g1, g2⟩ := tgtB_ok h e0.T e1.T am0 am1 hA q3
    rw [y0, y1] at g1
    rw [y0, y1] at g2
    refine ⟨by rw [← x1]; exact up1_ok h e1.r1 am0 am1 k3 q1, by rw [← x1]; exact up2_ok h s1 am0 am1 k4 q2, ?_, fun v hv0 hv1 => ?_⟩
    · linarith
    · have := g2 v hv0 hv1
      rw [show (1 - v) * ((P0 : ℝ) / 100 - 1) + v * (P1 / 100 - 1) = (1 - v) * ((P0 : ℝ) / 100) + v * (P1 / 100) - 1 by ring] at this
      rwa [show 1 + ((1 - v) * ((P0 : ℝ) / 100) + v * (P1 / 100) - 1) = (1 - v) * ((P0 : ℝ) / 100) + v * (P1 / 100) by ring] at this

/-! ## The final inequality between the ends -/

theorem fin_comb {v T0 T1 e w m p0 p1 V0 V1 σ : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hw : 0 ≤ w) (hm : 0 ≤ m) (he : 0 ≤ e) (hp0 : 0 ≤ p0) (hp : p0 ≤ p1)
    (h : (T1 - T0) * (p1 - p0) ≤ 4 * (4 + p0) * e) (h0 : V0 ≤ T0 * (w + (4 + p0) * m) - σ) (h1 : V1 ≤ T1 * (w + (4 + p1) * m) - σ) :
    (1 - v) * V0 + v * V1 + σ ≤ ((1 - v) * T0 + v * T1 + e) * (w + (4 + ((1 - v) * p0 + v * p1)) * m) := by
  have hv : 0 ≤ 1 - v := by linarith
  have g0 := mul_le_mul_of_nonneg_left h0 hv
  have g1 := mul_le_mul_of_nonneg_left h1 hv0
  have g2 := mul_le_mul_of_nonneg_left h (show 0 ≤ v * (1 - v) * m by positivity)
  have g3 : v * (1 - v) ≤ 1 / 4 := by nlinarith [sq_nonneg (v - 1 / 2)]
  have g4 := mul_le_mul_of_nonneg_right g3 (show 0 ≤ m * (4 * (4 + p0) * e) by positivity)
  have g5 : 0 ≤ e * w := mul_nonneg he hw
  have g6 : 0 ≤ e * (v * (p1 - p0) * m) := mul_nonneg he (mul_nonneg (mul_nonneg hv0 (by linarith)) hm)
  linarith

/-! ## A leaf -/

theorem leaf_ok {E : Bool} {C : Con} (hC : conB E C = true) {k P0 P1 : ℕ} {B : Box} {d : LDat} {c0 c1 : ℕ} (hc : leafB E C k P0 P1 B d c0 c1 = true)
    {p a ze th X Z : ℝ} (hp0 : (P0 : ℝ) / 100 ≤ p) (hp1 : p ≤ P1 / 100) (hM : B.Mem k a ze th) (hz0 : 0 ≤ ze) (hz1 : ze ≤ 1) (hth : 1 ≤ th) (hZ : Z = ze * (1 - a))
    (hX : X = a - th * Z) (hX0 : 0 ≤ X) : Cert 11 (1 / 10 ^ 5) 1 (1 / 100) p a (k / 1000) X Z [] := by
  obtain ⟨hOk, hedge, hE⟩ := conB_ok hC
  simp only [leafB, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := hc
  obtain ⟨x, y, t, env, aok⟩ := env_ok b1 hM
  have ht := aok.ht
  have hA1 : a ≤ B.A1 / 10 ^ 6 := by rw [le_div_iff₀ (by norm_num)]; linarith [hM.a1]
  have W := pows_ok aok hA1 b2
  have a12 := aok.a0
  have a1 := aok.a1
  have a0 : 0 < a := by linarith
  have b0 : 0 < 1 - a := by linarith
  have hk : ((mkGeo k B).k : ℝ) / 1000 = k / 1000 := rfl
  have hPa : ((mkEnd P0 d.E0).P : ℝ) = P0 := rfl
  have hPb : ((mkEnd P1 d.E1).P : ℝ) = P1 := rfl
  obtain ⟨M, m1, m2⟩ := fin_sound env hOk W.e0 W.e0.r1 W.s0 E c0 b3
  obtain ⟨M', m1', m2'⟩ := fin_sound env hOk W.e1 W.e0.r1 W.s0 E c1 b4
  rw [hk] at m1 m1'
  rw [hPa] at m1 m2
  rw [hPb] at m1' m2'
  have hXe : a - th * (ze * (1 - a)) = X := by rw [hX, hZ]
  have hXe' : th * (ze * (1 - a)) = a - X := by rw [hX, hZ]; ring
  rw [← hZ] at m1 m2 m1' m2' hXe hXe'
  rw [hXe] at m1 m2 m1' m2'
  rw [hXe'] at m2 m2'
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  have hZb : Z ≤ 1 - a := by rw [hZ]; exact mul_le_of_le_one_left b0.le hz1
  have hXa : X ≤ a := by rw [hX]; have : 0 ≤ th * Z := mul_nonneg (by linarith) hZ0
                         linarith
  have q0 : (101 : ℝ) ≤ P0 := by exact_mod_cast W.p0
  have q01 : (P0 : ℝ) < P1 := by exact_mod_cast W.p01
  have q1 : (P1 : ℝ) ≤ 511 := by exact_mod_cast W.p1
  have hp : 1 ≤ p := by linarith
  have hp6 : p ≤ 6 := by linarith
  have hg := unitOk p a hp hp6 a12.le
  have hx1 : (1 - a) / a ≤ 1 := by rw [div_le_one a0]; linarith
  have hy1 : 1 / (2 * a) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hx0 : 0 < (1 - a) / a := div_pos b0 a0
  have hy0 : 0 < 1 / (2 * a) := by positivity
  have hρ1 : ((1 - a) / a) ^ (p - 1) ≤ vl t d.E0.r1 := (Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)).trans W.u1
  have hρ2 : (1 / (2 * a)) ^ (p - 1) ≤ vl t d.E0.r2 := (Real.rpow_le_rpow_of_exponent_ge hy0 hy1 (by linarith)).trans W.u2
  -- lines between the ends
  have lines : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      ((1 - v) * vl t d.E0.r2 + v * vl t d.E1.r2) / 2 ≤ ((1 - v) * vl t d.E0.m1 + v * vl t d.E1.m1) * (1 / 2) +
        ((1 - v) * vl t d.E0.r1 + v * vl t d.E1.r1 - ((1 - v) * vl t d.E0.m1 + v * vl t d.E1.m1)) * (1 - a) ∧
      ((1 - v) * vl t d.E0.r2 + v * vl t d.E1.r2) / 2 ≤ ((1 - v) * vl t d.E0.m2 + v * vl t d.E1.m2) * (1 / 2) + (1 - ((1 - v) * vl t d.E0.m2 + v * vl t d.E1.m2)) * a := by
    intro v h0 h1
    have g1 := interp_le h0 h1 W.l0.1 W.l1.1
    have g2 := interp_le h0 h1 W.l0.2 W.l1.2
    constructor <;> linarith
  cases E with
  | false =>
    obtain ⟨w1, w2, w3, w4⟩ := W.tS rfl
    obtain ⟨v, h0, h1, hv⟩ := exists_interp (Or.inl ⟨hp0, hp1⟩)
    have L := lin_of_ends hOk hedge a0.le a1.le m1 m1' h0 h1 (Or.inl hv)
    have cov := covers_ok hp a12 a1 (r2 := (1 - v) * vl t d.E0.r2 + v * vl t d.E1.r2)
      (by rw [show p - 1 = (1 - v) * ((P0 : ℝ) / 100 - 1) + v * (P1 / 100 - 1) by rw [hv]; ring]; exact (pow_interp hx0 h0 h1).trans (interp_le h0 h1 W.u1 w1))
      (by rw [show p - 1 = (1 - v) * ((P0 : ℝ) / 100 - 1) + v * (P1 / 100 - 1) by rw [hv]; ring]; exact (pow_interp hy0 h0 h1).trans (interp_le h0 h1 W.u2 w2))
      (lines v h0 h1).1 (lines v h0 h1).2 hρ1 hρ2
    simp only [Bool.false_eq_true, ite_false] at L m2 m2'
    refine L.certS hg hp cov (T := (1 - v) * vl t d.E0.T + v * vl t d.E1.T + d.g.e / 10 ^ 6) ?_ hX0 hXa hZ0 hZb ?_
    · rw [hv]; exact w4 v h0 h1
    · rw [rhs_eq, den_eq, hsum_comb]
      have hm : 0 ≤ (C.mu0 : ℝ) / 10 ^ 5 * X + C.mu1 / 10 ^ 5 * (a - X) := by
        have : 0 ≤ a - X := by linarith
        positivity
      have := fin_comb h0 h1 (show (0 : ℝ) ≤ C.wJ / 10 ^ 5 by positivity) hm (show (0 : ℝ) ≤ d.g.e / 10 ^ 6 by positivity) (by linarith) (by linarith) w3 m2 m2'
      rw [← hv] at this
      linarith
  | true =>
    obtain ⟨w1, w2⟩ := W.tE rfl
    obtain ⟨wJ, mu0, mu1⟩ := hE rfl
    have hr1 : vl t d.E1.r1 ≤ ((1 - a) / a) ^ (p - 1) := w1.trans (Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith))
    obtain ⟨v, h0, h1, hv⟩ := exists_interp (Or.inr ⟨hr1, hρ1⟩)
    have L := lin_of_ends hOk hedge a0.le a1.le m1 m1' h0 h1 (p := p) (Or.inr ⟨mu0, mu1⟩)
    have cov := covers_ok hp a12 a1 (r2 := (1 - v) * vl t d.E0.r2 + v * vl t d.E1.r2) (le_of_eq hv) (by rw [w2]; linarith)
      (lines v h0 h1).1 (lines v h0 h1).2 hρ1 hρ2
    simp only [ite_true] at L m2 m2'
    have hw : (1 : ℝ) ≤ C.wJ / 10 ^ 5 := by
      rw [le_div_iff₀ (by norm_num)]; have : (100000 : ℝ) ≤ C.wJ := by exact_mod_cast wJ
      linarith
    have hden : (mkD C a fun n => (1 - v) * M n + v * M' n).den p a X Z = C.wJ / 10 ^ 5 := by rw [den_eq, mu0, mu1]; simp
    refine L.certE hg hp cov (T := Ftar a (((1 - a) / a) ^ (p - 1))) ?_ (by rw [hden]; exact hw) ?_
    · refine targetE p a _ hp a0 a1.le (le_of_eq ?_)
      rw [← Real.mul_rpow hx0.le a0.le]; congr 1; field_simp
    · rw [hden, rhs_eq, hsum_comb, hv]
      have g := interp_le h0 h1 m2 m2'
      have e : (1 - v) * (Ftar a (vl t d.E0.r1) * (C.wJ / 10 ^ 5)) + v * (Ftar a (vl t d.E1.r1) * (C.wJ / 10 ^ 5)) =
          Ftar a ((1 - v) * vl t d.E0.r1 + v * vl t d.E1.r1) * (C.wJ / 10 ^ 5) := by unfold Ftar; ring
      rw [e] at g
      linarith

/-! ## Trees -/

/-- A box is split in the first, second or third coordinate, or it is a leaf. -/
inductive Tree where
  | leaf (d : LDat) (c0 c1 : ℕ)
  | sa (m : ℕ) (l r : Tree)
  | sz (m : ℕ) (l r : Tree)
  | sv (m : ℕ) (l r : Tree)

def Tree.ok (E : Bool) (C : Con) (k P0 P1 : ℕ) : Tree → Box → Bool
  | .leaf d c0 c1, B => leafB E C k P0 P1 B d c0 c1
  | .sa m l r, B => l.ok E C k P0 P1 { B with A1 := m } && r.ok E C k P0 P1 { B with A0 := m }
  | .sz m l r, B => l.ok E C k P0 P1 { B with z1 := m } && r.ok E C k P0 P1 { B with z0 := m }
  | .sv m l r, B => l.ok E C k P0 P1 { B with v1 := m } && r.ok E C k P0 P1 { B with v0 := m }

theorem Tree.sound {E : Bool} {C : Con} (hC : conB E C = true) {k P0 P1 : ℕ} {p a ze th X Z : ℝ} (hp0 : (P0 : ℝ) / 100 ≤ p) (hp1 : p ≤ P1 / 100) (hz0 : 0 ≤ ze) (hz1 : ze ≤ 1)
    (hth : 1 ≤ th) (hZ : Z = ze * (1 - a)) (hX : X = a - th * Z) (hX0 : 0 ≤ X) :
    ∀ (T : Tree) (B : Box), T.ok E C k P0 P1 B = true → B.Mem k a ze th → Cert 11 (1 / 10 ^ 5) 1 (1 / 100) p a (k / 1000) X Z [] := by
  intro T
  induction T with
  | leaf d c0 c1 => exact fun B h hM => leaf_ok hC h hp0 hp1 hM hz0 hz1 hth hZ hX hX0
  | sa m l r hl hr =>
    intro B h hM
    simp only [Tree.ok, Bool.and_eq_true] at h
    rcases lt_or_ge (10 ^ 6 * a) (m : ℝ) with g | g
    · exact hl _ h.1 ⟨hM.a0, g, hM.z0, hM.z1, hM.v0, hM.v1⟩
    · exact hr _ h.2 ⟨g, hM.a1, hM.z0, hM.z1, hM.v0, hM.v1⟩
  | sz m l r hl hr =>
    intro B h hM
    simp only [Tree.ok, Bool.and_eq_true] at h
    rcases lt_or_ge (1024 * ze) (m : ℝ) with g | g
    · exact hl _ h.1 ⟨hM.a0, hM.a1, hM.z0, g, hM.v0, hM.v1⟩
    · exact hr _ h.2 ⟨hM.a0, hM.a1, g, hM.z1, hM.v0, hM.v1⟩
  | sv m l r hl hr =>
    intro B h hM
    simp only [Tree.ok, Bool.and_eq_true] at h
    rcases lt_or_ge (1024 * (th - 1) * k / (1000 - k)) (m : ℝ) with g | g
    · exact hl _ h.1 ⟨hM.a0, hM.a1, hM.z0, hM.z1, hM.v0, g⟩
    · exact hr _ h.2 ⟨hM.a0, hM.a1, hM.z0, hM.z1, g, hM.v1⟩

/-! ## Cells -/

/-- One part of a cell: `z0 ≤ 1024 ze < z1`. -/
structure Part where
  E : Bool
  C : Con
  T : Tree

/-- `100 p` in `[P0, P1]`, `10⁶ a` in `[A0, A1)`. -/
def cellSet (P0 P1 A0 A1 : ℕ) : Set (ℝ × ℝ) := {q | (P0 : ℝ) ≤ 100 * q.1 ∧ 100 * q.1 ≤ P1 ∧ (A0 : ℝ) ≤ 10 ^ 6 * q.2 ∧ 10 ^ 6 * q.2 < A1}

/-- The check for the part `z0 ≤ 1024 ze < z1` of a cell. -/
def partB (k P0 P1 A0 A1 z0 z1 : ℕ) (q : Part) : Bool := conB q.E q.C && q.T.ok q.E q.C k P0 P1 ⟨A0, A1, z0, z1, 0, 1025⟩

/-- A cell with two parts. -/
theorem cell_ok {k P0 P1 A0 A1 m : ℕ} {q r : Part} (hk : Nat.blt 0 k && Nat.blt k 1000 && Nat.ble 100 P0 && Nat.ble P1 600 && Nat.ble A1 1000000 = true)
    (h1 : partB k P0 P1 A0 A1 0 m q = true) (h2 : partB k P0 P1 A0 A1 m 1025 r = true) : RangeOn (cellSet P0 P1 A0 A1) := by
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩ := hk
  have k0 : (0 : ℝ) < k := by exact_mod_cast (by simpa [Nat.blt_eq] using k0 : 0 < k)
  have k1 : (k : ℝ) < 1000 := by exact_mod_cast (by simpa [Nat.blt_eq] using k1 : k < 1000)
  have k2 : (100 : ℝ) ≤ P0 := by exact_mod_cast Nat.le_of_ble_eq_true k2
  have k3 : (P1 : ℝ) ≤ 600 := by exact_mod_cast Nat.le_of_ble_eq_true k3
  have k4 : (A1 : ℝ) ≤ 1000000 := by exact_mod_cast Nat.le_of_ble_eq_true k4
  simp only [partB, Bool.and_eq_true] at h1 h2
  refine (special _).1 ⟨11, 1 / 10 ^ 5, 1, 1 / 100, by norm_num, one_pos, by norm_num, fun p a hq => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := hq
  simp only at g1 g2 g3 g4
  have d0 : (0 : ℝ) < 1000 - k := by linarith
  refine ⟨by linarith, by linarith, by linarith, k / 1000, by positivity, by linarith, fun ze th X Z z0 z1 t0 t1 hZ hX hX0 => ?_⟩
  have v0 : ((0 : ℕ) : ℝ) ≤ 1024 * (th - 1) * k / (1000 - k) := by
    have : 0 ≤ th - 1 := by linarith
    push_cast; positivity
  have v1 : 1024 * (th - 1) * k / (1000 - k) < ((1025 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ d0]
    have : th * k ≤ 1000 := by linarith
    push_cast; nlinarith
  rcases lt_or_ge (1024 * ze) (m : ℝ) with g | g
  · exact Tree.sound h1.1 (by linarith) (by linarith) z0 z1 t0 hZ hX hX0 _ _ h1.2 ⟨g3, g4, by push_cast; linarith, g, v0, v1⟩
  · exact Tree.sound h2.1 (by linarith) (by linarith) z0 z1 t0 hZ hX hX0 _ _ h2.2 ⟨g3, g4, g, by push_cast; linarith, v0, v1⟩

end PowersFive.High
