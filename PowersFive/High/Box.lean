import PowersFive.High.Target

/-!
# One leaf

A leaf is a box for `(a, ze, th)` with the numbers for the powers at the two ends of the interval for `p`. `leafB` checks it, `leaf_ok` turns it into a
certificate for every point of the box.
-/

namespace PowersFive.High

open PowersFive.Dual Powers

/-! ## Computation -/

/-- Half-open intervals for `10⁶ a`, `1024 ze` and `1024 v`, where `th = 1 + v (1000 - k) / k`. -/
structure Box where
  A0 : ℕ
  A1 : ℕ
  z0 : ℕ
  z1 : ℕ
  v0 : ℕ
  v1 : ℕ

/-- The numbers for one end: values at `A0` and `A1`, and the constants `K` for the two upper bounds. -/
structure EDat where
  r1 : ℕ × ℕ
  m1 : ℕ × ℕ
  m2 : ℕ × ℕ
  T : ℕ × ℕ
  r2 : ℕ × ℕ
  K1 : ℕ
  K2 : ℕ

structure LDat where
  am : ℕ
  E0 : EDat
  E1 : EDat
  g : Tgt

def lp (x : ℕ × ℕ) : ℕ := ln x.1 x.2

def mkGeo (k : ℕ) (B : Box) : Geo where
  k := k
  q := 1000 - k
  D := 2000 * k * (1000 - k)
  a := ln B.A0 B.A1
  b := ln (1000000 - B.A0) (1000000 - B.A1)
  q0 := k * 2 ^ 20
  q1 := ⟨B.z0 * (1024 * k + B.v0 * (1000 - k)), B.z0 * (1024 * k + B.v1 * (1000 - k)), B.z1 * (1024 * k + B.v0 * (1000 - k)), B.z1 * (1024 * k + B.v1 * (1000 - k))⟩
  q2 := ⟨B.z0 * (1024 * k), B.z0 * (1024 * k), B.z1 * (1024 * k), B.z1 * (1024 * k)⟩

def boxB (k : ℕ) (B : Box) : Bool :=
  Nat.blt 0 k && Nat.blt k 1000 && Nat.blt 500000 B.A0 && Nat.blt B.A0 B.A1 && Nat.ble B.A1 1000000 && Nat.blt B.z0 B.z1 && Nat.ble B.z1 1025 &&
    Nat.blt B.v0 B.v1 && Nat.ble B.v1 1025

/-- Sizes of the numbers. -/
def edB (e : EDat) : Bool :=
  Nat.ble (e.r1.1 + e.r1.2) 8388608 && Nat.ble (e.m1.1 + e.m1.2) 8388608 && Nat.ble (e.m2.1 + e.m2.2) 8388608 && Nat.ble (e.T.1 + e.T.2) 8388608 &&
    Nat.ble (e.r2.1 + e.r2.2) 8388608 && Nat.ble e.K1 2097152 && Nat.ble e.K2 2097152

def mkEnd (P : ℕ) (e : EDat) : End := ⟨P, lp e.r1, lp e.m1, lp e.m2, lp e.T⟩

/-- Everything about the powers. -/
def powB (E : Bool) (P0 P1 : ℕ) (B : Box) (d : LDat) : Bool :=
  let a := ln B.A0 B.A1
  let b := ln (1000000 - B.A0) (1000000 - B.A1)
  let n0 := (P0 - 100) / 100
  let f0 := (P0 - 100) % 100
  let n1 := (P1 - 100) / 100
  let f1 := (P1 - 100) % 100
  Nat.ble 101 P0 && Nat.blt P0 P1 && Nat.ble P1 511 && Nat.blt 0 d.am && Nat.blt d.am 1000000 && edB d.E0 && edB d.E1 &&
    up1 n0 f0 d.am d.E0.K1 a b (lp d.E0.r1) && up2 n0 f0 d.am d.E0.K2 a (lp d.E0.r2) &&
    lin1 a b (lp d.E0.r1) (lp d.E0.m1) (lp d.E0.m2) (lp d.E0.r2) && lin1 a b (lp d.E1.r1) (lp d.E1.m1) (lp d.E1.m2) (lp d.E1.r2) &&
    (if E then low1 (P1 - 100) d.am d.E1.K1 a b (lp d.E1.r1) && Nat.beq (lp d.E1.r2) (lp d.E0.r2) else
      up1 n1 f1 d.am d.E1.K1 a b (lp d.E1.r1) && up2 n1 f1 d.am d.E1.K2 a (lp d.E1.r2) &&
        tgtB d.g (P0 - 100) (P1 - 100) d.am a B.A1 (lp d.E0.T) (lp d.E1.T))

/-- The whole check; `c0` and `c1` are the codes of the candidates. -/
def leafB (E : Bool) (C : Con) (k P0 P1 : ℕ) (B : Box) (d : LDat) (c0 c1 : ℕ) : Bool :=
  boxB k B && powB E P0 P1 B d && fin E C (mkGeo k B) (mkEnd P0 d.E0) (lp d.E0.r1) (lp d.E0.r2) c0 &&
    fin E C (mkGeo k B) (mkEnd P1 d.E1) (lp d.E0.r1) (lp d.E0.r2) c1

/-- The constants of a part. -/
def conB (E : Bool) (C : Con) : Bool :=
  Nat.ble C.wJ 1048576 && Nat.ble C.mu0 1048576 && Nat.ble C.mu1 1048576 && Nat.ble C.nu 16777216 && C.Lam.all (fun l => l.all fun x => Nat.ble x.natAbs 16777216) &&
    edgeB C && (!E || (Nat.ble 100000 C.wJ && Nat.beq C.mu0 0 && Nat.beq C.mu1 0))

/-! ## The constants -/

theorem conB_ok {E : Bool} {C : Con} (h : conB E C = true) : C.Ok ∧ edgeB C = true ∧ (E = true → 100000 ≤ C.wJ ∧ C.mu0 = 0 ∧ C.mu1 = 0) := by
  simp only [conB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3, Nat.le_of_ble_eq_true h4, fun n i => ?_⟩, h6, fun hE => ?_⟩
  · rw [List.all_eq_true] at h5
    by_cases hn : n < C.Lam.length
    · have h8 := h5 _ (List.getElem_mem hn)
      rw [List.all_eq_true] at h8
      rw [List.getD_eq_getElem _ _ hn]
      by_cases hi : i < C.Lam[n].length
      · rw [List.getD_eq_getElem _ _ hi]; exact Nat.le_of_ble_eq_true (h8 _ (List.getElem_mem hi))
      · rw [List.getD_eq_default _ _ (not_lt.1 hi)]; simp
    · rw [List.getD_eq_default _ _ (not_lt.1 hn)]; simp
  · rw [hE] at h7
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h7
    exact ⟨Nat.le_of_ble_eq_true h7.1.1, Nat.eq_of_beq_eq_true h7.1.2, Nat.eq_of_beq_eq_true h7.2⟩

/-! ## The cover -/

theorem covers_ok {p a r1 m1 m2 r2 ρ1 ρ2 : ℝ} (hp : 1 ≤ p) (ha : 1 / 2 < a) (ha1 : a < 1) (h1 : ((1 - a) / a) ^ (p - 1) ≤ r1) (h2 : (1 / (2 * a)) ^ (p - 1) ≤ r2)
    (l1 : r2 / 2 ≤ m1 * (1 / 2) + (r1 - m1) * (1 - a)) (l2 : r2 / 2 ≤ m2 * (1 / 2) + (1 - m2) * a) (h3 : ((1 - a) / a) ^ (p - 1) ≤ ρ1)
    (h4 : (1 / (2 * a)) ^ (p - 1) ≤ ρ2) : Covers (a ^ (p - 1)) p a (pcs a r1 m1 m2 ρ1 ρ2) := by
  have a0 : 0 < a := by linarith
  have b0 : 0 < 1 - a := by linarith
  have hg : 0 < a ^ (p - 1) := Real.rpow_pos_of_pos a0 _
  have e1 : (1 - a) ^ (p - 1) = a ^ (p - 1) * ((1 - a) / a) ^ (p - 1) := by
    rw [Real.div_rpow b0.le a0.le]; field_simp
  have e2 : (1 / 2 : ℝ) ^ (p - 1) = a ^ (p - 1) * (1 / (2 * a)) ^ (p - 1) := by
    rw [← Real.mul_rpow a0.le (by positivity)]; congr 1; field_simp
  have f1 : (1 - a) ^ p ≤ a ^ (p - 1) * (r1 * (1 - a)) := by
    rw [rpow_eq_mul hp b0.le, e1]
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg b0.le hg.le)
    linarith
  have f2 : (1 / 2 : ℝ) ^ p ≤ a ^ (p - 1) * (r2 / 2) := by
    rw [rpow_eq_mul hp (by norm_num), e2]
    have := mul_le_mul_of_nonneg_left h2 hg.le
    linarith
  refine covers_of_pieces hp le_rfl ?_ le_rfl fun l hl => ?_
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨le_rfl, le_rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · refine ⟨le_rfl, b0.le, ?_, ?_, ?_⟩
      · simp [Real.zero_rpow (show p ≠ 0 by linarith)]
      · simpa using f1
      · change (1 - a) ^ (p - 1) ≤ _; rw [e1]; exact mul_le_mul_of_nonneg_left h3 hg.le
    · refine ⟨b0.le, by change 1 - a ≤ 1 / 2; linarith, ?_, ?_, ?_⟩
      · refine f1.trans (le_of_eq ?_); change _ = a ^ (p - 1) * (m1 * (1 - a) + (r1 - m1) * (1 - a)); ring
      · exact f2.trans (mul_le_mul_of_nonneg_left l1 hg.le)
      · change (1 / 2 : ℝ) ^ (p - 1) ≤ _; rw [e2]; exact mul_le_mul_of_nonneg_left h4 hg.le
    · refine ⟨by norm_num, ha.le, f2.trans (mul_le_mul_of_nonneg_left l2 hg.le), ?_, ?_⟩
      · change a ^ p ≤ a ^ (p - 1) * (m2 * a + (1 - m2) * a)
        rw [rpow_eq_mul hp a0.le]; exact le_of_eq (by ring)
      · change a ^ (p - 1) ≤ a ^ (p - 1) * 1; rw [mul_one]

theorem pow_interp {x q0 q1 v : ℝ} (hx : 0 < x) (h0 : 0 ≤ v) (h1 : v ≤ 1) : x ^ ((1 - v) * q0 + v * q1) ≤ (1 - v) * x ^ q0 + v * x ^ q1 := by
  have := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ 1 - v by linarith) h0 (Real.rpow_nonneg hx.le q0) (Real.rpow_nonneg hx.le q1) (by ring)
  rw [← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, ← Real.rpow_add hx] at this
  rwa [show (1 - v) * q0 + v * q1 = q0 * (1 - v) + q1 * v by ring]

theorem interp_le {v x x' y y' : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) (h : x ≤ y) (h' : x' ≤ y') : (1 - v) * x + v * x' ≤ (1 - v) * y + v * y' :=
  add_le_add (mul_le_mul_of_nonneg_left h (by linarith)) (mul_le_mul_of_nonneg_left h' h0)

theorem exists_interp {x y z : ℝ} (h0 : x ≤ z ∧ z ≤ y ∨ y ≤ z ∧ z ≤ x) : ∃ v, 0 ≤ v ∧ v ≤ 1 ∧ z = (1 - v) * x + v * y := by
  by_cases h : x = y
  · subst h
    exact ⟨0, le_rfl, zero_le_one, by rcases h0 with h | h <;> linarith [h.1, h.2]⟩
  · have hd : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    refine ⟨(z - x) / (y - x), ?_, ?_, by field_simp; ring⟩
    · rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_nonneg (by linarith) (by linarith)
      · exact div_nonneg_of_nonpos (by linarith) (by linarith)
    · rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [div_le_one (lt_of_le_of_ne (by linarith) (Ne.symm hd))]; linarith
      · rw [div_le_one_of_neg (lt_of_le_of_ne (by linarith) hd)]; linarith

/-! ## The coordinates -/

/-- The point lies in the box. -/
structure Box.Mem (B : Box) (k : ℕ) (a ze th : ℝ) : Prop where
  a0 : (B.A0 : ℝ) ≤ 10 ^ 6 * a
  a1 : 10 ^ 6 * a < B.A1
  z0 : (B.z0 : ℝ) ≤ 1024 * ze
  z1 : 1024 * ze < B.z1
  v0 : (B.v0 : ℝ) ≤ 1024 * (th - 1) * k / (1000 - k)
  v1 : 1024 * (th - 1) * k / (1000 - k) < B.v1

/-- An affine coordinate on a half-open interval. -/
theorem coord {f0 f1 z : ℝ} (h0 : f0 ≤ z) (h1 : z < f1) : ∃ t, 0 ≤ t ∧ f0 + f1 * t = (1 + t) * z :=
  ⟨(z - f0) / (f1 - z), div_nonneg (by linarith) (by linarith), by have : f1 - z ≠ 0 := by linarith
                                                                   field_simp; ring⟩

attribute [local irreducible] Wm H H1 ml ng sb ps mx nn ln iz b1 b4 b5 b8 b10

theorem env_ok {k : ℕ} {B : Box} (hB : boxB k B = true) {a ze th : ℝ} (h : B.Mem k a ze th) :
    ∃ x y t, Env (mkGeo k B) x y t a ze th ∧ AOk t a (ln B.A0 B.A1) (ln (1000000 - B.A0) (1000000 - B.A1)) := by
  simp only [boxB, Bool.and_eq_true] at hB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩ := hB
  have k0 : 0 < k := by simpa [Nat.blt_eq] using c1
  have k1 : k < 1000 := by simpa [Nat.blt_eq] using c2
  have A0 : 500000 < B.A0 := by simpa [Nat.blt_eq] using c3
  have A01 : B.A0 < B.A1 := by simpa [Nat.blt_eq] using c4
  have A1 : B.A1 ≤ 1000000 := Nat.le_of_ble_eq_true c5
  have z1 : B.z1 ≤ 1025 := Nat.le_of_ble_eq_true c7
  have z0 : B.z0 ≤ 1025 := le_trans (le_of_lt (by simpa [Nat.blt_eq] using c6)) z1
  have v1 : B.v1 ≤ 1025 := Nat.le_of_ble_eq_true c9
  have v0 : B.v0 ≤ 1025 := le_trans (le_of_lt (by simpa [Nat.blt_eq] using c8)) v1
  obtain ⟨t, ht, et⟩ := coord h.a0 h.a1
  obtain ⟨x, hx, ex⟩ := coord h.z0 h.z1
  obtain ⟨y, hy, ey⟩ := coord h.v0 h.v1
  have k0' : (0 : ℝ) < k := by exact_mod_cast k0
  have k1' : (k : ℝ) < 1000 := by exact_mod_cast k1
  have q0' : (0 : ℝ) < 1000 - k := by linarith
  have hq : ((1000 - k : ℕ) : ℝ) = 1000 - k := by rw [Nat.cast_sub k1.le]; norm_num
  have ey' : (B.v0 + B.v1 * y) * (1000 - k) = (1 + y) * (1024 * (th - 1) * k) := by rw [ey]; field_simp
  have hA : Pk t 21 1 (ln B.A0 B.A1) (10 ^ 6 * (1 + t) * a) := (Pk.ln (by omega)).eq (by rw [et]; ring)
  have hA' : Pk t 21 1 (ln (1000000 - B.A0) (1000000 - B.A1)) (10 ^ 6 * (1 + t) * (1 - a)) := by
    refine (Pk.ln (by omega)).eq ?_
    rw [Nat.cast_sub (by omega), Nat.cast_sub A1]
    push_cast
    linear_combination -et
  have hth {v : ℕ} (hv : v ≤ 1025) : 1024 * k + v * (1000 - k) ≤ 2 ^ 20 + 1024 := by
    calc 1024 * k + v * (1000 - k) ≤ 1025 * k + 1025 * (1000 - k) := by gcongr; norm_num
      _ ≤ 2 ^ 20 + 1024 := by omega
  have hz {z s : ℕ} (hz : z ≤ 1025) (hs : s ≤ 2 ^ 20 + 1024) : z * s ≤ 2 ^ 31 := (Nat.mul_le_mul hz hs).trans (by norm_num)
  have hk2 : 1024 * k ≤ 2 ^ 20 + 1024 := by omega
  refine ⟨x, y, t, ⟨ht, hx, hy, k0, k1.le, by change 0 < 1000 - k; omega, by change 1000 - k ≤ 1000; omega, rfl, hA, hA', rfl, hz z0 (hth v0), hz z0 (hth v1),
    hz z1 (hth v0), hz z1 (hth v1), hz z0 hk2, hz z1 hk2, rfl, rfl, ?_, ?_⟩, ⟨ht, ?_, ?_, hA, hA'⟩⟩
  · simp only [mkGeo]
    push_cast
    rw [hq]
    have e : (B.z0 : ℝ) * (1024 * k + B.v0 * (1000 - k)) + B.z0 * (1024 * k + B.v1 * (1000 - k)) * y +
        x * (B.z1 * (1024 * k + B.v0 * (1000 - k)) + B.z1 * (1024 * k + B.v1 * (1000 - k)) * y) =
        (B.z0 + B.z1 * x) * (1024 * k * (1 + y) + (B.v0 + B.v1 * y) * (1000 - k)) := by ring
    rw [e, ex, ey']; ring
  · simp only [mkGeo]
    push_cast
    have e : (B.z0 : ℝ) * (1024 * k) + B.z0 * (1024 * k) * y + x * (B.z1 * (1024 * k) + B.z1 * (1024 * k) * y) = (B.z0 + B.z1 * x) * (1024 * k * (1 + y)) := by ring
    rw [e, ex]; ring
  · have := h.a0
    have h2 : (500000 : ℝ) < B.A0 := by exact_mod_cast A0
    linarith
  · have := h.a1
    have h2 : (B.A1 : ℝ) ≤ 1000000 := by exact_mod_cast A1
    linarith

end PowersFive.High
