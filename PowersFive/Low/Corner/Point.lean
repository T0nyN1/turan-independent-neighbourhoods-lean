import PowersFive.Low.Corner.Reg
import PowersFive.Low.Pw

/-!
# A real point of a corner region: values of the expressions and bounds for the powers

`Reg.Pt R v g p a k ze th`: at the box point `v` the base quantities of `R` have the values that belong to `(p, a, ze, th)` and to the slope `k`, and `A`, `B`, `T` are correct
bounds in units of `g`. Then the bounds for the four classes of types and the linear bounds are correct (`cls_ok`, `line_real`).
-/

namespace PowersFive.Low.Corner

open Finset Powers PowersFive.Dual

variable {v : ℕ → ℝ}

@[simp] theorem re_add (a b : Ex) : (a + b).re v = a.re v + b.re v := rfl
@[simp] theorem re_sub (a b : Ex) : (a - b).re v = a.re v - b.re v := rfl
@[simp] theorem re_mul (a b : Ex) : (a * b).re v = a.re v * b.re v := rfl
@[simp] theorem re_c (n d : ℕ) : (c n d).re v = n / d := by simp [c, Ex.re]
@[simp] theorem re_z0 : z0.re v = 0 := by simp [z0]
@[simp] theorem re_o1 : o1.re v = 1 := by simp [o1]
@[simp] theorem re_v (i : ℕ) : (Ex.v i).re v = v i := rfl
theorem re_m {n : ℕ} (d : ℕ) (hn : 0 < n) : (m n d).re v = -(n / d) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp [m, Ex.re, Int.negSucc_eq]; ring

@[simp] theorem re_pw (u : Ex) (n : ℕ) : (pw u n).re v = u.re v ^ n := by
  induction n with
  | zero => simp [pw]
  | succ n ih => rw [pow_succ, ← ih]; rfl

theorem re_sumE (l : List Ex) : (sumE l).re v = (l.map (Ex.re v)).sum := by
  induction l with
  | nil => simp [sumE]
  | cons a l ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl

namespace Reg

/-- The values at a real point. -/
structure Pt (R : Reg) (v : ℕ → ℝ) (g p a k ze th : ℝ) : Prop where
  hp : 1 ≤ p
  hp2 : p ≤ 2
  ha : 1 / 2 ≤ a
  ha1 : a < 1
  hk : 0 < k
  hk1 : k < 1
  hze : 0 ≤ ze
  hze1 : ze ≤ 1
  hth : 1 ≤ th
  hthk : th * k ≤ 1
  hg : 1 / 32 ≤ g
  eq : R.q.re v = p - 1
  ea : R.a.re v = a
  eb : R.b.re v = 1 - a
  eze : R.ze.re v = ze
  eth : R.th.re v = th
  ek : R.k.re v = k
  eik : R.ik.re v = 1 / k
  ei1k : R.i1k.re v = 1 / (1 - k)
  vh : 0 < R.vh.re v
  iro : 0 < R.iro.re v
  pA : a ^ (p - 1) ≤ g * R.A.re v
  pB : (1 - a) ^ (p - 1) ≤ g * R.B.re v
  pM : (R.vh.re v / R.iro.re v) ^ (p - 1) ≤ g * (1 - R.cc.re v * (p - 1))
  T : R.T.re v * g ≤ 24 * lam 5 p

variable {R : Reg} {g p a k ze th : ℝ}

namespace Pt

theorem g0 (h : R.Pt v g p a k ze th) : 0 < g := by linarith [h.hg]
theorem b0 (h : R.Pt v g p a k ze th) : 0 < 1 - a := by linarith [h.ha1]

theorem rZ (h : R.Pt v g p a k ze th) : R.Z.re v = ze * (1 - a) := by simp [Reg.Z, h.eze, h.eb]
theorem ru1 (h : R.Pt v g p a k ze th) : R.u1.re v = th * (ze * (1 - a)) := by simp [Reg.u1, h.eth, h.rZ]
theorem rX (h : R.Pt v g p a k ze th) : R.X.re v = a - th * (ze * (1 - a)) := by simp [Reg.X, h.ea, h.ru1]
theorem ru3 (h : R.Pt v g p a k ze th) : R.u3.re v = 1 - a - ze * (1 - a) := by simp [Reg.u3, h.eb, h.eze]; ring
theorem rpsi (h : R.Pt v g p a k ze th) : R.psi.re v = 1 - k * th := by simp [Reg.psi, h.ek, h.eth]
theorem rh (h : R.Pt v g p a k ze th) : R.h.re v = k * (a - th * (ze * (1 - a))) + ze * (1 - a) := by simp [Reg.h, h.ek, h.rX, h.rZ]
theorem rG (h : R.Pt v g p a k ze th) : R.G.re v = R.B.re v * (1 + (p - 1) * (ze * (th - 1))) := by
  simp only [Reg.G, re_mul, re_add, re_sub, re_o1, h.eq, h.eze, h.eth]; ring
theorem rW (h : R.Pt v g p a k ze th) : R.W.re v = R.B.re v * (1 + (p - 1) * (-ze)) := by
  simp only [Reg.W, re_mul, re_sub, re_o1, h.eq, h.eze]; ring
theorem rein (h : R.Pt v g p a k ze th) : R.ein.re v = 1 - (1 - a) * (1 - ze * (1 - k * th)) * (1 / k) := by simp [Reg.ein, h.eb, h.eze, h.rpsi, h.eik]
theorem re' (h : R.Pt v g p a k ze th) : R.e.re v = R.ein.re v - (1 - a) := by simp [Reg.e, h.eb]
theorem rr (h : R.Pt v g p a k ze th) : R.r.re v = ze * (1 - a) * (1 - k * th) * (1 / (1 - k)) := by simp [Reg.r, h.eb, h.eze, h.rpsi, h.ei1k]
theorem rvn (h : R.Pt v g p a k ze th) : R.vn.re v = (1 - R.cc.re v * (p - 1)) * (R.vh.re v + (p - 1) * (R.ein.re v * R.iro.re v - R.vh.re v)) := by
  simp [Reg.vn, h.eq]

/-- Four numbers for the atoms. -/
theorem at0 (h : R.Pt v g p a k ze th) (i : Fin 4) : atoms a (a - th * (ze * (1 - a))) (ze * (1 - a)) i = ![R.X.re v, R.u1.re v, R.Z.re v, R.u3.re v] i := by
  rw [h.rX, h.ru1, h.rZ, h.ru3]
  fin_cases i <;> simp [atoms]

/-- `((1 - a) (1 + x)) ^ q ≤ g B (1 + q x)` -/
theorem pBx (h : R.Pt v g p a k ze th) {x : ℝ} (hx : -1 ≤ x) : ((1 - a) * (1 + x)) ^ (p - 1) ≤ g * (R.B.re v * (1 + (p - 1) * x)) := by
  have hp := h.hp; have hp2 := h.hp2
  rw [Real.mul_rpow h.b0.le (by linarith)]
  have h1 := rpow_one_add_le_one_add_mul_self hx (show 0 ≤ p - 1 by linarith) (by linarith)
  calc _ ≤ (g * R.B.re v) * (1 + (p - 1) * x) := mul_le_mul h.pB h1 (Real.rpow_nonneg (by linarith) _) ((Real.rpow_nonneg h.b0.le _).trans h.pB)
    _ = _ := by ring

/-- The class bound of a type. -/
theorem cls_ok (h : R.Pt v g p a k ze th) {τ : Fin 4 → ℕ} {c : Fin 4 → ℝ} (hc : Point a k (a - th * (ze * (1 - a))) (ze * (1 - a)) [] τ c) :
    (∑ i, c i) ^ (p - 1) ≤ g * (R.cls (τ 1) (τ 2) (τ 3)).re v := by
  have hs : 0 ≤ ∑ i, c i := sum_nonneg fun i _ => hc.nonneg i
  have hq : 0 ≤ p - 1 := by linarith [h.hp]
  have c1 := hc.le 1; have c2 := hc.le 2; have c3 := hc.le 3
  simp only [atoms, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val] at c1 c2 c3
  by_cases hA : inA τ
  · have e1 : Nat.beq (τ 2 + τ 3) 0 = true := by rw [hA.1, hA.2]; rfl
    obtain ⟨z0, z1⟩ := hc.inA hA
    by_cases hN : inN τ
    · have e2 : Nat.beq (τ 1 + τ 3) 0 = true := by rw [hN.1, hN.2]; rfl
      have z2 := (hc.inN hN).2
      have : R.cls (τ 1) (τ 2) (τ 3) = R.W := by simp only [Reg.cls, e1, e2, Bool.cond_true]
      rw [this, h.rW]
      refine le_trans (Real.rpow_le_rpow hs ?_ hq) (h.pBx (by linarith [h.hze1]))
      rw [Fin.sum_univ_four, z0, z1, z2]; linarith
    · have e2 : Nat.beq (τ 1 + τ 3) 0 = false := by
        rcases hb : Nat.beq (τ 1 + τ 3) 0 with _ | _
        · rfl
        · exact absurd ⟨by have := Nat.eq_of_beq_eq_true hb; omega, by have := Nat.eq_of_beq_eq_true hb; omega⟩ hN
      have : R.cls (τ 1) (τ 2) (τ 3) = R.B := by simp only [Reg.cls, e1, e2, Bool.cond_true, Bool.cond_false]
      rw [this]
      refine le_trans (Real.rpow_le_rpow hs ?_ hq) h.pB
      rw [Fin.sum_univ_four, z0, z1]; linarith
  · have e1 : Nat.beq (τ 2 + τ 3) 0 = false := by
      rcases hb : Nat.beq (τ 2 + τ 3) 0 with _ | _
      · rfl
      · exact absurd ⟨by have := Nat.eq_of_beq_eq_true hb; omega, by have := Nat.eq_of_beq_eq_true hb; omega⟩ hA
    by_cases hN : inN τ
    · have e2 : Nat.beq (τ 1 + τ 3) 0 = true := by rw [hN.1, hN.2]; rfl
      obtain ⟨z0, z2⟩ := hc.inN hN
      have : R.cls (τ 1) (τ 2) (τ 3) = R.G := by simp only [Reg.cls, e1, e2, Bool.cond_true, Bool.cond_false]
      rw [this, h.rG]
      refine le_trans (Real.rpow_le_rpow hs ?_ hq) (h.pBx (by linarith [mul_nonneg h.hze (sub_nonneg.2 h.hth)]))
      rw [Fin.sum_univ_four, z0, z2]; linarith
    · have e2 : Nat.beq (τ 1 + τ 3) 0 = false := by
        rcases hb : Nat.beq (τ 1 + τ 3) 0 with _ | _
        · rfl
        · exact absurd ⟨by have := Nat.eq_of_beq_eq_true hb; omega, by have := Nat.eq_of_beq_eq_true hb; omega⟩ hN
      have : R.cls (τ 1) (τ 2) (τ 3) = R.A := by simp only [Reg.cls, e1, e2, Bool.cond_false]
      rw [this]
      exact (Real.rpow_le_rpow hs hc.sum hq).trans h.pA

/-- The linear bound for a type that is neither in `A` nor in `N(S)`. -/
theorem line_real (h : R.Pt v g p a k ze th) (he : 0 ≤ R.e.re v) (hr : 0 ≤ R.r.re v) (hrb : R.r.re v ≤ 1 - a) {co VA VB : ℝ} (hco : 0 < co)
    (h1 : co * R.B.re v ≤ VB) (h2 : co * R.vn.re v * R.ein.re v ≤ (VA * R.e.re v + VB * (1 - a)) * R.vh.re v)
    (h3 : co * R.A.re v * a ≤ VA * (a - R.r.re v) + VB * R.r.re v) (h4 : VB ≤ VA) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hyb : y ≤ 1 - a) (hxy : x + y ≤ a)
    (hl : k * x + y ≤ k * (a - th * (ze * (1 - a))) + ze * (1 - a)) : co * (x + y) ^ p ≤ g * (VA * x + VB * y) := by
  have hk := h.hk; have hk1 := h.hk1; have g0 := h.g0; have b0 := h.b0; have hp := h.hp; have vh := h.vh; have iro := h.iro
  have hk2 : 0 < 1 - k := by linarith
  have er : (1 - k) * R.r.re v = ze * (1 - a) * (1 - k * th) := by rw [h.rr]; field_simp
  have ee : k * R.e.re v = k * a - (1 - a) + (1 - k) * R.r.re v := by rw [er, h.re', h.rein]; field_simp; ring
  have eb : R.e.re v + (1 - a) = R.ein.re v := by rw [h.re']; ring
  have ei0 : 0 < R.ein.re v := by linarith
  have key := tri_ok (p := p) (a := a) (b := 1 - a) (k := k) (r := R.r.re v) (x := x) (y := y) (VA := g * VA / co) (VB := g * VB / co) hp hk hk1 hr hrb hx hy hyb hxy
    (by rw [er]; linarith) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4 g0.le) hco.le)
    (by rw [le_div_iff₀ hco]; calc _ ≤ (g * R.B.re v) * co := mul_le_mul_of_nonneg_right h.pB hco.le
          _ = g * (co * R.B.re v) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 g0.le) (e := R.e.re v) ee he ?_ ?_
  · calc co * (x + y) ^ p ≤ co * (g * VA / co * x + g * VB / co * y) := mul_le_mul_of_nonneg_left key hco.le
      _ = _ := by field_simp
  · -- the vertex `(e, b)`
    rw [eb]
    have m0 : 0 < R.vh.re v / R.iro.re v := div_pos vh iro
    have e1 : R.ein.re v = R.vh.re v / R.iro.re v * (1 + (R.ein.re v * R.iro.re v / R.vh.re v - 1)) := by field_simp; ring
    have g1 : -1 ≤ R.ein.re v * R.iro.re v / R.vh.re v - 1 := by linarith [div_pos (mul_pos ei0 iro) vh]
    have g2 := rpow_one_add_le_one_add_mul_self g1 (show 0 ≤ p - 1 by linarith) (by linarith [h.hp2])
    have g3 : R.ein.re v ^ (p - 1) ≤ (g * (1 - R.cc.re v * (p - 1))) * (1 + (p - 1) * (R.ein.re v * R.iro.re v / R.vh.re v - 1)) := by
      conv_lhs => rw [e1, Real.mul_rpow m0.le (by linarith)]
      exact mul_le_mul h.pM g2 (Real.rpow_nonneg (by linarith) _) ((Real.rpow_nonneg m0.le _).trans h.pM)
    have g4 : R.ein.re v ^ (p - 1) * R.vh.re v ≤ g * R.vn.re v := by
      refine (mul_le_mul_of_nonneg_right g3 vh.le).trans (le_of_eq ?_)
      rw [h.rvn]; field_simp
    have pw : R.ein.re v ^ p = R.ein.re v ^ (p - 1) * R.ein.re v := by rw [Real.rpow_sub_one ei0.ne', div_mul_cancel₀ _ ei0.ne']
    have g5 : co * R.ein.re v ^ p * R.vh.re v ≤ g * (VA * R.e.re v + VB * (1 - a)) * R.vh.re v := by
      calc co * R.ein.re v ^ p * R.vh.re v = (R.ein.re v ^ (p - 1) * R.vh.re v) * (co * R.ein.re v) := by rw [pw]; ring
        _ ≤ g * R.vn.re v * (co * R.ein.re v) := mul_le_mul_of_nonneg_right g4 (mul_pos hco ei0).le
        _ = g * (co * R.vn.re v * R.ein.re v) := by ring
        _ ≤ g * ((VA * R.e.re v + VB * (1 - a)) * R.vh.re v) := mul_le_mul_of_nonneg_left h2 g0.le
        _ = _ := by ring
    have g6 := le_of_mul_le_mul_right g5 vh
    have e2 : g * VA / co * R.e.re v + g * VB / co * (1 - a) = g * (VA * R.e.re v + VB * (1 - a)) / co := by ring
    rw [e2, le_div_iff₀ hco]; linarith
  · -- the vertex `(a - r, r)`
    have a0 : 0 < a := by linarith [h.ha]
    have pw : a ^ p = a ^ (p - 1) * a := by rw [Real.rpow_sub_one a0.ne', div_mul_cancel₀ _ a0.ne']
    have e2 : g * VA / co * (a - R.r.re v) + g * VB / co * R.r.re v = g * (VA * (a - R.r.re v) + VB * R.r.re v) / co := by ring
    rw [e2, le_div_iff₀ hco, pw]
    calc a ^ (p - 1) * a * co = a ^ (p - 1) * (a * co) := by ring
      _ ≤ g * R.A.re v * (a * co) := mul_le_mul_of_nonneg_right h.pA (by positivity)
      _ = g * (co * R.A.re v * a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 g0.le

end Pt

end Reg

end PowersFive.Low.Corner
