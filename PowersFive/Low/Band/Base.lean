import PowersFive.Low.Band.Power

/-!
# The regions of the band: one format for all q-boxes

`Par` are the numbers of a box: with the box variables `v 0, …, v 4`
* `q = q0 + q1 v0`, `d = a - 2/3 = d0 + d1 q + (W0 + W1 q) v1`, `ze = z0 + z1 q + (w0 + w1 q) v2`, `th = 1 + (1/k - 1) v3`, `k = kn / kd`,
* `lam = l0 + l1 q + (l2 + l3 q) v4`.
`Dat` are the multipliers, linear polynomials in `q`, `d`, `ze`. `regS` has the unit `(2/3) ^ q` and a constant target, `regA` and `regE` have the unit `a ^ q` and the target `F_p(a)`;
in `regE` the multipliers are exact at `ze = 0`. `certS`, `certA`, `certE` give the certificates. Data: `gen5/band_files.py`.
-/

namespace PowersFive.Low.Band

open Powers PowersFive.Dual PowersFive.Low.Corner

/-! ## The data -/

/-- The number `x.1 / x.2`. -/
def fr (x : ℤ × ℕ) : Ex := .c x.1 x.2
noncomputable def vl (x : ℤ × ℕ) : ℝ := x.1 / x.2

@[simp] theorem re_fr (v : ℕ → ℝ) (x : ℤ × ℕ) : (fr x).re v = vl x := rfl

structure Par where
  (q0 q1 d0 d1 W0 W1 z0 z1 w0 w1 : ℤ × ℕ) (kn kd : ℕ) (c1 c2 l0 l1 l2 l3 wt : ℤ × ℕ)

/-- The coefficients of `1, q, d, ze`, with a common denominator. -/
abbrev Li := ℤ × ℤ × ℤ × ℤ

structure Dat where
  (den : ℕ) (mu nu xs ys va vb ss : List Li)

namespace Par

variable (P : Par)

def q : Ex := fr P.q0 + fr P.q1 * .v 0
def d : Ex := fr P.d0 + (fr P.d1 * P.q + (fr P.W0 + fr P.W1 * P.q) * .v 1)
def a : Ex := c 2 3 + P.d
def b : Ex := c 1 3 - P.d
def ze : Ex := fr P.z0 + (fr P.z1 * P.q + (fr P.w0 + fr P.w1 * P.q) * .v 2)
def th : Ex := o1 + c (P.kd - P.kn) P.kn * .v 3
def lam : Ex := fr P.l0 + (fr P.l1 * P.q + (fr P.l2 + fr P.l3 * P.q) * .v 4)
def cc : Ex := fr P.c1 - fr P.c2 * P.q
def BS : Ex := (o1 - P.q * P.lam) * (o1 - c 3 1 * (P.q * P.d))
def TS : Ex := c 40 81 * (o1 - c 1 3 * (P.q * P.lam)) + (c 21 1250 + c 3 125 * P.q) * (P.q * P.q)
def AS : Ex := o1 + c 3 2 * (P.q * P.d)
def BA : Ex := o1 - P.q * (P.lam + c 9 2 * P.d)
def TA : Ex := c 4 1 * (P.a * P.a) * P.b * (P.a * P.a + P.b * P.b) + (P.a * P.a) * (P.a * P.a + c 6 1 * (P.b * P.b)) * (P.b * P.BA)
def Xw : Ex := P.a - P.th * (P.ze * P.b)
def wE : Ex := fr P.wt * (P.a * P.a * (P.a * P.a) * P.b - P.Xw * P.Xw * (P.Xw * P.Xw) * (P.b * (o1 - P.ze)))

/-- A linear polynomial. -/
def lin (D : ℕ) (x : Li) : Ex := .c x.1 D + (.c x.2.1 D * P.q + (.c x.2.2.1 D * P.d + .c x.2.2.2 D * P.ze))

end Par

/-- `1 + Σ mu i τ i` -/
def cofL (mu : List Ex) (t : Ty) : Ex := o1 + (mu.getD 0 z0 * c t.t0 1 + (mu.getD 1 z0 * c t.t1 1 + (mu.getD 2 z0 * c t.t2 1 + mu.getD 3 z0 * c t.t3 1)))

/-- The types `(i, 0, 0, j)`, with `j` odd or even. -/
def exA (t : Ty) : Bool := and (Nat.beq (t.t1 + t.t2) 0) (Nat.beq (Nat.mod t.t0 2) 1)
def exB (t : Ty) : Bool := and (Nat.beq (t.t1 + t.t2) 0) (Nat.beq (Nat.mod t.t0 2) 0)

/-- The coefficients `V`: `cof` (times the bound for the power in the exact types) plus a linear polynomial (times `ze` for type E). -/
def mkV (P : Par) (D : ℕ) (E : Bool) (mu : List Ex) (ex : Ty → Bool) (U : Ex) (l : List Li) : List Ex :=
  tyL.zipWith (fun t x => (bif ex t then cofL mu t * U else cofL mu t) + (bif and E (ex t) then P.ze * P.lin D x else P.lin D x)) l

def regS (P : Par) (D : Dat) : Reg :=
  let mu := D.mu.map (P.lin D.den)
  ⟨P.q, P.a, P.b, P.ze, P.th, P.AS, P.BS, P.TS, o1, P.cc, c (3 * P.kn) (3 * P.kn - P.kd), c P.kn P.kd, c P.kd P.kn, c P.kd (P.kd - P.kn), fr P.wt, mu, D.nu.map (P.lin D.den),
    D.xs.map (P.lin D.den), D.ys.map (P.lin D.den), mkV P D.den false mu exA P.AS D.va, mkV P D.den false mu exB P.BS D.vb, D.ss.map (P.lin D.den)⟩

def regA (P : Par) (E : Bool) (D : Dat) : Reg :=
  let mu := D.mu.map (P.lin D.den)
  ⟨P.q, P.a, P.b, P.ze, P.th, o1, P.BA, P.TA, P.a, P.cc, c (2 * P.kn) (3 * P.kn - P.kd), c P.kn P.kd, c P.kd P.kn, c P.kd (P.kd - P.kn), bif E then P.wE else fr P.wt, mu,
    D.nu.map (P.lin D.den), D.xs.map (P.lin D.den), D.ys.map (P.lin D.den), mkV P D.den E mu exA o1 D.va, mkV P D.den E mu exB P.BA D.vb, D.ss.map (P.lin D.den)⟩

/-! ## A real point -/

/-- The real point `(p, a, ze, th)` belongs to the box. -/
structure Par.In (P : Par) (p a ze th : ℝ) : Prop where
  h0 : 0 < p - 1
  h1 : p - 1 ≤ 1 / 10
  ha : 1 / 2 ≤ a
  ha1 : a < 1
  hz0 : 0 ≤ ze
  hz1 : ze ≤ 1
  ht : 1 ≤ th
  htk : th * (P.kn / P.kd) ≤ 1
  pq : 0 < vl P.q1
  pd : 0 < vl P.W0 + vl P.W1 * (p - 1)
  pz : 0 < vl P.w0 + vl P.w1 * (p - 1)
  q0 : vl P.q0 ≤ p - 1
  q1 : p - 1 ≤ vl P.q0 + vl P.q1
  d0 : vl P.d0 + vl P.d1 * (p - 1) ≤ a - 2 / 3
  d1 : a - 2 / 3 ≤ vl P.d0 + vl P.d1 * (p - 1) + (vl P.W0 + vl P.W1 * (p - 1))
  z0 : vl P.z0 + vl P.z1 * (p - 1) ≤ ze
  z1 : ze ≤ vl P.z0 + vl P.z1 * (p - 1) + (vl P.w0 + vl P.w1 * (p - 1))

/-- The numbers are consistent. -/
structure Par.Ok (P : Par) : Prop where
  k0 : 0 < P.kn
  k1 : P.kn < P.kd
  k3 : P.kd < 3 * P.kn
  c0 : 0 ≤ vl P.c1
  c1 : vl P.c1 ≤ 250
  c2 : (3 * P.kn - P.kd) / (2 * P.kn) ≤ (1 - vl P.c1 / 250) ^ 250
  c3 : vl P.c1 ^ 2 / 2 ≤ vl P.c2

variable {P : Par} {p a ze th : ℝ}

theorem div_box {x m w : ℝ} (hw : 0 < w) (h : m ≤ x) (h' : x ≤ m + w) : 0 ≤ (x - m) / w ∧ (x - m) / w ≤ 1 :=
  ⟨div_nonneg (by linarith) hw.le, (div_le_one hw).2 (by linarith)⟩

/-- The box point with the given values; `l` is the value of `lam`. -/
theorem point (hO : P.Ok) (h : P.In p a ze th) {l : ℝ} (pl : 0 < vl P.l2 + vl P.l3 * (p - 1)) (h1 : vl P.l0 + vl P.l1 * (p - 1) ≤ l)
    (h2 : l ≤ vl P.l0 + vl P.l1 * (p - 1) + (vl P.l2 + vl P.l3 * (p - 1))) :
    ∃ v : ℕ → ℝ, (∀ i, 0 ≤ v i ∧ v i ≤ 1) ∧ P.q.re v = p - 1 ∧ P.d.re v = a - 2 / 3 ∧ P.ze.re v = ze ∧ P.th.re v = th ∧ P.lam.re v = l := by
  have hk0 : (0 : ℝ) < P.kn := by exact_mod_cast hO.k0
  have hk1 : (P.kn : ℝ) < P.kd := by exact_mod_cast hO.k1
  have hk2 : ((P.kd - P.kn : ℕ) : ℝ) = P.kd - P.kn := Nat.cast_sub hO.k1.le
  have kw : (0 : ℝ) < (P.kd - P.kn) / P.kn := div_pos (by linarith) hk0
  have t1 : th ≤ 1 + (P.kd - P.kn) / P.kn := by
    have := h.htk
    rw [mul_div_assoc', div_le_one (by linarith)] at this
    rw [show 1 + ((P.kd : ℝ) - P.kn) / P.kn = P.kd / P.kn by field_simp; ring, le_div_iff₀ hk0]; exact this
  have hv := bx_mem (div_box h.pq h.q0 h.q1) (div_box h.pd h.d0 h.d1) (div_box h.pz h.z0 h.z1) (div_box kw h.ht t1) (div_box pl h1 h2)
  have eq : P.q.re (bx ((p - 1 - vl P.q0) / vl P.q1) ((a - 2 / 3 - (vl P.d0 + vl P.d1 * (p - 1))) / (vl P.W0 + vl P.W1 * (p - 1)))
      ((ze - (vl P.z0 + vl P.z1 * (p - 1))) / (vl P.w0 + vl P.w1 * (p - 1))) ((th - 1) / ((P.kd - P.kn) / P.kn))
      ((l - (vl P.l0 + vl P.l1 * (p - 1))) / (vl P.l2 + vl P.l3 * (p - 1)))) = p - 1 := by
    simp only [Par.q, re_add, re_mul, re_fr, re_v, bx]; rw [mul_div_cancel₀ _ h.pq.ne']; ring
  refine ⟨_, hv, eq, ?_, ?_, ?_, ?_⟩
  · simp only [Par.d, re_add, re_mul, re_fr, re_v, eq, bx]; rw [mul_div_cancel₀ _ h.pd.ne']; ring
  · simp only [Par.ze, re_add, re_mul, re_fr, re_v, eq, bx]; rw [mul_div_cancel₀ _ h.pz.ne']; ring
  · simp only [Par.th, re_add, re_mul, re_c, re_o1, re_v, bx, hk2]; rw [mul_div_cancel₀ _ kw.ne']; ring
  · simp only [Par.lam, re_add, re_mul, re_fr, re_v, eq, bx]; rw [mul_div_cancel₀ _ pl.ne']; ring

theorem re_cc {v : ℕ → ℝ} (e : P.q.re v = p - 1) : P.cc.re v = vl P.c1 - vl P.c2 * (p - 1) := by simp [Par.cc, e]

theorem Par.Ok.rho (hO : P.Ok) (h0 : 0 ≤ p - 1) {v : ℕ → ℝ} (e : P.q.re v = p - 1) :
    ((3 * P.kn - P.kd) / (2 * P.kn) : ℝ) ^ (p - 1) ≤ 1 - P.cc.re v * (p - 1) := by
  have hk0 : (0 : ℝ) < P.kn := by exact_mod_cast hO.k0
  have hk3 : (P.kd : ℝ) < 3 * P.kn := by exact_mod_cast hO.k3
  rw [re_cc e]
  exact rho2 (div_pos (by linarith) (by linarith)) hO.c0 hO.c1 hO.c2 hO.c3 h0

/-- The base quantities for the unit `(2/3) ^ q`. -/
theorem ptS (hO : P.Ok) (h : P.In p a ze th) {D : Dat} {v : ℕ → ℝ} (eq : P.q.re v = p - 1) (ed : P.d.re v = a - 2 / 3) (eze : P.ze.re v = ze) (eth : P.th.re v = th)
    (el : P.lam.re v = l2 (p - 1)) : (regS P D).Pt v ((2 / 3) ^ (p - 1)) p a (P.kn / P.kd) ze th := by
  have hk0 : (0 : ℝ) < P.kn := by exact_mod_cast hO.k0
  have hk1 : (P.kn : ℝ) < P.kd := by exact_mod_cast hO.k1
  have hk3 : (P.kd : ℝ) < 3 * P.kn := by exact_mod_cast hO.k3
  have hk2 : ((P.kd - P.kn : ℕ) : ℝ) = P.kd - P.kn := Nat.cast_sub hO.k1.le
  have hk4 : ((3 * P.kn - P.kd : ℕ) : ℝ) = 3 * P.kn - P.kd := by rw [Nat.cast_sub hO.k3.le]; push_cast; ring
  have h2 := pow2 h.h0 h.h1 (x := a - 2 / 3) (by linarith [h.ha]) (by linarith [h.ha1])
  have h3 := target2 h.h0 h.h1
  have hr := hO.rho h.h0.le eq
  rw [show 2 / 3 + (a - 2 / 3) = a by ring, show 1 / 3 - (a - 2 / 3) = 1 - a by ring] at h2
  rw [show 1 + (p - 1) = p by ring] at h3
  refine ⟨by linarith [h.h0], by linarith [h.h1], h.ha, h.ha1, div_pos hk0 (by linarith), (div_lt_one (by linarith)).2 hk1, h.hz0, h.hz1, h.ht, h.htk, (unit2 h.h0.le h.h1).1, eq,
    ?_, ?_, eze, eth, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [regS, Par.a, re_add, re_c, ed]; push_cast; ring
  · simp only [regS, Par.b, re_sub, re_c, ed]; push_cast; ring
  · simp [regS]
  · simp [regS]
  · simp only [regS, re_c, hk2]; rw [one_sub_div (hk0.trans hk1).ne', one_div_div]
  · simp [regS]
  · simp only [regS, re_c, hk4]; push_cast; exact div_pos (by linarith) (by linarith)
  · simp only [regS, Par.AS, re_add, re_mul, re_o1, re_c, eq, ed]; push_cast; exact h2.1
  · simp only [regS, Par.BS, re_sub, re_mul, re_o1, re_c, eq, ed, el]; push_cast; rw [div_one]; exact h2.2
  · have e : (regS P D).vh.re v / (regS P D).iro.re v = 2 / 3 * ((3 * P.kn - P.kd) / (2 * P.kn)) := by
      simp only [regS, re_c, re_o1, hk4]; push_cast; have := (sub_pos.2 hk3).ne'; field_simp
    rw [e, Real.mul_rpow (by norm_num) (div_nonneg (by linarith) (by linarith))]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  · simp only [regS, Par.TS, re_add, re_sub, re_mul, re_o1, re_c, eq, el]; push_cast; exact h3

/-- The base quantities for the unit `a ^ q`. -/
theorem ptA (hO : P.Ok) (h : P.In p a ze th) {D : Dat} {E : Bool} {v : ℕ → ℝ} (eq : P.q.re v = p - 1) (ed : P.d.re v = a - 2 / 3) (eze : P.ze.re v = ze) (eth : P.th.re v = th)
    (el : P.lam.re v = l5 (p - 1) a) : (regA P E D).Pt v (a ^ (p - 1)) p a (P.kn / P.kd) ze th := by
  have hk0 : (0 : ℝ) < P.kn := by exact_mod_cast hO.k0
  have hk1 : (P.kn : ℝ) < P.kd := by exact_mod_cast hO.k1
  have hk3 : (P.kd : ℝ) < 3 * P.kn := by exact_mod_cast hO.k3
  have hk2 : ((P.kd - P.kn : ℕ) : ℝ) = P.kd - P.kn := Nat.cast_sub hO.k1.le
  have hk4 : ((3 * P.kn - P.kd : ℕ) : ℝ) = 3 * P.kn - P.kd := by rw [Nat.cast_sub hO.k3.le]; push_cast; ring
  have hr := hO.rho h.h0.le eq
  have a0 : 0 < a := by linarith [h.ha]
  have b0 : 0 < 1 - a := by linarith [h.ha1]
  have ea : P.a.re v = a := by simp only [Par.a, re_add, re_c, ed]; push_cast; ring
  have eb : P.b.re v = 1 - a := by simp only [Par.b, re_sub, re_c, ed]; push_cast; ring
  have eB : P.BA.re v = ((1 - a) / a) ^ (p - 1) := by
    simp only [Par.BA, re_add, re_sub, re_mul, re_o1, re_c, eq, ed, el]; push_cast
    rw [l5, sub_add_cancel, mul_div_cancel₀ _ h.h0.ne', sub_sub_cancel]
  have e1 : (1 - a) ^ (p - 1) = a ^ (p - 1) * P.BA.re v := by
    rw [eB, Real.div_rpow b0.le a0.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos a0 _).ne']
  have g : 1 / 32 ≤ a ^ (p - 1) := by
    have := Real.rpow_le_rpow_of_exponent_ge a0 h.ha1.le (show p - 1 ≤ 1 by linarith [h.h1])
    rw [Real.rpow_one] at this
    linarith [h.ha]
  refine ⟨by linarith [h.h0], by linarith [h.h1], h.ha, h.ha1, div_pos hk0 (by linarith), (div_lt_one (by linarith)).2 hk1, h.hz0, h.hz1, h.ht, h.htk, g, eq,
    ea, eb, eze, eth, ?_, ?_, ?_, ?_, ?_, ?_, e1.le, ?_, ?_⟩
  · simp [regA]
  · simp [regA]
  · simp only [regA, re_c, hk2]; rw [one_sub_div (hk0.trans hk1).ne', one_div_div]
  · simp only [regA, ea]; exact a0
  · simp only [regA, re_c, hk4]; push_cast; exact div_pos (by linarith) (by linarith)
  · simp only [regA, re_o1, mul_one]; exact le_rfl
  · have e : (regA P E D).vh.re v / (regA P E D).iro.re v = a * ((3 * P.kn - P.kd) / (2 * P.kn)) := by
      simp only [regA, re_c, ea, hk4]; push_cast; have := (sub_pos.2 hk3).ne'; field_simp
    rw [e, Real.mul_rpow a0.le (div_nonneg (by linarith) (by linarith))]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  · have e : (regA P E D).T.re v = Ftar a (P.BA.re v) := by
      simp only [regA, Par.TA, re_add, re_mul, re_c, ea, eb, Ftar]; push_cast; ring
    rw [e]; exact targetE p a _ (by linarith [h.h0]) a0 h.ha1.le (by rw [e1, mul_comm])

/-! ## The certificates -/

/-- All conditions hold in the box. -/
def AllGood (R : Reg) : Prop := ∀ v : ℕ → ℝ, (∀ i, 0 ≤ v i ∧ v i ≤ 1) → R.Good v

theorem allGood {R : Reg} {b b' : Box} (h : chkL b [R.main tyL eyL] = true) (h' : chkL b' (R.side tyL eyL) = true) : AllGood R :=
  fun _ hv => ⟨fun _ he => re_nonneg h' he hv, re_nonneg h (List.mem_singleton_self _) hv⟩

theorem certS {D : Dat} (hG : AllGood (regS P D)) (hO : P.Ok) (h : P.In p a ze th) (e0 : vl P.l0 = 693147 / 1000000) (e1 : vl P.l1 = -(240227 / 1000000))
    (e2 : vl P.l2 = 1 / 1000000) (e3 : 74006 / 1000000 * (vl P.q0 + vl P.q1) ≤ vl P.l3) (e4 : vl P.q0 + vl P.q1 ≤ 1 / 10) :
    CertS 1000 (vl P.wt) p a (P.kn / P.kd) (a - th * (ze * (1 - a))) (ze * (1 - a)) [] := by
  have hl := half_box h.h0 h.q1 e4 e3
  have l3 : 0 ≤ vl P.l3 := by
    have : 0 ≤ 74006 / 1000000 * (vl P.q0 + vl P.q1) := mul_nonneg (by norm_num) (by linarith [h.h0, h.q1])
    linarith
  obtain ⟨v, hv, eq, ed, ez, et, el⟩ := point hO h (l := l2 (p - 1)) (by rw [e2]; have := mul_nonneg l3 h.h0.le; linarith) (by rw [e0, e1]; exact hl.1)
    (by rw [e0, e1, e2]; exact hl.2)
  exact Reg.certS (ptS hO h eq ed ez et el) (hG v hv) le_rfl

/-- The box of `lam` for the unit `a ^ q`; `D` is a bound for `a - 2/3`. -/
structure Par.LA (P : Par) (D : ℝ) : Prop where
  q0 : 0 < vl P.q0
  q1 : vl P.q0 + vl P.q1 ≤ 1 / 10
  D1 : D ≤ 1 / 50
  l1 : vl P.l1 = 0
  l3 : vl P.l3 = 0
  l2 : 0 < vl P.l2
  lo : vl P.l0 ≤ 693147 / 1000000 - 9 / 8 * D ^ 2 - (vl P.q0 + vl P.q1) / 2 * (693148 / 1000000 + 9 / 2 * D + 10 * D ^ 2) ^ 2
  hi : 693148 / 1000000 + 10 * D ^ 2 - vl P.q0 * ((693147 / 1000000) ^ 2 * (1 / 2 - 2 / 9 * ((vl P.q0 + vl P.q1) * (693148 / 1000000 + 9 / 2 * D + 10 * D ^ 2)))) ≤
    vl P.l0 + vl P.l2

theorem pointA {B : ℝ} (hO : P.Ok) (h : P.In p a ze th) (hL : P.LA B) (ha : 0 ≤ a - 2 / 3) (hB : a - 2 / 3 ≤ B) :
    ∃ v : ℕ → ℝ, (∀ i, 0 ≤ v i ∧ v i ≤ 1) ∧ P.q.re v = p - 1 ∧ P.d.re v = a - 2 / 3 ∧ P.ze.re v = ze ∧ P.th.re v = th ∧ P.lam.re v = l5 (p - 1) a := by
  have hl := quot_box hL.q0 h.q0 h.q1 hL.q1 ha hB hL.D1 hL.lo hL.hi
  exact point hO h (by rw [hL.l3]; linarith [hL.l2]) (by rw [hL.l1]; linarith [hl.1]) (by rw [hL.l1, hL.l3]; linarith [hl.2])

theorem certA {D : Dat} {B : ℝ} (hG : AllGood (regA P false D)) (hO : P.Ok) (h : P.In p a ze th) (hL : P.LA B) (ha : 0 ≤ a - 2 / 3) (hB : a - 2 / 3 ≤ B) :
    CertS 1000 (vl P.wt) p a (P.kn / P.kd) (a - th * (ze * (1 - a))) (ze * (1 - a)) [] := by
  obtain ⟨v, hv, eq, ed, ez, et, el⟩ := pointA hO h hL ha hB
  exact Reg.certS (ptA hO h eq ed ez et el) (hG v hv) le_rfl

/-- The condition for the gain in the type `(4, 0, 0, 1)`. -/
noncomputable def gainE (P : Par) (D : Dat) : Ex := (regA P true D).sE ⟨44, 4, 0, 0, 1, 5, 31, 0, 0, 34⟩ - fr P.wt * c 1 5

theorem certE {D : Dat} {B σ γ : ℝ} (hG : AllGood (regA P true D)) {bb : Box} (hg : chkL bb [gainE P D] = true) (hγ : 0 ≤ γ) (hw : γ ≤ vl P.wt) (hO : P.Ok) (h : P.In p a ze th) (hL : P.LA B)
    (ha : 0 ≤ a - 2 / 3) (hB : a - 2 / 3 ≤ B) : Cert 1000 σ 1 γ p a (P.kn / P.kd) (a - th * (ze * (1 - a))) (ze * (1 - a)) [] := by
  obtain ⟨v, hv, eq, ed, ez, et, el⟩ := pointA hO h hL ha hB
  have hP := ptA (D := D) (E := true) hO h eq ed ez et el
  have g := re_nonneg hg (List.mem_singleton_self _) hv
  have ea : P.a.re v = a := hP.ea
  have eb : P.b.re v = 1 - a := hP.eb
  refine Reg.certE hP (hG v hv) hγ hw le_rfl ?_ ?_
  · rw [hP.rX, hP.ru3]
    change P.wE.re v = _
    simp only [Par.wE, Par.Xw, re_mul, re_sub, re_fr, re_o1, ea, eb, ez, et]; ring
  · rw [show toEy Reg.e41 = ⟨44, 4, 0, 0, 1, 5, 31, 0, 0, 34⟩ by decide +kernel]
    simp only [gainE, re_sub, re_mul, re_fr, re_c] at g
    push_cast at g
    linarith

end PowersFive.Low.Band
