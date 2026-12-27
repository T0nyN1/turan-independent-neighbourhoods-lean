import PowersFive.Low.Corner.Defs
import PowersFive.Low.Corner.Power
import PowersFive.Low.Corner.R1
import PowersFive.Low.Corner.R2
import PowersFive.Low.Corner.R3
import PowersFive.Low.Corner.R4
import PowersFive.Low.Corner.R5
import PowersFive.Low.Corner.R6
import PowersFive.Low.Outer

/-!
# The corner `p → 1`, `a` near `2/3`

`corner : RangeOn (cornerSet P₀)` for every `P₀ > 1`. The part `ze ≥ 1/16` is `Low.Outer.outer_corner`; the rest is covered by the regions 1-6.
-/

namespace PowersFive.Low.Corner

open Powers PowersFive.Dual

set_option linter.unusedSimpArgs false

/-! ## Points of a box -/

/-- The point with the coordinates `x0, ..., x4`. -/
def bx (x0 x1 x2 x3 x4 : ℝ) : ℕ → ℝ
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | 4 => x4
  | _ => 0

theorem bx_mem {x0 x1 x2 x3 x4 : ℝ} (h0 : 0 ≤ x0 ∧ x0 ≤ 1) (h1 : 0 ≤ x1 ∧ x1 ≤ 1) (h2 : 0 ≤ x2 ∧ x2 ≤ 1) (h3 : 0 ≤ x3 ∧ x3 ≤ 1) (h4 : 0 ≤ x4 ∧ x4 ≤ 1) :
    ∀ i, 0 ≤ bx x0 x1 x2 x3 x4 i ∧ bx x0 x1 x2 x3 x4 i ≤ 1
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | 3 => h3
  | 4 => h4
  | _ + 5 => ⟨le_rfl, zero_le_one⟩

/-- `(1 - 2 ^ (-q)) / q` and `(1 - (b / a) ^ q) / q - (9/2) (a - 2/3)` -/
noncomputable def l2 (q : ℝ) : ℝ := (1 - (1 / 2 : ℝ) ^ q) / q
noncomputable def l5 (q a : ℝ) : ℝ := (1 - ((1 - a) / a) ^ q) / q - 9 / 2 * (a - 2 / 3)

variable {R : Reg} {v : ℕ → ℝ} {p a k ze th ρ : ℝ}

/-- The base quantities for the unit `(2/3) ^ q`. -/
theorem pt23 (h0 : 0 < p - 1) (h1 : p - 1 ≤ 1 / 100) (ha : 1 / 2 ≤ a) (ha1 : a < 1) (hk : 0 < k) (hk1 : k < 1) (hze : 0 ≤ ze) (hze1 : ze ≤ 1) (hth : 1 ≤ th)
    (hthk : th * k ≤ 1) (hρ : 0 < ρ) (eq : R.q.re v = p - 1) (ea : R.a.re v = a) (eb : R.b.re v = 1 - a) (eze : R.ze.re v = ze) (eth : R.th.re v = th)
    (ek : R.k.re v = k) (eik : R.ik.re v = 1 / k) (ei1k : R.i1k.re v = 1 / (1 - k)) (evh : R.vh.re v = 1) (eiro : R.iro.re v = 1 / (ρ * (2 / 3)))
    (hcc : ρ ^ (p - 1) ≤ 1 - R.cc.re v * (p - 1)) (eA : R.A.re v = 1 + 3 / 2 * ((p - 1) * (a - 2 / 3)))
    (eB : R.B.re v = (1 - (p - 1) * l2 (p - 1)) * (1 - 3 * ((p - 1) * (a - 2 / 3))))
    (eT : R.T.re v = 40 / 81 * (1 - 1 / 3 * ((p - 1) * l2 (p - 1))) + 33 / 2000 * ((p - 1) * (p - 1))) :
    R.Pt v ((2 / 3) ^ (p - 1)) p a k ze th := by
  have h2 := pow23 h0 h1 (x := a - 2 / 3) (by linarith) (by linarith)
  have h3 := target23 h0 h1
  rw [show 2 / 3 + (a - 2 / 3) = a by ring, show 1 / 3 - (a - 2 / 3) = 1 - a by ring] at h2
  rw [show 1 + (p - 1) = p by ring] at h3
  exact ⟨by linarith, by linarith, ha, ha1, hk, hk1, hze, hze1, hth, hthk, (unit23 h0.le h1).1, eq, ea, eb, eze, eth, ek, eik, ei1k, by rw [evh]; exact one_pos,
    by rw [eiro]; positivity, by rw [eA]; exact h2.1, by rw [eB]; exact h2.2,
    by rw [evh, eiro, one_div_one_div, Real.mul_rpow hρ.le (by norm_num), mul_comm]; exact mul_le_mul_of_nonneg_left hcc (by positivity), by rw [eT]; exact h3⟩

/-- The base quantities for the unit `a ^ q`. -/
theorem ptA (h0 : 0 < p - 1) (h1 : p - 1 ≤ 1 / 100) (ha : 1 / 2 ≤ a) (ha1 : a < 1) (hk : 0 < k) (hk1 : k < 1) (hze : 0 ≤ ze) (hze1 : ze ≤ 1) (hth : 1 ≤ th)
    (hthk : th * k ≤ 1) (hρ : 0 < ρ) (eq : R.q.re v = p - 1) (ea : R.a.re v = a) (eb : R.b.re v = 1 - a) (eze : R.ze.re v = ze) (eth : R.th.re v = th)
    (ek : R.k.re v = k) (eik : R.ik.re v = 1 / k) (ei1k : R.i1k.re v = 1 / (1 - k)) (evh : R.vh.re v = a) (eiro : R.iro.re v = 1 / ρ)
    (hcc : ρ ^ (p - 1) ≤ 1 - R.cc.re v * (p - 1)) (eA : R.A.re v = 1) (eB : R.B.re v = 1 - (p - 1) * (l5 (p - 1) a + 9 / 2 * (a - 2 / 3)))
    (eT : R.T.re v = Ftar a (R.B.re v)) : R.Pt v (a ^ (p - 1)) p a k ze th := by
  have a0 : 0 < a := by linarith
  have b0 : 0 < 1 - a := by linarith
  have eB' : R.B.re v = ((1 - a) / a) ^ (p - 1) := by rw [eB, l5, sub_add_cancel, mul_div_cancel₀ _ h0.ne', sub_sub_cancel]
  have e1 : (1 - a) ^ (p - 1) = a ^ (p - 1) * R.B.re v := by
    rw [eB', Real.div_rpow b0.le a0.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos a0 _).ne']
  have g : 1 / 32 ≤ a ^ (p - 1) := by
    have := Real.rpow_le_rpow_of_exponent_ge a0 ha1.le (show p - 1 ≤ 1 by linarith)
    rw [Real.rpow_one] at this
    linarith
  exact ⟨by linarith, by linarith, ha, ha1, hk, hk1, hze, hze1, hth, hthk, g, eq, ea, eb, eze, eth, ek, eik, ei1k, by rw [evh]; exact a0,
    by rw [eiro]; positivity, by rw [eA, mul_one], e1.le,
    by rw [evh, eiro, div_div_eq_mul_div, div_one, Real.mul_rpow a0.le hρ.le]; exact mul_le_mul_of_nonneg_left hcc (by positivity),
    by rw [eT]; exact targetE p a _ (by linarith) a0 ha1.le (by rw [e1, mul_comm])⟩

/-! ## The six regions -/

theorem R1.cert (h0 : 0 < p - 1) (h1 : p - 1 ≤ 1 / 100) (ha : 331 / 500 ≤ a) (ha1 : a ≤ 2 / 3)
    (hze : 0 ≤ ze) (hze1 : ze ≤ 4 / 5 * (2 / 3 - a) + 1 / 10 * (p - 1)) (hth : 1 ≤ th) (hthk : th * (14 / 25) ≤ 1) :
    CertS 1000 (481 / 250000 * ((p - 1) * (p - 1 + (2 / 3 - a) + ze))) p a (14 / 25) (a - th * (ze * (1 - a))) (ze * (1 - a)) [] := by
  have hl := half_pow h0 h1
  change 3453 / 5000 ≤ l2 (p - 1) ∧ l2 (p - 1) ≤ 1733 / 2500 at hl
  have low : 0 < 4 / 5 * (2 / 3 - a) + 1 / 10 * (p - 1) := by linarith
  have hv := bx_mem (x0 := (p - 1) / (1 / 100)) (x1 := (2 / 3 - a) / (1 / 200)) (x2 := ze / (4 / 5 * (2 / 3 - a) + 1 / 10 * (p - 1))) (x3 := (th - 1) / (11 / 14)) (x4 := (l2 (p - 1) - 3453 / 5000) / (13 / 5000))
    ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).2 (by linarith)⟩
    ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).2 (by linarith)⟩
    ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).2 (by linarith)⟩
    ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).2 (by linarith)⟩
  revert hv
  generalize hw : bx _ _ _ _ _ = w
  intro hv
  have w0 : w 0 = (p - 1) / (1 / 100) := by rw [← hw]; rfl
  have w1 : w 1 = (2 / 3 - a) / (1 / 200) := by rw [← hw]; rfl
  have w2 : w 2 = ze / (4 / 5 * (2 / 3 - a) + 1 / 10 * (p - 1)) := by rw [← hw]; rfl
  have w3 : w 3 = (th - 1) / (11 / 14) := by rw [← hw]; rfl
  have w4 : w 4 = (l2 (p - 1) - 3453 / 5000) / (13 / 5000) := by rw [← hw]; rfl
  have eq : R1.q.re w = p - 1 := by simp only [R1.q, re_mul, re_c, re_v, w0]; push_cast; ring
  have ed : R1.d.re w = 2 / 3 - a := by simp only [R1.d, re_mul, re_c, re_v, w1]; push_cast; ring
  have ea : R1.a.re w = a := by simp only [R1.a, re_add, re_sub, re_c, ed]; push_cast; ring
  have eb : R1.b.re w = 1 - a := by simp only [R1.b, re_add, re_sub, re_c, ed]; push_cast; ring
  have elow : R1.low.re w = 4 / 5 * (2 / 3 - a) + 1 / 10 * (p - 1) := by simp only [R1.low, re_mul, re_add, re_c, eq, ed]; push_cast; ring
  have eze : R1.ze.re w = ze := by simp only [R1.ze, re_mul, re_v, w2, elow]; exact div_mul_cancel₀ _ low.ne'
  have eth : R1.th.re w = th := by simp only [R1.th, re_mul, re_add, re_c, re_o1, re_v, w3]; push_cast; ring
  have el : R1.lam.re w = l2 (p - 1) := by simp only [R1.lam, re_mul, re_add, re_c, re_v, w4]; push_cast; ring
  have hP := pt23 (R := R1.reg) (v := w) (p := p) (a := a) (k := 14 / 25) (ze := ze) (th := th) (ρ := 17 / 28) h0 h1 (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by linarith) (by linarith) hth hthk (by norm_num) eq ea eb eze eth (by simp [R1.reg]) (by simp [R1.reg]) (by simp [R1.reg]; norm_num)
    (by simp [R1.reg]) (by simp [R1.reg]; norm_num) (by simpa [R1.reg] using rho56 h0.le h1)
    (show R1.A.re w = _ by simp only [R1.A, re_mul, re_add, re_sub, re_c, re_o1, eq, ed]; push_cast; ring)
    (show R1.B.re w = _ by simp only [R1.B, re_mul, re_add, re_sub, re_c, re_o1, eq, ed, el]; push_cast; ring)
    (show R1.T.re w = _ by simp only [R1.T, re_mul, re_add, re_sub, re_c, re_o1, eq, el]; push_cast; ring)
  refine Reg.certS hP (R1.good hv) (le_of_eq ?_)
  change _ = R1.wt.re w
  simp only [R1.wt, re_mul, re_add, re_c, eq, ed, eze]; push_cast; ring

theorem R2.cert (h0 : 0 < p - 1) (h1 : p - 1 ≤ 1 / 100) (ha : 331 / 500 ≤ a) (ha1 : a ≤ 2 / 3)
    (hze : 4 / 5 * (2 / 3 - a) + 1 / 10 * (p - 1) ≤ ze) (hze1 : ze ≤ 1 / 16) (hth : 1 ≤ th) (hthk : th * (14 / 25) ≤ 1) :
    CertS 1000 (749 / 50000 * (p - 1 + (2 / 3 - a) + ze)) p a (14 / 25) (a - th * (ze * (1 - a))) (ze * (1 - a)) [] := by
  have hl := half_pow h0 h1
  change 3453 / 5000 ≤ l2 (p - 1) ∧ l2 (p - 1) ≤ 1733 / 2500 at hl
  have low : 0 < 4 / 5 * (2 / 3 - a) + 1 / 10 * (p - 1) := by linarith
  have hv := bx_mem (x0 := (p - 1) / (1 / 100)) (x1 := (2 / 3 - a) / (1 / 200)) (x2 := (ze - (4 / 5 * (2 / 3 - a) + 1 / 10 * (p - 1))) / (1 / 16)) (x3 := (th - 1) / (11 / 14)) (x4 := (l2 (p - 1) - 3453 / 5000) / (13 / 5000))
    ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).2 (by linarith)⟩
    ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).2 (by linarith)⟩
    ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).2 (by linarith)⟩
    ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).2 (by linarith)⟩
    ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).2 (by linarith)⟩
  revert hv
  generalize hw : bx _ _ _ _ _ = w
  intro hv
  have w0 : w 0 = (p - 1) / (1 / 100) := by rw [← hw]; rfl
  have w1 : w 1 = (2 / 3 - a) / (1 / 200) := by rw [← hw]; rfl
  have w2 : w 2 = (ze - (4 / 5 * (2 / 3 - a) + 1 / 10 * (p - 1))) / (1 / 16) := by rw [← hw]; rfl
  have w3 : w 3 = (th - 1) / (11 / 14) := by rw [← hw]; rfl
  have w4 : w 4 = (l2 (p - 1) - 3453 / 5000) / (13 / 5000) := by rw [← hw]; rfl
  have eq : R2.q.re w = p - 1 := by simp only [R2.q, re_mul, re_c, re_v, w0]; push_cast; ring
  have ed : R2.d.re w = 2 / 3 - a := by simp only [R2.d, re_mul, re_c, re_v, w1]; push_cast; ring
  have ea : R2.a.re w = a := by simp only [R2.a, re_add, re_sub, re_c, ed]; push_cast; ring
  have eb : R2.b.re w = 1 - a := by simp only [R2.b, re_add, re_sub, re_c, ed]; push_cast; ring
  have elow : R2.low.re w = 4 / 5 * (2 / 3 - a) + 1 / 10 * (p - 1) := by simp only [R2.low, re_mul, re_add, re_c, eq, ed]; push_cast; ring
  have eze : R2.ze.re w = ze := by simp only [R2.ze, re_mul, re_add, re_c, re_v, w2, elow]; push_cast; ring
  have eth : R2.th.re w = th := by simp only [R2.th, re_mul, re_add, re_c, re_o1, re_v, w3]; push_cast; ring
  have el : R2.lam.re w = l2 (p - 1) := by simp only [R2.lam, re_mul, re_add, re_c, re_v, w4]; push_cast; ring
  have hP := pt23 (R := R2.reg) (v := w) (p := p) (a := a) (k := 14 / 25) (ze := ze) (th := th) (ρ := 17 / 28) h0 h1 (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by linarith) (by linarith) hth hthk (by norm_num) eq ea eb eze eth (by simp [R2.reg]) (by simp [R2.reg]) (by simp [R2.reg]; norm_num)
    (by simp [R2.reg]) (by simp [R2.reg]; norm_num) (by simpa [R2.reg] using rho56 h0.le h1)
    (show R2.A.re w = _ by simp only [R2.A, re_mul, re_add, re_sub, re_c, re_o1, eq, ed]; push_cast; ring)
    (show R2.B.re w = _ by simp only [R2.B, re_mul, re_add, re_sub, re_c, re_o1, eq, ed, el]; push_cast; ring)
    (show R2.T.re w = _ by simp only [R2.T, re_mul, re_add, re_sub, re_c, re_o1, eq, el]; push_cast; ring)
  refine Reg.certS hP (R2.good hv) (le_of_eq ?_)
  change _ = R2.wt.re w
  simp only [R2.wt, re_mul, re_add, re_c, eq, ed, eze]; push_cast; ring

theorem R3.cert (h0 : 0 < p - 1) (h1 : p - 1 ≤ 1 / 100) (ha : 2 / 3 ≤ a) (ha1 : a ≤ 2 / 3 + 1 / 20 * (p - 1))
    (hze : 0 ≤ ze) (hze1 : ze ≤ 1 / 10 * (p - 1)) (hth : 1 ≤ th) (hthk : th * (27 / 50) ≤ 1) :
    CertS 1000 (897 / 200000 * ((p - 1) * (p - 1 + (a - 2 / 3) + ze))) p a (27 / 50) (a - th * (ze * (1 - a))) (ze * (1 - a)) [] := by
  have hl := half_pow h0 h1
  change 3453 / 5000 ≤ l2 (p - 1) ∧ l2 (p - 1) ≤ 1733 / 2500 at hl
  have low : 0 < 1 / 10 * (p - 1) := by linarith
  have hv := bx_mem (x0 := (p - 1) / (1 / 100)) (x1 := (a - 2 / 3) / (1 / 20 * (p - 1))) (x2 := ze / (1 / 10 * (p - 1))) (x3 := (th - 1) / (23 / 27)) (x4 := (l2 (p - 1) - 3453 / 5000) / (13 / 5000))
    ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).2 (by linarith)⟩
    ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).2 (by linarith)⟩
    ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).2 (by linarith)⟩
  revert hv
  generalize hw : bx _ _ _ _ _ = w
  intro hv
  have w0 : w 0 = (p - 1) / (1 / 100) := by rw [← hw]; rfl
  have w1 : w 1 = (a - 2 / 3) / (1 / 20 * (p - 1)) := by rw [← hw]; rfl
  have w2 : w 2 = ze / (1 / 10 * (p - 1)) := by rw [← hw]; rfl
  have w3 : w 3 = (th - 1) / (23 / 27) := by rw [← hw]; rfl
  have w4 : w 4 = (l2 (p - 1) - 3453 / 5000) / (13 / 5000) := by rw [← hw]; rfl
  have eq : R3.q.re w = p - 1 := by simp only [R3.q, re_mul, re_c, re_v, w0]; push_cast; ring
  have ed : R3.d.re w = a - 2 / 3 := by
    simp only [R3.d, R3.u, re_mul, re_c, re_v, w1, eq]; push_cast; field_simp
  have ea : R3.a.re w = a := by simp only [R3.a, re_add, re_sub, re_c, ed]; push_cast; ring
  have eb : R3.b.re w = 1 - a := by simp only [R3.b, re_add, re_sub, re_c, ed]; push_cast; ring
  have elow : R3.low.re w = 1 / 10 * (p - 1) := by simp only [R3.low, re_mul, re_add, re_c, eq, ed]; push_cast; ring
  have eze : R3.ze.re w = ze := by simp only [R3.ze, re_mul, re_v, w2, elow]; exact div_mul_cancel₀ _ low.ne'
  have eth : R3.th.re w = th := by simp only [R3.th, re_mul, re_add, re_c, re_o1, re_v, w3]; push_cast; ring
  have el : R3.lam.re w = l2 (p - 1) := by simp only [R3.lam, re_mul, re_add, re_c, re_v, w4]; push_cast; ring
  have hP := pt23 (R := R3.reg) (v := w) (p := p) (a := a) (k := 27 / 50) (ze := ze) (th := th) (ρ := 31 / 54) h0 h1 (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by linarith) (by linarith) hth hthk (by norm_num) eq ea eb eze eth (by simp [R3.reg]) (by simp [R3.reg]) (by simp [R3.reg]; norm_num)
    (by simp [R3.reg]) (by simp [R3.reg]; norm_num) (by simpa [R3.reg] using rho54 h0.le h1)
    (show R3.A.re w = _ by simp only [R3.A, re_mul, re_add, re_sub, re_c, re_o1, eq, ed]; push_cast; ring)
    (show R3.B.re w = _ by simp only [R3.B, re_mul, re_add, re_sub, re_c, re_o1, eq, ed, el]; push_cast; ring)
    (show R3.T.re w = _ by simp only [R3.T, re_mul, re_add, re_sub, re_c, re_o1, eq, el]; push_cast; ring)
  refine Reg.certS hP (R3.good hv) (le_of_eq ?_)
  change _ = R3.wt.re w
  simp only [R3.wt, re_mul, re_add, re_c, eq, ed, eze]; push_cast; ring

theorem R4.cert (h0 : 0 < p - 1) (h1 : p - 1 ≤ 1 / 100) (ha : 2 / 3 ≤ a) (ha1 : a ≤ 2 / 3 + 1 / 20 * (p - 1))
    (hze : 1 / 10 * (p - 1) ≤ ze) (hze1 : ze ≤ 1 / 16) (hth : 1 ≤ th) (hthk : th * (27 / 50) ≤ 1) :
    CertS 1000 (3963 / 250000 * (p - 1 + (a - 2 / 3) + ze)) p a (27 / 50) (a - th * (ze * (1 - a))) (ze * (1 - a)) [] := by
  have hl := half_pow h0 h1
  change 3453 / 5000 ≤ l2 (p - 1) ∧ l2 (p - 1) ≤ 1733 / 2500 at hl
  have low : 0 < 1 / 10 * (p - 1) := by linarith
  have hv := bx_mem (x0 := (p - 1) / (1 / 100)) (x1 := (a - 2 / 3) / (1 / 20 * (p - 1))) (x2 := (ze - (1 / 10 * (p - 1))) / (1 / 16)) (x3 := (th - 1) / (23 / 27)) (x4 := (l2 (p - 1) - 3453 / 5000) / (13 / 5000))
    ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).2 (by linarith)⟩
    ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).2 (by linarith)⟩
    ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).2 (by linarith)⟩
    ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).2 (by linarith)⟩
  revert hv
  generalize hw : bx _ _ _ _ _ = w
  intro hv
  have w0 : w 0 = (p - 1) / (1 / 100) := by rw [← hw]; rfl
  have w1 : w 1 = (a - 2 / 3) / (1 / 20 * (p - 1)) := by rw [← hw]; rfl
  have w2 : w 2 = (ze - (1 / 10 * (p - 1))) / (1 / 16) := by rw [← hw]; rfl
  have w3 : w 3 = (th - 1) / (23 / 27) := by rw [← hw]; rfl
  have w4 : w 4 = (l2 (p - 1) - 3453 / 5000) / (13 / 5000) := by rw [← hw]; rfl
  have eq : R4.q.re w = p - 1 := by simp only [R4.q, re_mul, re_c, re_v, w0]; push_cast; ring
  have ed : R4.d.re w = a - 2 / 3 := by
    simp only [R4.d, R4.u, re_mul, re_c, re_v, w1, eq]; push_cast; field_simp
  have ea : R4.a.re w = a := by simp only [R4.a, re_add, re_sub, re_c, ed]; push_cast; ring
  have eb : R4.b.re w = 1 - a := by simp only [R4.b, re_add, re_sub, re_c, ed]; push_cast; ring
  have elow : R4.low.re w = 1 / 10 * (p - 1) := by simp only [R4.low, re_mul, re_add, re_c, eq, ed]; push_cast; ring
  have eze : R4.ze.re w = ze := by simp only [R4.ze, re_mul, re_add, re_c, re_v, w2, elow]; push_cast; ring
  have eth : R4.th.re w = th := by simp only [R4.th, re_mul, re_add, re_c, re_o1, re_v, w3]; push_cast; ring
  have el : R4.lam.re w = l2 (p - 1) := by simp only [R4.lam, re_mul, re_add, re_c, re_v, w4]; push_cast; ring
  have hP := pt23 (R := R4.reg) (v := w) (p := p) (a := a) (k := 27 / 50) (ze := ze) (th := th) (ρ := 31 / 54) h0 h1 (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by linarith) (by linarith) hth hthk (by norm_num) eq ea eb eze eth (by simp [R4.reg]) (by simp [R4.reg]) (by simp [R4.reg]; norm_num)
    (by simp [R4.reg]) (by simp [R4.reg]; norm_num) (by simpa [R4.reg] using rho54 h0.le h1)
    (show R4.A.re w = _ by simp only [R4.A, re_mul, re_add, re_sub, re_c, re_o1, eq, ed]; push_cast; ring)
    (show R4.B.re w = _ by simp only [R4.B, re_mul, re_add, re_sub, re_c, re_o1, eq, ed, el]; push_cast; ring)
    (show R4.T.re w = _ by simp only [R4.T, re_mul, re_add, re_sub, re_c, re_o1, eq, el]; push_cast; ring)
  refine Reg.certS hP (R4.good hv) (le_of_eq ?_)
  change _ = R4.wt.re w
  simp only [R4.wt, re_mul, re_add, re_c, eq, ed, eze]; push_cast; ring

theorem R5.cert (h0 : 0 < p - 1) (h1 : p - 1 ≤ 1 / 100) (ha : 2 / 3 + 1 / 20 * (p - 1) ≤ a) (ha1 : a ≤ 677 / 1000)
    (hze : 0 ≤ ze) (hze1 : ze ≤ 1 / 5 * (p - 1 + (a - 2 / 3))) (hth : 1 ≤ th) (hthk : th * (27 / 50) ≤ 1) {σ δ γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 1200 * (p - 1)) (hδ : δ ≤ 1) :
    Cert 1000 σ δ γ p a (27 / 50) (a - th * (ze * (1 - a))) (ze * (1 - a)) [] := by
  have hl := quot_pow h0 h1 (by linarith) ha1
  change 3451 / 5000 ≤ l5 (p - 1) a ∧ l5 (p - 1) a ≤ 6947 / 10000 at hl
  have low : 0 < 1 / 5 * (p - 1 + (a - 2 / 3)) := by linarith
  have hv := bx_mem (x0 := (p - 1) / (1 / 100)) (x1 := (a - 2 / 3 - 1 / 20 * (p - 1)) / (1 / 90)) (x2 := ze / (1 / 5 * (p - 1 + (a - 2 / 3)))) (x3 := (th - 1) / (23 / 27)) (x4 := (l5 (p - 1) a - 3451 / 5000) / (9 / 2000))
    ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).2 (by linarith)⟩
    ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).2 (by linarith)⟩
    ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).2 (by linarith)⟩
    ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).2 (by linarith)⟩
  revert hv
  generalize hw : bx _ _ _ _ _ = w
  intro hv
  have w0 : w 0 = (p - 1) / (1 / 100) := by rw [← hw]; rfl
  have w1 : w 1 = (a - 2 / 3 - 1 / 20 * (p - 1)) / (1 / 90) := by rw [← hw]; rfl
  have w2 : w 2 = ze / (1 / 5 * (p - 1 + (a - 2 / 3))) := by rw [← hw]; rfl
  have w3 : w 3 = (th - 1) / (23 / 27) := by rw [← hw]; rfl
  have w4 : w 4 = (l5 (p - 1) a - 3451 / 5000) / (9 / 2000) := by rw [← hw]; rfl
  have eq : R5.q.re w = p - 1 := by simp only [R5.q, re_mul, re_c, re_v, w0]; push_cast; ring
  have ed : R5.d.re w = a - 2 / 3 := by simp only [R5.d, re_mul, re_add, re_c, re_v, w1, eq]; push_cast; ring
  have ea : R5.a.re w = a := by simp only [R5.a, re_add, re_sub, re_c, ed]; push_cast; ring
  have eb : R5.b.re w = 1 - a := by simp only [R5.b, re_add, re_sub, re_c, ed]; push_cast; ring
  have elow : R5.low.re w = 1 / 5 * (p - 1 + (a - 2 / 3)) := by simp only [R5.low, re_mul, re_add, re_c, eq, ed]; push_cast; ring
  have eze : R5.ze.re w = ze := by simp only [R5.ze, re_mul, re_v, w2, elow]; exact div_mul_cancel₀ _ low.ne'
  have eth : R5.th.re w = th := by simp only [R5.th, re_mul, re_add, re_c, re_o1, re_v, w3]; push_cast; ring
  have el : R5.lam.re w = l5 (p - 1) a := by simp only [R5.lam, re_mul, re_add, re_c, re_v, w4]; push_cast; ring
  have hP := ptA (R := R5.reg) (v := w) (p := p) (a := a) (k := 27 / 50) (ze := ze) (th := th) (ρ := 31 / 54) h0 h1 (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by linarith) (by linarith) hth hthk (by norm_num) eq ea eb eze eth (by simp [R5.reg]) (by simp [R5.reg]) (by simp [R5.reg]; norm_num)
    (by simp [R5.reg]; exact ea) (by simp [R5.reg]) (by simpa [R5.reg] using rho54 h0.le h1)
    (show R5.A.re w = _ from re_o1)
    (show R5.B.re w = _ by simp only [R5.B, re_mul, re_add, re_sub, re_c, re_o1, eq, ed, el]; push_cast; ring)
    (show R5.T.re w = Ftar a (R5.B.re w) by simp only [R5.T, re_mul, re_add, re_c, ea, eb, Ftar]; push_cast; ring)
  have hg := R5.gain hv
  refine Reg.certE hP (R5.good hv) (γ₀ := 1 / 1200 * (p - 1)) hγ hγ1 hδ ?_ ?_
  · rw [hP.rX, hP.ru3]
    change R5.wt.re w = _
    simp only [R5.wt, R5.Xw, re_mul, re_sub, re_c, re_o1, ea, eb, eze, eth, eq]; push_cast; ring
  · rw [show toEy Reg.e41 = ⟨44, 4, 0, 0, 1, 5, 31, 0, 0, 34⟩ by decide +kernel]
    simp only [re_sub, re_mul, re_c, eq] at hg
    push_cast at hg
    linarith

theorem R6.cert (h0 : 0 < p - 1) (h1 : p - 1 ≤ 1 / 100) (ha : 2 / 3 + 1 / 20 * (p - 1) ≤ a) (ha1 : a ≤ 677 / 1000)
    (hze : 1 / 5 * (p - 1 + (a - 2 / 3)) ≤ ze) (hze1 : ze ≤ 1 / 16) (hth : 1 ≤ th) (hthk : th * (27 / 50) ≤ 1) :
    CertS 1000 (12591 / 125000 * (p - 1 + (a - 2 / 3) + ze)) p a (27 / 50) (a - th * (ze * (1 - a))) (ze * (1 - a)) [] := by
  have hl := quot_pow h0 h1 (by linarith) ha1
  change 3451 / 5000 ≤ l5 (p - 1) a ∧ l5 (p - 1) a ≤ 6947 / 10000 at hl
  have low : 0 < 1 / 5 * (p - 1 + (a - 2 / 3)) := by linarith
  have hv := bx_mem (x0 := (p - 1) / (1 / 100)) (x1 := (a - 2 / 3 - 1 / 20 * (p - 1)) / (1 / 90)) (x2 := (ze - (1 / 5 * (p - 1 + (a - 2 / 3)))) / (1 / 16)) (x3 := (th - 1) / (23 / 27)) (x4 := (l5 (p - 1) a - 3451 / 5000) / (9 / 2000))
    ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).2 (by linarith)⟩
    ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).2 (by linarith)⟩
    ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).2 (by linarith)⟩
    ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).2 (by linarith)⟩
    ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).2 (by linarith)⟩
  revert hv
  generalize hw : bx _ _ _ _ _ = w
  intro hv
  have w0 : w 0 = (p - 1) / (1 / 100) := by rw [← hw]; rfl
  have w1 : w 1 = (a - 2 / 3 - 1 / 20 * (p - 1)) / (1 / 90) := by rw [← hw]; rfl
  have w2 : w 2 = (ze - (1 / 5 * (p - 1 + (a - 2 / 3)))) / (1 / 16) := by rw [← hw]; rfl
  have w3 : w 3 = (th - 1) / (23 / 27) := by rw [← hw]; rfl
  have w4 : w 4 = (l5 (p - 1) a - 3451 / 5000) / (9 / 2000) := by rw [← hw]; rfl
  have eq : R6.q.re w = p - 1 := by simp only [R6.q, re_mul, re_c, re_v, w0]; push_cast; ring
  have ed : R6.d.re w = a - 2 / 3 := by simp only [R6.d, re_mul, re_add, re_c, re_v, w1, eq]; push_cast; ring
  have ea : R6.a.re w = a := by simp only [R6.a, re_add, re_sub, re_c, ed]; push_cast; ring
  have eb : R6.b.re w = 1 - a := by simp only [R6.b, re_add, re_sub, re_c, ed]; push_cast; ring
  have elow : R6.low.re w = 1 / 5 * (p - 1 + (a - 2 / 3)) := by simp only [R6.low, re_mul, re_add, re_c, eq, ed]; push_cast; ring
  have eze : R6.ze.re w = ze := by simp only [R6.ze, re_mul, re_add, re_c, re_v, w2, elow]; push_cast; ring
  have eth : R6.th.re w = th := by simp only [R6.th, re_mul, re_add, re_c, re_o1, re_v, w3]; push_cast; ring
  have el : R6.lam.re w = l5 (p - 1) a := by simp only [R6.lam, re_mul, re_add, re_c, re_v, w4]; push_cast; ring
  have hP := ptA (R := R6.reg) (v := w) (p := p) (a := a) (k := 27 / 50) (ze := ze) (th := th) (ρ := 31 / 54) h0 h1 (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by linarith) (by linarith) hth hthk (by norm_num) eq ea eb eze eth (by simp [R6.reg]) (by simp [R6.reg]) (by simp [R6.reg]; norm_num)
    (by simp [R6.reg]; exact ea) (by simp [R6.reg]) (by simpa [R6.reg] using rho54 h0.le h1)
    (show R6.A.re w = _ from re_o1)
    (show R6.B.re w = _ by simp only [R6.B, re_mul, re_add, re_sub, re_c, re_o1, eq, ed, el]; push_cast; ring)
    (show R6.T.re w = Ftar a (R6.B.re w) by simp only [R6.T, re_mul, re_add, re_c, ea, eb, Ftar]; push_cast; ring)
  refine Reg.certS hP (R6.good hv) (le_of_eq ?_)
  change _ = R6.wt.re w
  simp only [R6.wt, re_mul, re_add, re_c, eq, ed, eze]; push_cast; ring

/-! ## Assembly -/

theorem certS_mono {K K' σ σ' p a k X Z : ℝ} {H : List (ℝ × ℝ)} (hK : K ≤ K') (hσ : σ' ≤ σ) (h : CertS K σ p a k X Z H) : CertS K' σ' p a k X Z H := by
  obtain ⟨N, D, g, T, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨N, D, g, T, h1, h2, h3.mono hK, h4, h5, by linarith⟩

/-- One selection is enough: slope `14/25` for `a ≤ 2/3`, slope `27/50` for `a > 2/3`. -/
theorem cornerCert : CornerCert := by
  intro P₀ hP₀
  obtain ⟨K, σ, hσ, hout⟩ := Low.Outer.outer_corner P₀ hP₀
  have s0 : 0 < (P₀ - 1) ^ 2 / 1000 := by have : 0 < P₀ - 1 := by linarith
                                          positivity
  refine ⟨max K 1000, min σ ((P₀ - 1) ^ 2 / 1000), 1, 1 / 1200 * (P₀ - 1), lt_min hσ s0, one_pos, by linarith, ?_⟩
  rintro p a ⟨h1, h2, h3, h4⟩
  simp only at h1 h2 h3 h4
  have q0 : 0 < p - 1 := by linarith
  have q1 : p - 1 ≤ 1 / 100 := by linarith
  have hsq : (P₀ - 1) ^ 2 ≤ (p - 1) * (p - 1) := by rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) q0.le
  have hsq1 : (p - 1) * (p - 1) ≤ p - 1 := mul_le_of_le_one_left q0.le (by linarith)
  -- the slack in the regions of type S
  have small : ∀ {m x : ℝ}, 1 / 1000 ≤ m → 0 ≤ x → min σ ((P₀ - 1) ^ 2 / 1000) ≤ m * (p - 1 + x) := fun {m x} hm hx => by
    have : 1 / 1000 * (p - 1) ≤ m * (p - 1 + x) := mul_le_mul hm (by linarith) q0.le (by linarith)
    exact (min_le_right _ _).trans (by linarith)
  have small' : ∀ {m x : ℝ}, 1 / 1000 ≤ m → 0 ≤ x → min σ ((P₀ - 1) ^ 2 / 1000) ≤ m * ((p - 1) * (p - 1 + x)) := fun {m x} hm hx => by
    have : 1 / 1000 * ((p - 1) * (p - 1)) ≤ m * ((p - 1) * (p - 1 + x)) :=
      mul_le_mul hm (mul_le_mul_of_nonneg_left (by linarith) q0.le) (by positivity) (by linarith)
    exact (min_le_right _ _).trans (by linarith)
  have K1 : (1000 : ℝ) ≤ max K 1000 := le_max_right _ _
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  rcases le_or_gt a (2 / 3) with ha | ha
  · refine ⟨14 / 25, by norm_num, by norm_num, fun ze th X Z z0 z1 t1 t2 hZ hX _ => ?_⟩
    rcases le_or_gt (1 / 16) ze with hz | hz
    · exact Or.inl (certS_mono (le_max_left _ _) (min_le_left _ _)
        (hout p a (14 / 25) ze th X Z h1 h2 (Or.inl ⟨by linarith, ha, rfl⟩) hz z1 t1 t2 hZ hX))
    subst hZ; subst hX
    rcases le_total ze (4 / 5 * (2 / 3 - a) + 1 / 10 * (p - 1)) with hl | hl
    · exact Or.inl (certS_mono K1 (by rw [add_assoc]; exact small' (by norm_num) (by linarith)) (R1.cert q0 q1 h3 ha z0 hl t1 t2))
    · exact Or.inl (certS_mono K1 (by rw [add_assoc]; exact small (by norm_num) (by linarith)) (R2.cert q0 q1 h3 ha hl hz.le t1 t2))
  · refine ⟨27 / 50, by norm_num, by norm_num, fun ze th X Z z0 z1 t1 t2 hZ hX _ => ?_⟩
    rcases le_or_gt (1 / 16) ze with hz | hz
    · exact Or.inl (certS_mono (le_max_left _ _) (min_le_left _ _)
        (hout p a (27 / 50) ze th X Z h1 h2 (Or.inr ⟨ha.le, by linarith, rfl⟩) hz z1 t1 t2 hZ hX))
    subst hZ; subst hX
    rcases le_total a (2 / 3 + 1 / 20 * (p - 1)) with hb | hb
    · rcases le_total ze (1 / 10 * (p - 1)) with hl | hl
      · exact Or.inl (certS_mono K1 (by rw [add_assoc]; exact small' (by norm_num) (by linarith)) (R3.cert q0 q1 ha.le hb z0 hl t1 t2))
      · exact Or.inl (certS_mono K1 (by rw [add_assoc]; exact small (by norm_num) (by linarith)) (R4.cert q0 q1 ha.le hb hl hz.le t1 t2))
    · rcases le_total ze (1 / 5 * (p - 1 + (a - 2 / 3))) with hl | hl
      · exact (R5.cert q0 q1 hb h4 z0 hl t1 t2 (by linarith) (by linarith) le_rfl).mono K1
      · exact Or.inl (certS_mono K1 (by rw [add_assoc]; exact small (by norm_num) (by linarith)) (R6.cert q0 q1 hb h4 hl hz.le t1 t2))

/-- The bound for `P₀ ≤ p ≤ 1.01`, `0.662 ≤ a ≤ 0.677`, for every `P₀ > 1`. -/
theorem corner {P₀ : ℝ} (h : 1 < P₀) : RangeOn {q | P₀ ≤ q.1 ∧ q.1 ≤ 101 / 100 ∧ 331 / 500 ≤ q.2 ∧ q.2 ≤ 677 / 1000} := (special _).1 (cornerCert P₀ h)

end PowersFive.Low.Corner
