import PowersFive.Low.Band.A2
import PowersFive.Low.Band.A3
import PowersFive.Low.Band.A4
import PowersFive.Low.Band.B2
import PowersFive.Low.Band.B3
import PowersFive.Low.Band.B4
import PowersFive.Low.Band.M2
import PowersFive.Low.Band.M3
import PowersFive.Low.Band.M4
import PowersFive.Low.Band.Outer

/-!
# The band `1.01 ≤ p ≤ 1.06`, `a` near `2/3`

`band : RangeOn {(p, a) | 1.01 ≤ p ≤ 1.06, .662 ≤ a ≤ .675 + 3/25 (p - 1)}`. One selection with the slope `57/100` for `a < 2/3` and `14/25` for `a ≥ 2/3`. With `q = p - 1`:
* `a < 2/3`: `A2`, `B2` for `ze ≤ q/10` (`q < .03`, `q ≥ .03`), `M2` for `q/10 ≤ ze ≤ 1/16`;
* `2/3 ≤ a ≤ 2/3 + 3/50 q`: `A3`, `B3`, `M3` in the same way;
* `a ≥ 2/3 + 3/50 q`: `A4`, `B4` (type E) for `ze ≤ q/5`, `M4` for `q/5 ≤ ze ≤ 1/16`;
* `ze ≥ 1/16`: the leaves of `Outer`.
-/

namespace PowersFive.Low.Band

open Powers PowersFive.Dual PowersFive.Low.Corner

variable {p a ze th : ℝ}

theorem A2.ok : A2.par.Ok := by constructor <;> norm_num [A2.par, vl]
theorem A3.ok : A3.par.Ok := by constructor <;> norm_num [A3.par, vl]
theorem A4.ok : A4.par.Ok := by constructor <;> norm_num [A4.par, vl]
theorem B2.ok : B2.par.Ok := by constructor <;> norm_num [B2.par, vl]
theorem B3.ok : B3.par.Ok := by constructor <;> norm_num [B3.par, vl]
theorem B4.ok : B4.par.Ok := by constructor <;> norm_num [B4.par, vl]
theorem M2.ok : M2.par.Ok := by constructor <;> norm_num [M2.par, vl]
theorem M3.ok : M3.par.Ok := by constructor <;> norm_num [M3.par, vl]
theorem M4.ok : M4.par.Ok := by constructor <;> norm_num [M4.par, vl]

/-- The bounds for `a - 2/3`: `1/120 + 3/25 q` at `q = .03` and `q = .06`. -/
theorem A4.la : A4.par.LA (179 / 15000) := by constructor <;> norm_num [A4.par, vl]
theorem B4.la : B4.par.LA (233 / 15000) := by constructor <;> norm_num [B4.par, vl]
theorem M4.la : M4.par.LA (233 / 15000) := by constructor <;> norm_num [M4.par, vl]

/-- The facts that all regions share. -/
structure Loc (p a ze th k : ℝ) : Prop where
  h0 : 1 / 100 ≤ p - 1
  h1 : p - 1 ≤ 3 / 50
  a0 : 331 / 500 ≤ a
  a1 : a ≤ 27 / 40 + 3 / 25 * (p - 1)
  z0 : 0 ≤ ze
  z1 : ze ≤ 1 / 16
  t0 : 1 ≤ th
  t1 : th * k ≤ 1

theorem A2.cert (h : Loc p a ze th (57 / 100)) (hq : p - 1 ≤ 3 / 100) (ha : a ≤ 2 / 3) (hz : ze ≤ 1 / 10 * (p - 1)) :
    CertS 1000 (1 / 10 ^ 7) p a (57 / 100) (a - th * (ze * (1 - a))) (ze * (1 - a)) [] := by
  obtain ⟨h0, h1, a0, a1, z0, z1, t0, t1⟩ := h
  have hI : A2.par.In p a ze th := by constructor <;> norm_num [A2.par, vl] <;> linarith
  have e : ((A2.par.kn : ℕ) : ℝ) / (A2.par.kd : ℕ) = 57 / 100 := by norm_num [A2.par]
  have := certS A2.good A2.ok hI (by norm_num [A2.par, vl]) (by norm_num [A2.par, vl]) (by norm_num [A2.par, vl]) (by norm_num [A2.par, vl]) (by norm_num [A2.par, vl])
  rw [e] at this
  exact Corner.certS_mono le_rfl (show 1 / 10 ^ 7 ≤ vl A2.par.wt by norm_num [A2.par, vl]) this

theorem B2.cert (h : Loc p a ze th (57 / 100)) (hq : 3 / 100 ≤ p - 1) (ha : a ≤ 2 / 3) (hz : ze ≤ 1 / 10 * (p - 1)) :
    CertS 1000 (1 / 10 ^ 7) p a (57 / 100) (a - th * (ze * (1 - a))) (ze * (1 - a)) [] := by
  obtain ⟨h0, h1, a0, a1, z0, z1, t0, t1⟩ := h
  have hI : B2.par.In p a ze th := by constructor <;> norm_num [B2.par, vl] <;> linarith
  have e : ((B2.par.kn : ℕ) : ℝ) / (B2.par.kd : ℕ) = 57 / 100 := by norm_num [B2.par]
  have := certS B2.good B2.ok hI (by norm_num [B2.par, vl]) (by norm_num [B2.par, vl]) (by norm_num [B2.par, vl]) (by norm_num [B2.par, vl]) (by norm_num [B2.par, vl])
  rw [e] at this
  exact Corner.certS_mono le_rfl (show 1 / 10 ^ 7 ≤ vl B2.par.wt by norm_num [B2.par, vl]) this

theorem M2.cert (h : Loc p a ze th (57 / 100)) (ha : a ≤ 2 / 3) (hz : 1 / 10 * (p - 1) ≤ ze) :
    CertS 1000 (1 / 10 ^ 7) p a (57 / 100) (a - th * (ze * (1 - a))) (ze * (1 - a)) [] := by
  obtain ⟨h0, h1, a0, a1, z0, z1, t0, t1⟩ := h
  have hI : M2.par.In p a ze th := by constructor <;> norm_num [M2.par, vl] <;> linarith
  have e : ((M2.par.kn : ℕ) : ℝ) / (M2.par.kd : ℕ) = 57 / 100 := by norm_num [M2.par]
  have := certS M2.good M2.ok hI (by norm_num [M2.par, vl]) (by norm_num [M2.par, vl]) (by norm_num [M2.par, vl]) (by norm_num [M2.par, vl]) (by norm_num [M2.par, vl])
  rw [e] at this
  exact Corner.certS_mono le_rfl (show 1 / 10 ^ 7 ≤ vl M2.par.wt by norm_num [M2.par, vl]) this

theorem A3.cert (h : Loc p a ze th (14 / 25)) (hq : p - 1 ≤ 3 / 100) (ha : 2 / 3 ≤ a) (hb : a ≤ 2 / 3 + 3 / 50 * (p - 1)) (hz : ze ≤ 1 / 10 * (p - 1)) :
    CertS 1000 (1 / 10 ^ 7) p a (14 / 25) (a - th * (ze * (1 - a))) (ze * (1 - a)) [] := by
  obtain ⟨h0, h1, a0, a1, z0, z1, t0, t1⟩ := h
  have hI : A3.par.In p a ze th := by constructor <;> norm_num [A3.par, vl] <;> linarith
  have e : ((A3.par.kn : ℕ) : ℝ) / (A3.par.kd : ℕ) = 14 / 25 := by norm_num [A3.par]
  have := certS A3.good A3.ok hI (by norm_num [A3.par, vl]) (by norm_num [A3.par, vl]) (by norm_num [A3.par, vl]) (by norm_num [A3.par, vl]) (by norm_num [A3.par, vl])
  rw [e] at this
  exact Corner.certS_mono le_rfl (show 1 / 10 ^ 7 ≤ vl A3.par.wt by norm_num [A3.par, vl]) this

theorem B3.cert (h : Loc p a ze th (14 / 25)) (hq : 3 / 100 ≤ p - 1) (ha : 2 / 3 ≤ a) (hb : a ≤ 2 / 3 + 3 / 50 * (p - 1)) (hz : ze ≤ 1 / 10 * (p - 1)) :
    CertS 1000 (1 / 10 ^ 7) p a (14 / 25) (a - th * (ze * (1 - a))) (ze * (1 - a)) [] := by
  obtain ⟨h0, h1, a0, a1, z0, z1, t0, t1⟩ := h
  have hI : B3.par.In p a ze th := by constructor <;> norm_num [B3.par, vl] <;> linarith
  have e : ((B3.par.kn : ℕ) : ℝ) / (B3.par.kd : ℕ) = 14 / 25 := by norm_num [B3.par]
  have := certS B3.good B3.ok hI (by norm_num [B3.par, vl]) (by norm_num [B3.par, vl]) (by norm_num [B3.par, vl]) (by norm_num [B3.par, vl]) (by norm_num [B3.par, vl])
  rw [e] at this
  exact Corner.certS_mono le_rfl (show 1 / 10 ^ 7 ≤ vl B3.par.wt by norm_num [B3.par, vl]) this

theorem M3.cert (h : Loc p a ze th (14 / 25)) (ha : 2 / 3 ≤ a) (hb : a ≤ 2 / 3 + 3 / 50 * (p - 1)) (hz : 1 / 10 * (p - 1) ≤ ze) :
    CertS 1000 (1 / 10 ^ 7) p a (14 / 25) (a - th * (ze * (1 - a))) (ze * (1 - a)) [] := by
  obtain ⟨h0, h1, a0, a1, z0, z1, t0, t1⟩ := h
  have hI : M3.par.In p a ze th := by constructor <;> norm_num [M3.par, vl] <;> linarith
  have e : ((M3.par.kn : ℕ) : ℝ) / (M3.par.kd : ℕ) = 14 / 25 := by norm_num [M3.par]
  have := certS M3.good M3.ok hI (by norm_num [M3.par, vl]) (by norm_num [M3.par, vl]) (by norm_num [M3.par, vl]) (by norm_num [M3.par, vl]) (by norm_num [M3.par, vl])
  rw [e] at this
  exact Corner.certS_mono le_rfl (show 1 / 10 ^ 7 ≤ vl M3.par.wt by norm_num [M3.par, vl]) this

theorem A4.cert {σ : ℝ} (h : Loc p a ze th (14 / 25)) (hq : p - 1 ≤ 3 / 100) (hb : 2 / 3 + 3 / 50 * (p - 1) ≤ a) (hz : ze ≤ 1 / 5 * (p - 1)) :
    Cert 1000 σ 1 (1 / 10 ^ 7) p a (14 / 25) (a - th * (ze * (1 - a))) (ze * (1 - a)) [] := by
  obtain ⟨h0, h1, a0, a1, z0, z1, t0, t1⟩ := h
  have hI : A4.par.In p a ze th := by constructor <;> norm_num [A4.par, vl] <;> linarith
  have e : ((A4.par.kn : ℕ) : ℝ) / (A4.par.kd : ℕ) = 14 / 25 := by norm_num [A4.par]
  have := certE (σ := σ) A4.good A4.gain_ok (γ := 1 / 10 ^ 7) (by norm_num) (by norm_num [A4.par, vl]) A4.ok hI A4.la (by linarith) (by linarith)
  rwa [e] at this

theorem B4.cert {σ : ℝ} (h : Loc p a ze th (14 / 25)) (hq : 3 / 100 ≤ p - 1) (hb : 2 / 3 + 3 / 50 * (p - 1) ≤ a) (hz : ze ≤ 1 / 5 * (p - 1)) :
    Cert 1000 σ 1 (1 / 10 ^ 7) p a (14 / 25) (a - th * (ze * (1 - a))) (ze * (1 - a)) [] := by
  obtain ⟨h0, h1, a0, a1, z0, z1, t0, t1⟩ := h
  have hI : B4.par.In p a ze th := by constructor <;> norm_num [B4.par, vl] <;> linarith
  have e : ((B4.par.kn : ℕ) : ℝ) / (B4.par.kd : ℕ) = 14 / 25 := by norm_num [B4.par]
  have := certE (σ := σ) B4.good B4.gain_ok (γ := 1 / 10 ^ 7) (by norm_num) (by norm_num [B4.par, vl]) B4.ok hI B4.la (by linarith) (by linarith)
  rwa [e] at this

theorem M4.cert (h : Loc p a ze th (14 / 25)) (hb : 2 / 3 + 3 / 50 * (p - 1) ≤ a) (hz : 1 / 5 * (p - 1) ≤ ze) :
    CertS 1000 (1 / 10 ^ 7) p a (14 / 25) (a - th * (ze * (1 - a))) (ze * (1 - a)) [] := by
  obtain ⟨h0, h1, a0, a1, z0, z1, t0, t1⟩ := h
  have hI : M4.par.In p a ze th := by constructor <;> norm_num [M4.par, vl] <;> linarith
  have e : ((M4.par.kn : ℕ) : ℝ) / (M4.par.kd : ℕ) = 14 / 25 := by norm_num [M4.par]
  have := certA M4.good M4.ok hI M4.la (by linarith) (by linarith)
  rw [e] at this
  exact Corner.certS_mono le_rfl (show 1 / 10 ^ 7 ≤ vl M4.par.wt by norm_num [M4.par, vl]) this

/-! ## Assembly -/

/-- The set of the band. -/
def bandSet : Set (ℝ × ℝ) := {x | 101 / 100 ≤ x.1 ∧ x.1 ≤ 53 / 50 ∧ 331 / 500 ≤ x.2 ∧ x.2 ≤ 27 / 40 + 3 / 25 * (x.1 - 1)}

theorem bandCert : CertOne bandSet := by
  have hs := sig_pos
  refine ⟨1024, min sig (1 / 10 ^ 7), 1, 1 / 10 ^ 7, lt_min hs (by norm_num), one_pos, by norm_num, ?_⟩
  rintro p a ⟨h1, h2, h3, h4⟩
  simp only at h1 h2 h3 h4
  have S : ∀ {k X Z : ℝ}, CertS 1000 (1 / 10 ^ 7) p a k X Z [] → Cert 1024 (min sig (1 / 10 ^ 7)) 1 (1 / 10 ^ 7) p a k X Z [] := fun h =>
    Or.inl (Corner.certS_mono (by norm_num) (min_le_right _ _) h)
  have O : ∀ {k X Z : ℝ}, CertS 1024 sig p a k X Z [] → Cert 1024 (min sig (1 / 10 ^ 7)) 1 (1 / 10 ^ 7) p a k X Z [] := fun h =>
    Or.inl (Corner.certS_mono le_rfl (min_le_left _ _) h)
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  rcases lt_or_ge a (2 / 3) with ha | ha
  · refine ⟨57 / 100, by norm_num, by norm_num, fun ze th X Z z0 z1 t1 t2 hZ hX X0 => ?_⟩
    subst hZ; subst hX
    rcases le_or_gt (1 / 16) ze with hz | hz
    · rcases lt_or_ge (p - 1) (3 / 100) with hq | hq
      · have := Outer.leaf (E := Outer.e0) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) Outer.g0_ok Outer.t0_ok (p := p) (a := a) (ze := ze) (th := th)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) hz z1 t1 (by norm_num [Outer.e0]; linarith) X0
        rw [show ((Outer.e0.k : ℕ) : ℝ) / 1000 = 57 / 100 by norm_num [Outer.e0]] at this
        exact O this
      · have := Outer.leaf (E := Outer.e2) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) Outer.g2_ok Outer.t2_ok (p := p) (a := a) (ze := ze) (th := th)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) hz z1 t1 (by norm_num [Outer.e2]; linarith) X0
        rw [show ((Outer.e2.k : ℕ) : ℝ) / 1000 = 57 / 100 by norm_num [Outer.e2]] at this
        exact O this
    · have L : Loc p a ze th (57 / 100) := ⟨by linarith, by linarith, h3, h4, z0, hz.le, t1, t2⟩
      rcases le_total ze (1 / 10 * (p - 1)) with hl | hl
      · rcases le_total (p - 1) (3 / 100) with hq | hq
        · exact S (A2.cert L hq ha.le hl)
        · exact S (B2.cert L hq ha.le hl)
      · exact S (M2.cert L ha.le hl)
  · refine ⟨14 / 25, by norm_num, by norm_num, fun ze th X Z z0 z1 t1 t2 hZ hX X0 => ?_⟩
    subst hZ; subst hX
    rcases le_or_gt (1 / 16) ze with hz | hz
    · rcases lt_or_ge (p - 1) (3 / 100) with hq | hq
      · have := Outer.leaf (E := Outer.e1) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) Outer.g1_ok Outer.t1_ok (p := p) (a := a) (ze := ze) (th := th)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) hz z1 t1 (by norm_num [Outer.e1]; linarith) X0
        rw [show ((Outer.e1.k : ℕ) : ℝ) / 1000 = 14 / 25 by norm_num [Outer.e1]] at this
        exact O this
      · have := Outer.leaf (E := Outer.e3) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) Outer.g3_ok Outer.t3_ok (p := p) (a := a) (ze := ze) (th := th)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) hz z1 t1 (by norm_num [Outer.e3]; linarith) X0
        rw [show ((Outer.e3.k : ℕ) : ℝ) / 1000 = 14 / 25 by norm_num [Outer.e3]] at this
        exact O this
    · have L : Loc p a ze th (14 / 25) := ⟨by linarith, by linarith, h3, h4, z0, hz.le, t1, t2⟩
      rcases le_total a (2 / 3 + 3 / 50 * (p - 1)) with hb | hb
      · rcases le_total ze (1 / 10 * (p - 1)) with hl | hl
        · rcases le_total (p - 1) (3 / 100) with hq | hq
          · exact S (A3.cert L hq ha hb hl)
          · exact S (B3.cert L hq ha hb hl)
        · exact S (M3.cert L ha hb hl)
      · rcases le_total ze (1 / 5 * (p - 1)) with hl | hl
        · rcases le_total (p - 1) (3 / 100) with hq | hq
          · exact (A4.cert L hq hb hl).mono (by norm_num)
          · exact (B4.cert L hq hb hl).mono (by norm_num)
        · exact S (M4.cert L hb hl)

/-- **The band for `1.01 ≤ p ≤ 1.06`.** -/
theorem band : RangeOn bandSet := (special _).1 bandCert

/-- The part of the band for a cell of `Low`. -/
theorem cell {q0 q1 a1 : ℕ} (h : q1 ≤ 60) (h' : 25 * a1 ≤ 16875 + 3 * q0) : RangeOn (cset (101 / 100) q0 q1 664 a1) := by
  refine band.mono fun x hx => ?_
  obtain ⟨g0, g1, g2, g3, g4⟩ := hx
  have c1 : (q1 : ℝ) ≤ 60 := by exact_mod_cast h
  have c2 : 25 * (a1 : ℝ) ≤ 16875 + 3 * q0 := by exact_mod_cast h'
  push_cast at g3
  exact ⟨g0, by linarith, by linarith, by linarith⟩

theorem b10 : RangeOn (cset (101 / 100) 10 30 664 674) := cell (by decide) (by decide)
theorem b30 : RangeOn (cset (101 / 100) 30 50 664 677) := cell (by decide) (by decide)
theorem b50 : RangeOn (cset (101 / 100) 50 60 664 680) := cell (by decide) (by decide)

end PowersFive.Low.Band
