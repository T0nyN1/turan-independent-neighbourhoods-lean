import PowersFive.High.Dom

/-!
# One end of the interval for `p`: all types, and the final inequality
-/

namespace PowersFive.High

open Powers.Band (P1 evL)

attribute [local irreducible] Wm H H1 ml ng sb ps mx nn ln iz

variable {x y t : ℝ} {G : Geo} {a ze th : ℝ}

/-! ## All pieces for one type -/

/-- The size of the constants. -/
structure Con.Ok (C : Con) : Prop where
  wJ : C.wJ ≤ 2 ^ 20
  mu0 : C.mu0 ≤ 2 ^ 20
  mu1 : C.mu1 ≤ 2 ^ 20
  nu : C.nu ≤ 2 ^ 24
  Lam : ∀ n i, ((C.Lam.getD n []).getD i 0).natAbs ≤ 2 ^ 24

/-- What the numbers of a piece stand for; `rh` contains the factor `p`. -/
structure PreOk (G : Geo) (t : ℝ) (R : Pre) (al be rh lo hi : ℝ) : Prop where
  al : Pk t 107 5 R.al (10 ^ 30 * (1 + t) ^ 5 * al)
  be : Pk t 160 6 R.be (G.D * (10 ^ 36 * (1 + t) ^ 6 * be))
  rh : Pk t 110 5 R.rh (10 ^ 30 * (1 + t) ^ 5 * rh)
  lo : Pk t 21 1 R.lo (10 ^ 6 * (1 + t) * lo)
  hi : Pk t 21 1 R.hi (10 ^ 6 * (1 + t) * hi)

noncomputable def lamR (C : Con) (n i : ℕ) : ℝ := (((C.Lam.getD n []).getD i 0 : ℤ) : ℝ) / 10 ^ 5

theorem pow24_le : 2 ^ 24 ≤ Wm := by rw [Wm_eq]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)

theorem b1_Pk : Pk t 1 1 b1 (1 + t) := (Pk.bin (t := t) 1).eq (pow_one _)
theorem b4_Pk : Pk t 4 4 b4 ((1 + t) ^ 4) := Pk.bin 4
theorem b5_Pk : Pk t 5 5 b5 ((1 + t) ^ 5) := Pk.bin 5
theorem b8_Pk : Pk t 8 8 b8 ((1 + t) ^ 8) := Pk.bin 8
theorem b10_Pk : Pk t 10 10 b10 ((1 + t) ^ 10) := Pk.bin 10
attribute [local irreducible] b1 b4 b5 b8 b10

theorem lam_Pk {C : Con} (hC : C.Ok) (n i : ℕ) : Pk t 129 5 (lam (C.Lam.getD n []) i) (10 ^ 35 * (1 + t) ^ 5 * lamR C n i) := by
  have h := hC.Lam n i
  have h1 := ((Pk.iz (t := t) h (h.trans pow24_le)).mul (Pk.const (t := t) (e := 100) (c := 10 ^ 30) (by norm_num))).mul b5_Pk
  refine (h1.mono (by norm_num) (by norm_num)).eq ?_
  unfold lamR; push_cast; ring

/-- The gain. -/
noncomputable def gaR (E fA : Bool) : ℝ := if E && fA then 1 / 100 else 0

theorem onPiece_sound (h : Env G x y t a ze th) {C : Con} (hC : C.Ok) {R : Pre} {al be rh lo hi : ℝ} (hR : PreOk G t R al be rh lo hi) (E fA fN : Bool) {gb g co w w' : ℕ}
    {n : ℕ} {W W' : ℝ} (hco : co ≤ 2 ^ 24) (hgb : Pk t 184 6 gb (V5 G t * (10 ^ 6 * (1 + t)) * (gaR E fA * (1 - a))))
    (hg : Pk t 134 5 g (10 ^ 35 * (1 + t) ^ 5 * gaR E fA)) (hw : Pk t 134 5 w (10 ^ 35 * (1 + t) ^ 5 * W)) (hw' : Pk t 134 5 w' (10 ^ 35 * (1 + t) ^ 5 * W')) (c : ℕ) :
    ∃ M, Fk x y t 228 6 (onPiece C G fA fN gb g co w w' (lam (C.Lam.getD n []) 0) (lam (C.Lam.getD n []) 1) (lam (C.Lam.getD n []) 2) (lam (C.Lam.getD n []) 3) c R)
        (K6 G x y t * M) ∧
      PD (G.k / 1000) (a - th * (ze * (1 - a))) (ze * (1 - a)) a (gaR E fA) fA fN (co / 10 ^ 5) al be rh lo hi (C.mu0 / 10 ^ 5) (C.mu1 / 10 ^ 5)
        (lamR C n 0 - W) (lamR C n 1 - W) (lamR C n 2 - W') (lamR C n 3 - W') M := by
  have h1 := ((Pk.const (t := t) hco).mul hR.al).mono (e' := 134) (d' := 5) (by norm_num) (by norm_num)
  have l (i : ℕ) := (lam_Pk (t := t) hC n i).mono (e' := 134) (d' := 5) (by norm_num) (by norm_num)
  have m0 := ((Pk.const (t := t) hC.mu0).mul hR.rh).mono (e' := 134) (d' := 5) (by norm_num) (by norm_num)
  have m1 := ((Pk.const (t := t) hC.mu1).mul hR.rh).mono (e' := 134) (d' := 5) (by norm_num) (by norm_num)
  have hb := (((Pk.const (t := t) hco).mul hR.be).mono (e' := 184) (d' := 6) (by norm_num) (by norm_num)).add hgb
  unfold onPiece
  refine piece_sound h c (hb.eq ?_) hR.hi hR.lo (((h1.add (l 0)).add (m0.sub hw)).eq ?_) (((h1.add (l 1)).add (m1.sub hw)).eq ?_)
    (((h1.add (l 2)).sub (hw'.add hg)).eq ?_) (((h1.add (l 3)).sub (hw'.add hg)).eq ?_)
  · unfold V5; field_simp
  all_goals field_simp; ring

/-- The product of the weights of the vertices of a 4-tuple with `T` vertices in `A`. -/
noncomputable def wtR (C : Con) (a : ℝ) (T : ℕ) : ℝ := C.nu / 10 ^ 5 * ((2 * (1 - a)) ^ T * a ^ (4 - T))

theorem wts_sound (h : Env G x y t a ze th) {C : Con} (hC : C.Ok) {T : ℕ} (hT : T ≤ 4) :
    Pk t 134 5 (((wts G.a G.b).map fun z => ml C.nu (ml z (ml 2 G.b))).getD T 0) (10 ^ 35 * (1 + t) ^ 5 * (wtR C a T * (2 * (1 - a)))) ∧
      Pk t 134 5 (((wts G.a G.b).map fun z => ml C.nu (ml z G.a)).getD T 0) (10 ^ 35 * (1 + t) ^ 5 * (wtR C a T * a)) := by
  have ha := h.ha.mono (e' := 22) (d' := 1) (by norm_num) le_rfl
  have hb := (Pk.const (t := t) (c := 2) (e := 1) (by norm_num)).mul h.hb
  have hn := Pk.const (t := t) hC.nu
  have key (z : ℕ) (r : ℝ) (hz : Pk t 88 4 z ((10 ^ 6 * (1 + t)) ^ 4 * r)) : Pk t 134 5 (ml C.nu (ml z (ml 2 G.b))) (10 ^ 35 * (1 + t) ^ 5 * (C.nu / 10 ^ 5 * r * (2 * (1 - a)))) ∧
      Pk t 134 5 (ml C.nu (ml z G.a)) (10 ^ 35 * (1 + t) ^ 5 * (C.nu / 10 ^ 5 * r * a)) :=
    ⟨((hn.mul (hz.mul hb)).mono (by norm_num) (by norm_num)).eq (by push_cast; ring), ((hn.mul (hz.mul ha)).mono (by norm_num) (by norm_num)).eq (by push_cast; ring)⟩
  unfold wts wtR
  interval_cases T
  · exact key _ _ ((((ha.mul ha).mul (ha.mul ha)).mono (by norm_num) (by norm_num)).eq (by push_cast; ring))
  · exact key _ _ (((hb.mul (ha.mul (ha.mul ha))).mono (by norm_num) (by norm_num)).eq (by push_cast; ring))
  · exact key _ _ ((((hb.mul hb).mul (ha.mul ha)).mono (by norm_num) (by norm_num)).eq (by push_cast; ring))
  · exact key _ _ ((((hb.mul hb).mul (hb.mul ha)).mono (by norm_num) (by norm_num)).eq (by push_cast; ring))
  · exact key _ _ ((((hb.mul hb).mul (hb.mul hb)).mono (by norm_num) (by norm_num)).eq (by push_cast; ring))

/-- `A`-flag and `N(S)`-flag of a type. -/
def flA (τ : ℕ × ℕ × ℕ × ℕ) : Bool := Nat.beq (τ.2.2.1 + τ.2.2.2) 0
def flN (τ : ℕ × ℕ × ℕ × ℕ) : Bool := Nat.beq (τ.2.1 + τ.2.2.2) 0

/-- The condition for one type on one piece, with the data of the checker. -/
def PDn (C : Con) (kap X Z a : ℝ) (E : Bool) (n : ℕ) (al be rh lo hi M : ℝ) : Prop :=
  let τ := tab.getD n (0, 0, 0, 0)
  PD kap X Z a (gaR E (flA τ)) (flA τ) (flN τ) ((C.wJ + C.mu0 * τ.1 + C.mu1 * τ.2.1) / 10 ^ 5) al be rh lo hi (C.mu0 / 10 ^ 5) (C.mu1 / 10 ^ 5)
    (lamR C n 0 - wtR C a (τ.1 + τ.2.1) * (2 * (1 - a))) (lamR C n 1 - wtR C a (τ.1 + τ.2.1) * (2 * (1 - a))) (lamR C n 2 - wtR C a (τ.1 + τ.2.1) * a)
    (lamR C n 3 - wtR C a (τ.1 + τ.2.1) * a) M

theorem tab_le : ∀ n < 35, (tab.getD n (0, 0, 0, 0)).1 + (tab.getD n (0, 0, 0, 0)).2.1 ≤ 4 := by decide +kernel

theorem typ_sound (h : Env G x y t a ze th) {C : Con} (hC : C.Ok) {R0 R1 R2 : Pre} {al0 be0 rh0 lo0 hi0 al1 be1 rh1 lo1 hi1 al2 be2 rh2 lo2 hi2 : ℝ}
    (h0 : PreOk G t R0 al0 be0 rh0 lo0 hi0) (h1 : PreOk G t R1 al1 be1 rh1 lo1 hi1) (h2 : PreOk G t R2 al2 be2 rh2 lo2 hi2) (E : Bool) {gb : ℕ}
    (hgb : Pk t 184 6 gb (V5 G t * (10 ^ 6 * (1 + t)) * (1 / 100 * (1 - a)))) {n : ℕ} (hn : n < 35) (c : ℕ) :
    ∃ M, Fk x y t 232 6 (typ E C G R0 R1 R2 ((wts G.a G.b).map fun z => ml C.nu (ml z (ml 2 G.b))) ((wts G.a G.b).map fun z => ml C.nu (ml z G.a)) gb
          (C.Lam.getD n []) (tab.getD n (0, 0, 0, 0)) c) (K6 G x y t * M) ∧
      PDn C (G.k / 1000) (a - th * (ze * (1 - a))) (ze * (1 - a)) a E n al0 be0 rh0 lo0 hi0 M ∧
      PDn C (G.k / 1000) (a - th * (ze * (1 - a))) (ze * (1 - a)) a E n al1 be1 rh1 lo1 hi1 M ∧
      PDn C (G.k / 1000) (a - th * (ze * (1 - a))) (ze * (1 - a)) a E n al2 be2 rh2 lo2 hi2 M := by
  have hT := tab_le n hn
  unfold PDn typ
  generalize tab.getD n (0, 0, 0, 0) = τ at hT
  obtain ⟨w1, w2⟩ := wts_sound h hC hT
  have hco : C.wJ + C.mu0 * τ.1 + C.mu1 * τ.2.1 ≤ 2 ^ 24 := by
    have e1 := Nat.mul_le_mul hC.mu0 (show τ.1 ≤ 4 by omega)
    have e2 := Nat.mul_le_mul hC.mu1 (show τ.2.1 ≤ 4 by omega)
    have := hC.wJ
    omega
  have hgb' : Pk t 184 6 (if E && flA τ then gb else 0) (V5 G t * (10 ^ 6 * (1 + t)) * (gaR E (flA τ) * (1 - a))) := by
    unfold gaR
    split_ifs
    · exact hgb
    · exact Pk.zero.eq (by ring)
  have hg : Pk t 134 5 (if E && flA τ then ml (10 ^ 33) b5 else 0) (10 ^ 35 * (1 + t) ^ 5 * gaR E (flA τ)) := by
    unfold gaR
    split_ifs
    · exact (((Pk.const (t := t) (c := 10 ^ 33) (e := 110) (by norm_num)).mul b5_Pk).mono (by norm_num) (by norm_num)).eq (by push_cast; ring)
    · exact Pk.zero.eq (by ring)
  have F {R : Pre} {al be rh lo hi : ℝ} (hR : PreOk G t R al be rh lo hi) (c : ℕ) := onPiece_sound h hC hR E (flA τ) (flN τ) (n := n) hco hgb' hg w1 w2 c
  obtain ⟨M0, a0, b0⟩ := F h0 (c % 256)
  obtain ⟨M1, a1, b1⟩ := F h1 (c / 256 % 256)
  obtain ⟨M2, a2, b2⟩ := F h2 (c / 65536 % 256)
  obtain ⟨r1, r10, r11, hr1⟩ := a0.mx a1 (by norm_num) (by norm_num) h.ht h.hx h.hy
  obtain ⟨r2, r20, r21, hr2⟩ := hr1.mx (a2.mono (by norm_num)) (by norm_num) (by norm_num) h.ht h.hx h.hy
  have hK := h.K6_pos
  have e {M r : ℝ} (hM : K6 G x y t * M ≤ r) : M ≤ r / K6 G x y t := by rw [le_div_iff₀ hK, mul_comm]; exact hM
  have ec : ((C.wJ + C.mu0 * τ.1 + C.mu1 * τ.2.1 : ℕ) : ℝ) = C.wJ + C.mu0 * τ.1 + C.mu1 * τ.2.1 := by push_cast; ring
  rw [ec] at b0 b1 b2
  exact ⟨r2 / K6 G x y t, hr2.eq (by field_simp), b0.mono (e (r10.trans r20)), b1.mono (e (r11.trans r20)), b2.mono (e r21)⟩

end PowersFive.High
