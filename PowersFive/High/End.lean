import PowersFive.High.Horner

/-!
# The final inequality at one end
-/

namespace PowersFive.High

set_option exponentiation.threshold 600

open Powers.Band (P1 evL)

attribute [local irreducible] Wm H H1 ml ng sb ps mx nn ln iz b1 b4 b5 b8 b10

variable {x y t : ℝ} {G : Geo} {a ze th : ℝ}

/-- What the numbers for one end stand for. -/
structure EndOk (t : ℝ) (R : End) (r1 m1 m2 T : ℝ) : Prop where
  P : R.P ≤ 511
  r1 : Pk t 23 1 R.r1 (10 ^ 6 * (1 + t) * r1)
  m1 : Pk t 23 1 R.m1 (10 ^ 6 * (1 + t) * m1)
  m2 : Pk t 23 1 R.m2 (10 ^ 6 * (1 + t) * m2)
  T : Pk t 23 1 R.T (10 ^ 6 * (1 + t) * T)

theorem half_Pk : Pk t 21 1 half (10 ^ 6 * (1 + t) * (1 / 2)) := (Pk.ln (t := t) (x := 500000) (y := 500000) (by norm_num)).eq (by push_cast; ring)
theorem one_Pk : Pk t 23 1 one (10 ^ 6 * (1 + t) * 1) := (Pk.ln (t := t) (x := 1000000) (y := 1000000) (by norm_num)).eq (by push_cast; ring)

/-- `PDn` on the three pieces. -/
def PD3 (C : Con) (kap X Z a : ℝ) (E : Bool) (n : ℕ) (P r1 m1 m2 ρ1 ρ2 M : ℝ) : Prop :=
  PDn C kap X Z a E n r1 0 (P * ρ1) 0 (1 - a) M ∧ PDn C kap X Z a E n m1 ((r1 - m1) * (1 - a)) (P * ρ2) (1 - a) (1 / 2) M ∧
    PDn C kap X Z a E n m2 ((1 - m2) * a) (P * 1) (1 / 2) a M

theorem Ms_sound (h : Env G x y t a ze th) {C : Con} (hC : C.Ok) {R : End} {r1 m1 m2 T ρ1 ρ2 : ℝ} (hR : EndOk t R r1 m1 m2 T) {rh1 rh2 : ℕ}
    (h1 : Pk t 23 1 rh1 (10 ^ 6 * (1 + t) * ρ1)) (h2 : Pk t 23 1 rh2 (10 ^ 6 * (1 + t) * ρ2)) (E : Bool) (c n : ℕ) (hn : n < 35) :
    ∃ M, Qk x y t 234 6 (Ms E C G R rh1 rh2 c n) (K6 G x y t * M) ∧
      PD3 C (G.k / 1000) (a - th * (ze * (1 - a))) (ze * (1 - a)) a E n (R.P / 100) r1 m1 m2 ρ1 ρ2 M := by
  have hP := hR.P
  have hal {z : ℕ} {r : ℝ} (hz : Pk t 23 1 z (10 ^ 6 * (1 + t) * r)) : Pk t 107 5 (ml (10 ^ 24) (ml z b4)) (10 ^ 30 * (1 + t) ^ 5 * r) :=
    (((Pk.const (t := t) (e := 80) (c := 10 ^ 24) (by norm_num)).mul (hz.mul b4_Pk)).mono (by norm_num) (by norm_num)).eq (by push_cast; ring)
  have hPc : 10 ^ 22 * R.P ≤ 2 ^ 83 := (Nat.mul_le_mul_left _ hP).trans (by norm_num)
  have hrh {z : ℕ} {r : ℝ} (hz : Pk t 23 1 z (10 ^ 6 * (1 + t) * r)) : Pk t 110 5 (ml (10 ^ 22 * R.P) (ml z b4)) (10 ^ 30 * (1 + t) ^ 5 * (R.P / 100 * r)) :=
    (((Pk.const (t := t) hPc).mul (hz.mul b4_Pk)).mono (by norm_num) (by norm_num)).eq (by push_cast; ring)
  have hDc : 10 ^ 24 * G.D ≤ 2 ^ 111 := (Nat.mul_le_mul_left _ h.D_le).trans (by norm_num)
  have hbe {u v z : ℕ} {r s z' : ℝ} (hu : Pk t 23 1 u (10 ^ 6 * (1 + t) * r)) (hv : Pk t 23 1 v (10 ^ 6 * (1 + t) * s)) (hz : Pk t 21 1 z (10 ^ 6 * (1 + t) * z')) :
      Pk t 160 6 (ml (10 ^ 24 * G.D) (ml (ml (sb u v) z) b4)) (G.D * (10 ^ 36 * (1 + t) ^ 6 * ((r - s) * z'))) :=
    (((Pk.const (t := t) hDc).mul (((hu.sub hv).mul hz).mul b4_Pk)).mono (by norm_num) (by norm_num)).eq (by push_cast; ring)
  have hDc' : 10 ^ 33 * G.D ≤ 2 ^ 141 := (Nat.mul_le_mul_left _ h.D_le).trans (by norm_num)
  have hgb : Pk t 184 6 (ml (10 ^ 33 * G.D) (ml G.b b5)) (V5 G t * (10 ^ 6 * (1 + t)) * (1 / 100 * (1 - a))) :=
    (((Pk.const (t := t) hDc').mul (h.hb.mul b5_Pk)).mono (by norm_num) (by norm_num)).eq (by unfold V5; push_cast; ring)
  obtain ⟨M, hM, p0, p1, p2⟩ := typ_sound h hC (al0 := r1) (be0 := 0) (rh0 := R.P / 100 * ρ1) (lo0 := 0) (hi0 := 1 - a) (R0 := ⟨ml (10 ^ 24) (ml R.r1 b4), ml (10 ^ 22 * R.P) (ml rh1 b4), 0, G.b, 0⟩)
    (R1 := ⟨ml (10 ^ 24) (ml R.m1 b4), ml (10 ^ 22 * R.P) (ml rh2 b4), ml (10 ^ 24 * G.D) (ml (ml (sb R.r1 R.m1) G.b) b4), half, G.b⟩)
    (R2 := ⟨ml (10 ^ 24) (ml R.m2 b4), ml (10 ^ 22 * R.P) (ml one b4), ml (10 ^ 24 * G.D) (ml (ml (sb one R.m2) G.a) b4), G.a, half⟩)
    ⟨hal hR.r1, Pk.zero.eq (by ring), hrh h1, Pk.zero.eq (by ring), h.hb⟩ ⟨hal hR.m1, hbe hR.r1 hR.m1 h.hb, hrh h2, h.hb, half_Pk⟩
    ⟨hal hR.m2, hbe one_Pk hR.m2 h.ha, hrh one_Pk, half_Pk, h.ha⟩ E hgb hn (c / 2 ^ (24 * n) % 2 ^ 24)
  exact ⟨M, hM.toQ, p0, p1, p2⟩

/-- The unit of the weights of the atoms. -/
noncomputable def Su (G : Geo) (x y t : ℝ) : ℝ := 10 ^ 6 * (1 + t) * (G.k * 2 ^ 20 * ((1 + x) * (1 + y)))

theorem box4 {z : ℕ} {r : ℝ} {e d : ℕ} (hz : Pk t e d z r) : Qk x y t (e + 2) d [[z, z], [z, z]] ((1 + x) * (1 + y) * r) := (Qk.t4 hz hz hz hz).eq (by ring)

theorem u_sound (h : Env G x y t a ze th) :
    Qk x y t 55 1 (u0 G) (Su G x y t * (a - th * (ze * (1 - a)))) ∧ Qk x y t 55 1 (u1 G) (Su G x y t * (th * (ze * (1 - a)))) ∧
      Qk x y t 55 1 (u2 G) (Su G x y t * (ze * (1 - a))) ∧ Qk x y t 55 1 (u3 G) (Su G x y t * (1 - a - ze * (1 - a))) := by
  have hq := Pk.const (t := t) h.q_le
  have hq' : (G.q0 : ℝ) = G.k * 2 ^ 20 := by rw [h.hq]; push_cast; ring
  have q1 : Qk x y t 33 0 G.q1.t (G.k * 2 ^ 20 * ((1 + x) * (1 + y) * (ze * th))) :=
    (Qk.t4 (Pk.const (t := t) h.a1) (Pk.const h.b1) (Pk.const h.c1) (Pk.const h.d1)).eq h.v1
  have q2 : Qk x y t 33 0 G.q2.t (G.k * 2 ^ 20 * ((1 + x) * (1 + y) * ze)) := by
    refine Qk.eq (s := G.k * 2 ^ 20 * ((1 + x) * (1 + y) * ze)) ?_ rfl
    have hb := h.b2; have hd := h.d2
    have := Qk.t4 (x := x) (y := y) (Pk.const (t := t) h.a2) (Pk.const (t := t) (e := 31) (c := G.q2.b) (by rw [hb]; exact h.a2)) (Pk.const (t := t) h.c2)
      (Pk.const (t := t) (e := 31) (c := G.q2.d) (by rw [hd]; exact h.c2))
    refine this.eq ?_
    rw [hb, hd]; exact h.v2
  have e1 : Qk x y t 54 1 (u1 G) (Su G x y t * (th * (ze * (1 - a)))) := (Qk.smul h.hb q1).eq (by unfold Su; ring)
  have e2 : Qk x y t 54 1 (u2 G) (Su G x y t * (ze * (1 - a))) := (Qk.smul h.hb q2).eq (by unfold Su; ring)
  have a4 := (box4 (x := x) (y := y) (h.ha.mul hq)).mono (e' := 54) (d' := 1) (by norm_num) (by norm_num)
  have b4 := (box4 (x := x) (y := y) (h.hb.mul hq)).mono (e' := 54) (d' := 1) (by norm_num) (by norm_num)
  exact ⟨(a4.add e1.neg).eq (by rw [hq']; unfold Su; ring), e1.mono (by norm_num) le_rfl, e2.mono (by norm_num) le_rfl, (b4.add e2.neg).eq (by rw [hq']; unfold Su; ring)⟩

theorem bb_Qk : Qk x y t 10 0 bb ((1 + x) ^ 5 * (1 + y) ^ 5) := (Qk.const bb (by decide)).eq (by simp [bb, evL]; ring)
theorem bb4_Qk : Qk x y t 8 0 bb4 ((1 + x) ^ 4 * (1 + y) ^ 4) := (Qk.const bb4 (by decide)).eq (by simp [bb4, evL]; ring)

theorem scal_le (h : Env G x y t a ze th) : scal G ≤ 2 ^ 181 := by
  unfold scal
  have h1 : G.k ^ 5 ≤ 2 ^ 50 := (Nat.pow_le_pow_left h.k1 5).trans (by norm_num)
  calc G.D * G.k ^ 5 * 2 ^ 100 ≤ 2 ^ 31 * 2 ^ 50 * 2 ^ 100 := Nat.mul_le_mul_right _ (Nat.mul_le_mul h.D_le h1)
    _ = 2 ^ 181 := by norm_num

/-- The factor of the final inequality. -/
noncomputable def Fu (G : Geo) (x y t : ℝ) : ℝ := 81 * 10 ^ 65 * (G.D * G.k ^ 5 * 2 ^ 100) * ((1 + t) ^ 10 * ((1 + x) ^ 5 * (1 + y) ^ 5))

attribute [irreducible] Fu

theorem Fu_pos (h : Env G x y t a ze th) : 0 < Fu G x y t := by
  have h1 : 0 < G.D := by rw [h.hD]; have := h.k0; have := h.q0; positivity
  have h2 : (0 : ℝ) < G.D := by exact_mod_cast h1
  have h3 : (0 : ℝ) < G.k := by exact_mod_cast h.k0
  have := h.ht; have := h.hx; have := h.hy
  unfold Fu; positivity

theorem scal_cast : ((scal G : ℕ) : ℝ) = G.D * G.k ^ 5 * 2 ^ 100 := by unfold scal; push_cast; ring

theorem edg_sound (h : Env G x y t a ze th) {C : Con} (hC : C.Ok) :
    Qk x y t 475 10 (edg C G) (Fu G x y t * (40 / 81 * (C.nu / 10 ^ 5 * (3 * (a * (1 - a))) ^ 5))) := by
  have h1 := h.ha.mul h.hb
  have h2 : 40 * 243 * C.nu * scal G ≤ 2 ^ 219 := by
    calc 40 * 243 * C.nu * scal G ≤ 40 * 243 * 2 ^ 24 * 2 ^ 181 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hC.nu) (scal_le h)
      _ ≤ 2 ^ 219 := by norm_num
  have h3 := Qk.smul (x := x) (y := y) ((Pk.const (t := t) h2).mul (((h1.mul h1).mul (h1.mul h1)).mul h1)) bb_Qk
  refine (h3.mono (by norm_num) (by norm_num)).eq ?_
  unfold Fu
  push_cast
  rw [scal_cast]
  generalize 1 + t = w; generalize 1 + x = X; generalize 1 + y = Y; generalize 1 - a = b
  ring

theorem lfS_sound (h : Env G x y t a ze th) {C : Con} (hC : C.Ok) {R : End} {r1 m1 m2 T : ℝ} (hR : EndOk t R r1 m1 m2 T) :
    Qk x y t 475 10 (lfS C G R) (Fu G x y t * (T * (C.wJ / 10 ^ 5 + (4 + R.P / 100) * (C.mu0 / 10 ^ 5 * (a - th * (ze * (1 - a))) + C.mu1 / 10 ^ 5 * (th * (ze * (1 - a))))) -
      1 / 10 ^ 5)) := by
  obtain ⟨e0, e1, -, -⟩ := u_sound h
  have hP := hR.P
  have hq' : (G.q0 : ℝ) = G.k * 2 ^ 20 := by rw [h.hq]; push_cast; ring
  have w1 : C.wJ * 100000000 * G.q0 ≤ 2 ^ 77 := by
    calc C.wJ * 100000000 * G.q0 ≤ 2 ^ 20 * 100000000 * 2 ^ 30 := Nat.mul_le_mul (Nat.mul_le_mul_right _ hC.wJ) h.q_le
      _ ≤ 2 ^ 77 := by norm_num
  have w2 {m : ℕ} (hm : m ≤ 2 ^ 20) : (400 + R.P) * m ≤ 2 ^ 30 := by
    calc (400 + R.P) * m ≤ 911 * 2 ^ 20 := Nat.mul_le_mul (by omega) hm
      _ ≤ 2 ^ 30 := by norm_num
  have d1 := (box4 (x := x) (y := y) (b1_Pk.mul (Pk.const (t := t) w1))).mono (e' := 86) (d' := 1) (by norm_num) (by norm_num)
  have d2 := (Qk.smul (Pk.const (t := t) (w2 hC.mu0)) e0).add (Qk.smul (Pk.const (t := t) (w2 hC.mu1)) e1)
  have d3 := d1.add (d2.mono (e' := 86) (d' := 1) (by norm_num) (by norm_num))
  have c1 : 81 * 10 ^ 46 * G.D * G.k ^ 4 * 2 ^ 80 ≤ 2 ^ 311 := by
    calc 81 * 10 ^ 46 * G.D * G.k ^ 4 * 2 ^ 80 ≤ 81 * 10 ^ 46 * 2 ^ 31 * 1000 ^ 4 * 2 ^ 80 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ h.D_le) (Nat.pow_le_pow_left h.k1 4))
      _ ≤ 2 ^ 311 := by norm_num
  have c2 : 81 * 10 ^ 60 * scal G ≤ 2 ^ 388 := by
    calc 81 * 10 ^ 60 * scal G ≤ 81 * 10 ^ 60 * 2 ^ 181 := Nat.mul_le_mul_left _ (scal_le h)
      _ ≤ 2 ^ 388 := by norm_num
  have l1 := Qk.smul ((hR.T.mul (Pk.const (t := t) c1)).mul b8_Pk) (d3.mul bb4_Qk)
  have l2 := Qk.smul (x := x) (y := y) ((Pk.const (t := t) c2).mul b10_Pk) bb_Qk
  refine ((l1.mono (e' := 474) (d' := 10) (by norm_num) (by norm_num)).add (l2.mono (e' := 474) (d' := 10) (by norm_num) (by norm_num)).neg).eq ?_
  unfold Fu Su
  push_cast
  rw [scal_cast, hq']
  generalize 1 + t = w; generalize 1 + x = X; generalize 1 + y = Y; generalize a - th * (ze * (1 - a)) = u; generalize th * (ze * (1 - a)) = v
  field_simp
  ring

theorem lfE_sound (h : Env G x y t a ze th) {C : Con} (hC : C.Ok) {R : End} {r1 m1 m2 T : ℝ} (hR : EndOk t R r1 m1 m2 T) :
    Qk x y t 475 10 (lfE C G R) (Fu G x y t * (Dual.Ftar a r1 * (C.wJ / 10 ^ 5))) := by
  have ha := h.ha; have hb := h.hb
  have c1 : 81 * 10 ^ 24 * C.wJ * scal G ≤ 2 ^ 290 := by
    calc 81 * 10 ^ 24 * C.wJ * scal G ≤ 81 * 10 ^ 24 * 2 ^ 20 * 2 ^ 181 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hC.wJ) (scal_le h)
      _ ≤ 2 ^ 290 := by norm_num
  have aa := ha.mul ha
  have bb' := hb.mul hb
  have s1 := (((ha.mul hb).mul (aa.add bb')).mul ha).mul b1_Pk
  have s2 := (Pk.const (t := t) (e := 22) (c := 4000000) (by norm_num)).mul s1
  have s3 := (aa.mono (e' := 45) (d' := 2) (by norm_num) (by norm_num)).add (((Pk.const (t := t) (e := 3) (c := 6) (by norm_num)).mul bb').mono (e' := 45) (d' := 2) (by norm_num) (by norm_num))
  have s4 := ((aa.mul s3).mul hb).mul hR.r1
  have s5 := (s2.mono (e' := 135) (d' := 6) (by norm_num) (by norm_num)).add (s4.mono (e' := 135) (d' := 6) (by norm_num) (by norm_num))
  have l := Qk.smul (x := x) (y := y) ((Pk.const (t := t) c1).mul (s5.mul b4_Pk)) bb_Qk
  refine (l.mono (by norm_num) (by norm_num)).eq ?_
  unfold Fu Dual.Ftar
  push_cast
  rw [scal_cast]
  generalize 1 + t = w; generalize 1 + x = X; generalize 1 + y = Y; generalize 1 - a = b
  field_simp
  ring

/-- The checked inequality. The numbers `M n` are the same as in `PD3`. -/
theorem fin_sound (h : Env G x y t a ze th) {C : Con} (hC : C.Ok) {R : End} {r1 m1 m2 T ρ1 ρ2 : ℝ} (hR : EndOk t R r1 m1 m2 T) {rh1 rh2 : ℕ}
    (h1 : Pk t 23 1 rh1 (10 ^ 6 * (1 + t) * ρ1)) (h2 : Pk t 23 1 rh2 (10 ^ 6 * (1 + t) * ρ2)) (E : Bool) (c : ℕ) (hf : fin E C G R rh1 rh2 c = true) :
    ∃ M : ℕ → ℝ, (∀ n < 35, PD3 C (G.k / 1000) (a - th * (ze * (1 - a))) (ze * (1 - a)) a E n (R.P / 100) r1 m1 m2 ρ1 ρ2 (M n)) ∧
      hsum (a - th * (ze * (1 - a))) (th * (ze * (1 - a))) (ze * (1 - a)) (1 - a - ze * (1 - a)) M + 40 / 81 * (C.nu / 10 ^ 5 * (3 * (a * (1 - a))) ^ 5) ≤
        if E then Dual.Ftar a r1 * (C.wJ / 10 ^ 5) else
          T * (C.wJ / 10 ^ 5 + (4 + R.P / 100) * (C.mu0 / 10 ^ 5 * (a - th * (ze * (1 - a))) + C.mu1 / 10 ^ 5 * (th * (ze * (1 - a))))) - 1 / 10 ^ 5 := by
  have hM := fun (n : ℕ) (hn : n < 35) => Ms_sound h hC hR h1 h2 E c n hn
  have hFu : 0 < Fu G x y t := Fu_pos h
  choose! M hM1 hM2 using hM
  obtain ⟨e0, e1, e2, e3⟩ := u_sound h
  refine ⟨M, hM2, ?_⟩
  have hH := horner_sound e0 e1 e2 e3 hM1
  have hs : hsum (Su G x y t * (a - th * (ze * (1 - a)))) (Su G x y t * (th * (ze * (1 - a)))) (Su G x y t * (ze * (1 - a))) (Su G x y t * (1 - a - ze * (1 - a)))
      (fun n => K6 G x y t * M n) = Su G x y t ^ 4 * K6 G x y t *
        hsum (a - th * (ze * (1 - a))) (th * (ze * (1 - a))) (ze * (1 - a)) (1 - a - ze * (1 - a)) M := by
    unfold hsum
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun n hn => ?_
    have hd : ∀ n < 35, (tab.getD n (0, 0, 0, 0)).1 + (tab.getD n (0, 0, 0, 0)).2.1 + (tab.getD n (0, 0, 0, 0)).2.2.1 + (tab.getD n (0, 0, 0, 0)).2.2.2 = 4 := by decide +kernel
    have := hd n (List.mem_range.1 hn)
    rw [← this]; simp only [mul_pow, pow_add]; ring
  have hE := (edg_sound h hC).add ((Qk.sm (c := 81) (e := 7) (by norm_num) hH).mono (e' := 475) (d' := 10) (by norm_num) le_rfl)
  have hL : Qk x y t 476 10 (if E then lfE C G R else lfS C G R) (Fu G x y t * if E then Dual.Ftar a r1 * (C.wJ / 10 ^ 5) else
      T * (C.wJ / 10 ^ 5 + (4 + R.P / 100) * (C.mu0 / 10 ^ 5 * (a - th * (ze * (1 - a))) + C.mu1 / 10 ^ 5 * (th * (ze * (1 - a))))) - 1 / 10 ^ 5) := by
    cases E with
    | true => exact (lfE_sound h hC hR).mono (by norm_num) le_rfl
    | false => exact (lfS_sound h hC hR).mono (by norm_num) le_rfl
  have hF := (hL.add hE.neg).nn (by norm_num) (by norm_num) h.hx h.hy h.ht hf
  rw [hs] at hF
  have hK : (81 : ℕ) * (Su G x y t ^ 4 * K6 G x y t) = Fu G x y t := by
    unfold Fu K6 V5 Su
    generalize 1 + t = w; generalize 1 + x = X; generalize 1 + y = Y
    push_cast; ring
  generalize hsum (a - th * (ze * (1 - a))) (th * (ze * (1 - a))) (ze * (1 - a)) (1 - a - ze * (1 - a)) M = s0 at hF ⊢
  generalize 40 / 81 * (C.nu / 10 ^ 5 * (3 * (a * (1 - a))) ^ 5) = W at hF ⊢
  generalize (if E then Dual.Ftar a r1 * (C.wJ / 10 ^ 5) else
      T * (C.wJ / 10 ^ 5 + (4 + R.P / 100) * (C.mu0 / 10 ^ 5 * (a - th * (ze * (1 - a))) + C.mu1 / 10 ^ 5 * (th * (ze * (1 - a))))) - 1 / 10 ^ 5) = L at hF ⊢
  rw [← hK] at hF hFu
  generalize Su G x y t ^ 4 * K6 G x y t = F at hF hFu
  refine le_of_mul_le_mul_left (a := (81 : ℕ) * F) ?_ hFu
  linarith

end PowersFive.High
