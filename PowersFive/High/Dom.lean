import PowersFive.High.Pack

/-!
# The bound for one type, computed by the checker

`PD` is the condition `Dom` for one type and one piece, written with explicit numbers. `typ_sound`: the table `typ …` stands for a number `M` for which `PD` holds on all
three pieces.
-/

namespace PowersFive.High

open Powers.Band (P1)

attribute [local irreducible] Wm H H1 ml ng sb ps mx nn ln iz

/-- Four packed numbers, coefficients of `1, y, x, x y`. -/
def Fk (x y t : ℝ) (e d : ℕ) (X : T4) (r : ℝ) : Prop :=
  ∃ ra rb rc rd, Pk t e d X.a ra ∧ Pk t e d X.b rb ∧ Pk t e d X.c rc ∧ Pk t e d X.d rd ∧ ra + rb * y + x * (rc + rd * y) = r

variable {x y t : ℝ} {e d : ℕ}

theorem Fk.eq {X : T4} {r s : ℝ} (h : Fk x y t e d X r) (hr : r = s) : Fk x y t e d X s := hr ▸ h

theorem Fk.mono {X : T4} {r : ℝ} {e' : ℕ} (h : Fk x y t e d X r) (he : e ≤ e') : Fk x y t e' d X r := by
  obtain ⟨ra, rb, rc, rd, h1, h2, h3, h4, h5⟩ := h
  exact ⟨ra, rb, rc, rd, h1.mono he le_rfl, h2.mono he le_rfl, h3.mono he le_rfl, h4.mono he le_rfl, h5⟩

theorem Fk.toQ {X : T4} {r : ℝ} (h : Fk x y t e d X r) : Qk x y t (e + 2) d X.t r := by
  obtain ⟨ra, rb, rc, rd, h1, h2, h3, h4, rfl⟩ := h
  exact Qk.t4 h1 h2 h3 h4

theorem Fk.mx {X Y : T4} {r s : ℝ} (h : Fk x y t e d X r) (h' : Fk x y t e d Y s) (he : e ≤ 509) (hd : d ≤ 10) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ r', r ≤ r' ∧ s ≤ r' ∧ Fk x y t (e + 2) d (X.mx Y) r' := by
  obtain ⟨ra, rb, rc, rd, h1, h2, h3, h4, rfl⟩ := h
  obtain ⟨sa, sb, sc, sd, g1, g2, g3, g4, rfl⟩ := h'
  obtain ⟨a, a1, a2, a3⟩ := h1.mx g1 he hd ht
  obtain ⟨b, b1, b2, b3⟩ := h2.mx g2 he hd ht
  obtain ⟨c, c1, c2, c3⟩ := h3.mx g3 he hd ht
  obtain ⟨d, d1, d2, d3⟩ := h4.mx g4 he hd ht
  have hxy := mul_nonneg hx hy
  refine ⟨_, ?_, ?_, a, b, c, d, a3, b3, c3, d3, rfl⟩
  · nlinarith [mul_le_mul_of_nonneg_right b1 hy, mul_le_mul_of_nonneg_left c1 hx, mul_le_mul_of_nonneg_left d1 hxy]
  · nlinarith [mul_le_mul_of_nonneg_right b2 hy, mul_le_mul_of_nonneg_left c2 hx, mul_le_mul_of_nonneg_left d2 hxy]

/-! ## One piece -/

/-- The bound `M` for one type and one piece, with multipliers. `ga` is `γ` for the types in `A`, else `0`. -/
def PD (kap X Z a ga : ℝ) (fA fN : Bool) (co al be rh lo hi mu0 mu1 l0 l1 l2 l3 M : ℝ) : Prop :=
  ∃ x x' y z0 z1 z2 z3 : ℝ, 0 ≤ x ∧ 0 ≤ x' ∧ 0 ≤ y ∧ 0 ≤ z0 ∧ 0 ≤ z1 ∧ 0 ≤ z2 ∧ 0 ≤ z3 ∧
    ((fA = false ∧ fN = false) → co * al + rh * mu0 + l0 ≤ x - x' + y * kap + z0) ∧ (fA = false → co * al + rh * mu1 + l1 ≤ x - x' + y * kap + z1) ∧
    (fN = false → co * al + l2 - ga ≤ x - x' + y + z2) ∧ co * al + l3 - ga ≤ x - x' + y + z3 ∧
    co * be + ga * (1 - a) + x * hi - x' * lo + y * (kap * X + Z) + z0 * X + z1 * (a - X) + z2 * Z + z3 * (1 - a - Z) ≤ M

theorem PD.mono {kap X Z a ga : ℝ} {fA fN : Bool} {co al be rh lo hi mu0 mu1 l0 l1 l2 l3 M M' : ℝ} (h : PD kap X Z a ga fA fN co al be rh lo hi mu0 mu1 l0 l1 l2 l3 M)
    (hM : M ≤ M') : PD kap X Z a ga fA fN co al be rh lo hi mu0 mu1 l0 l1 l2 l3 M' := by
  obtain ⟨x, x', y, z0, z1, z2, z3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨x, x', y, z0, z1, z2, z3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12.trans hM⟩

/-- The conditions are linear in slope, intercept and `M`. -/
theorem PD.comb {kap X Z a ga : ℝ} {fA fN : Bool} {co al be rh al' be' rh' lo hi mu0 mu1 l0 l1 l2 l3 M M' v : ℝ}
    (h : PD kap X Z a ga fA fN co al be rh lo hi mu0 mu1 l0 l1 l2 l3 M) (h' : PD kap X Z a ga fA fN co al' be' rh' lo hi mu0 mu1 l0 l1 l2 l3 M')
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    PD kap X Z a ga fA fN co ((1 - v) * al + v * al') ((1 - v) * be + v * be') ((1 - v) * rh + v * rh') lo hi mu0 mu1 l0 l1 l2 l3 ((1 - v) * M + v * M') := by
  obtain ⟨x, x', y, z0, z1, z2, z3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  obtain ⟨s, s', w, u0, u1, u2, u3, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := h'
  have hv : 0 ≤ 1 - v := by linarith
  refine ⟨(1 - v) * x + v * s, (1 - v) * x' + v * s', (1 - v) * y + v * w, (1 - v) * z0 + v * u0, (1 - v) * z1 + v * u1, (1 - v) * z2 + v * u2, (1 - v) * z3 + v * u3,
    by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, fun h => ?_, fun h => ?_, fun h => ?_, ?_, ?_⟩
  · linear_combination (1 - v) * h8 h + v * g8 h
  · linear_combination (1 - v) * h9 h + v * g9 h
  · linear_combination (1 - v) * h10 h + v * g10 h
  · linear_combination (1 - v) * h11 + v * g11
  · linear_combination (1 - v) * h12 + v * g12

/-! ## The surroundings -/

/-- What the numbers in `G` stand for. -/
structure Env (G : Geo) (x y t a ze th : ℝ) : Prop where
  ht : 0 ≤ t
  hx : 0 ≤ x
  hy : 0 ≤ y
  k0 : 0 < G.k
  k1 : G.k ≤ 1000
  q0 : 0 < G.q
  q1 : G.q ≤ 1000
  hD : G.D = 2000 * G.k * G.q
  ha : Pk t 21 1 G.a (10 ^ 6 * (1 + t) * a)
  hb : Pk t 21 1 G.b (10 ^ 6 * (1 + t) * (1 - a))
  hq : G.q0 = G.k * 2 ^ 20
  a1 : G.q1.a ≤ 2 ^ 31
  b1 : G.q1.b ≤ 2 ^ 31
  c1 : G.q1.c ≤ 2 ^ 31
  d1 : G.q1.d ≤ 2 ^ 31
  a2 : G.q2.a ≤ 2 ^ 31
  c2 : G.q2.c ≤ 2 ^ 31
  b2 : G.q2.b = G.q2.a
  d2 : G.q2.d = G.q2.c
  v1 : (G.q1.a : ℝ) + G.q1.b * y + x * (G.q1.c + G.q1.d * y) = G.k * 2 ^ 20 * ((1 + x) * (1 + y) * (ze * th))
  v2 : (G.q2.a : ℝ) + G.q2.a * y + x * (G.q2.c + G.q2.c * y) = G.k * 2 ^ 20 * ((1 + x) * (1 + y) * ze)

variable {G : Geo} {a ze th : ℝ}

theorem Env.D_le (h : Env G x y t a ze th) : G.D ≤ 2 ^ 31 := by
  rw [h.hD]
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 2000 h.k1) h.q1
  omega

theorem Env.q_le (h : Env G x y t a ze th) : G.q0 ≤ 2 ^ 30 := by
  rw [h.hq]
  have := h.k1
  omega

theorem Env.kq_le (h : Env G x y t a ze th) : G.k * G.q ≤ 2 ^ 20 := by
  have := Nat.mul_le_mul h.k1 h.q1
  omega

theorem tab4_sound (h : Env G x y t a ze th) {A C E : ℕ} {rA rC rE : ℝ} (hA : Pk t 195 6 A rA) (hC : Pk t 195 6 C rC) (hE : Pk t 195 6 E rE) :
    Fk x y t 228 6 (tab4 G A C E) (G.k * 2 ^ 20 * ((1 + x) * (1 + y)) * (rA + ze * th * rC + ze * rE)) := by
  have h0 := (hA.mul (Pk.const (t := t) h.q_le)).mono (e' := 227) (d' := 6) (by norm_num) (by norm_num)
  have c (n : ℕ) (hn : n ≤ 2 ^ 31) := (hC.mul (Pk.const (t := t) hn)).mono (e' := 226) (d' := 6) (by norm_num) (by norm_num)
  have e (n : ℕ) (hn : n ≤ 2 ^ 31) := (hE.mul (Pk.const (t := t) hn)).mono (e' := 226) (d' := 6) (by norm_num) (by norm_num)
  refine ⟨_, _, _, _, h0.add ((c _ h.a1).add (e _ h.a2)), h0.add ((c _ h.b1).add (e _ h.a2)), h0.add ((c _ h.c1).add (e _ h.c2)), h0.add ((c _ h.d1).add (e _ h.c2)), ?_⟩
  have hq : (G.q0 : ℝ) = G.k * 2 ^ 20 := by rw [h.hq]; push_cast; ring
  rw [hq]
  linear_combination rC * h.v1 + rE * h.v2

theorem zed_false (D s g xs y : ℕ) : zed false D s g xs y = 0 := by unfold zed; rw [ite_eq_right Bool.false_ne_true]
theorem zed_true (D s g xs y : ℕ) : zed true D s g xs y = ps (sb (ml D g) (Nat.add xs (ml s y))) := by unfold zed; rw [ite_eq_left rfl]

theorem zed_sound (ht : 0 ≤ t) {fr : Bool} {D s g xs y' : ℕ} {rg rx ry : ℝ} (hD : D ≤ 2 ^ 31) (hs : s ≤ 2 ^ 10) (hg : Pk t 136 5 g rg) (hx : Pk t 169 5 xs rx)
    (hy : Pk t 158 5 y' ry) : ∃ r, 0 ≤ r ∧ (fr = true → D * rg ≤ rx + s * ry + r) ∧ Pk t 171 5 (zed fr D s g xs y') r := by
  cases fr with
  | false =>
    refine ⟨0, le_rfl, fun h => absurd h (by simp), ?_⟩
    rw [zed_false]; exact Pk.zero
  | true =>
    rw [zed_true]
    have h1 := ((Pk.const (t := t) hD).mul hg).mono (e' := 170) (d' := 5) (by norm_num) (by norm_num)
    have h2 := hx.add (((Pk.const (t := t) hs).mul hy).mono (e' := 169) (d' := 5) (by norm_num) (by norm_num))
    obtain ⟨r, h3, h4, h5⟩ := (h1.sub h2).ps (by norm_num) (by norm_num) ht
    exact ⟨r, h3, fun _ => by linarith, h5⟩

theorem cand_sound (h : Env G x y t a ze th) {g0 g1 g2 g3 : ℕ} {r0 r1 r2 r3 : ℝ} (h0 : Pk t 136 5 g0 r0) (h1 : Pk t 136 5 g1 r1) (h2 : Pk t 136 5 g2 r2)
    (h3 : Pk t 136 5 g3 r3) (c : ℕ) : ∃ rx ry, Pk t 168 5 (cand G.k G.q g0 g1 g2 g3 c).1 rx ∧ Pk t 157 5 (cand G.k G.q g0 g1 g2 g3 c).2 ry := by
  have k1 := h.k1
  have q1 := h.q1
  have kq := h.kq_le
  have m1 (n : ℕ) (hn : n ≤ 2 ^ 20) {g : ℕ} {r : ℝ} (hg : Pk t 136 5 g r) : ∃ r', Pk t 157 5 (ml n g) r' :=
    ⟨_, ((Pk.const (t := t) hn).mul hg).mono (by norm_num) (by norm_num)⟩
  have hkq : 1000 * G.k * G.q ≤ 2 ^ 30 := by rw [mul_assoc]; omega
  have m2 {g : ℕ} {r : ℝ} (hg : Pk t 136 5 g r) : ∃ r', Pk t 168 5 (ml (1000 * G.k * G.q) g) r' :=
    ⟨_, ((Pk.const (t := t) hkq).mul hg).mono (by norm_num) (by norm_num)⟩
  have m3 {g g' : ℕ} {r r' : ℝ} (hg : Pk t 136 5 g r) (hg' : Pk t 136 5 g' r') :
      (∃ s, Pk t 168 5 (sb (ml (1000 * G.k * G.q) g) (ml (1000000 * G.k) (sb g g'))) s) ∧ ∃ s, Pk t 157 5 (ml (1000 * G.k) (sb g g')) s := by
    have e1 := hg.sub hg'
    have hk : 1000000 * G.k ≤ 2 ^ 30 := by omega
    have hk' : 1000 * G.k ≤ 2 ^ 20 := by omega
    exact ⟨⟨_, (((Pk.const (t := t) hkq).mul hg).mono (e' := 167) (d' := 5) (by norm_num) (by norm_num)).sub
      (((Pk.const (t := t) hk).mul e1).mono (e' := 167) (d' := 5) (by norm_num) (by norm_num))⟩, _, ((Pk.const (t := t) hk').mul e1).mono (by norm_num) (by norm_num)⟩
  have z {e d : ℕ} : ∃ r, Pk t e d 0 r := ⟨0, Pk.zero⟩
  suffices H : (∃ rx, Pk t 168 5 (cand G.k G.q g0 g1 g2 g3 c).1 rx) ∧ ∃ ry, Pk t 157 5 (cand G.k G.q g0 g1 g2 g3 c).2 ry by
    obtain ⟨⟨rx, h1⟩, ry, h2⟩ := H; exact ⟨rx, ry, h1, h2⟩
  unfold cand
  split
  · exact ⟨z, z⟩
  · exact ⟨z, m1 _ (by omega) h0⟩
  · exact ⟨z, m1 _ (by omega) h1⟩
  · exact ⟨z, m1 _ kq h2⟩
  · exact ⟨z, m1 _ kq h3⟩
  · exact ⟨m2 h0, z⟩
  · exact ⟨m2 h1, z⟩
  · exact ⟨m2 h2, z⟩
  · exact ⟨m2 h3, z⟩
  · exact m3 h2 h0
  · exact m3 h3 h0
  · exact m3 h2 h1
  · exact m3 h3 h1

/-- The unit of the slopes. -/
noncomputable def V5 (G : Geo) (t : ℝ) : ℝ := G.D * (10 ^ 35 * (1 + t) ^ 5)
/-- The unit of the bounds. -/
noncomputable def K6 (G : Geo) (x y t : ℝ) : ℝ := V5 G t * (10 ^ 6 * (1 + t)) * (G.k * 2 ^ 20 * ((1 + x) * (1 + y)))

theorem Env.V5_pos (h : Env G x y t a ze th) : 0 < V5 G t := by
  have h1 : 0 < G.D := by rw [h.hD]; have := h.k0; have := h.q0; positivity
  have h2 : (0 : ℝ) < G.D := by exact_mod_cast h1
  have := h.ht
  unfold V5; positivity

theorem Env.K6_pos (h : Env G x y t a ze th) : 0 < K6 G x y t := by
  have h1 := h.V5_pos
  have h2 : (0 : ℝ) < G.k := by exact_mod_cast h.k0
  have := h.ht; have := h.hx; have := h.hy
  unfold K6; positivity

/-- The bound of one type on one piece. -/
theorem piece_sound (h : Env G x y t a ze th) {fA fN : Bool} {cb hi lo g0 g1 g2 g3 : ℕ} {ga co al be rh rhi rlo mu0 mu1 l0 l1 l2 l3 : ℝ} (c : ℕ)
    (hcb : Pk t 185 6 cb (V5 G t * (10 ^ 6 * (1 + t)) * (co * be + ga * (1 - a)))) (hhi : Pk t 21 1 hi (10 ^ 6 * (1 + t) * rhi))
    (hlo : Pk t 21 1 lo (10 ^ 6 * (1 + t) * rlo)) (h0 : Pk t 136 5 g0 (10 ^ 35 * (1 + t) ^ 5 * (co * al + rh * mu0 + l0)))
    (h1 : Pk t 136 5 g1 (10 ^ 35 * (1 + t) ^ 5 * (co * al + rh * mu1 + l1))) (h2 : Pk t 136 5 g2 (10 ^ 35 * (1 + t) ^ 5 * (co * al + l2 - ga)))
    (h3 : Pk t 136 5 g3 (10 ^ 35 * (1 + t) ^ 5 * (co * al + l3 - ga))) :
    ∃ M, Fk x y t 228 6 (piece G fA fN cb hi lo g0 g1 g2 g3 c) (K6 G x y t * M) ∧
      PD (G.k / 1000) (a - th * (ze * (1 - a))) (ze * (1 - a)) a ga fA fN co al be rh rlo rhi mu0 mu1 l0 l1 l2 l3 M := by
  obtain ⟨u1, u2, hu1, hu2⟩ := cand_sound h h0 h1 h2 h3 (c / 16)
  obtain ⟨w1, w2, hw1, hw2⟩ := cand_sound h h0 h1 h2 h3 (c % 16)
  have ht := h.ht
  have hxs := hu1.add hw1
  obtain ⟨ry, ry0, -, hry⟩ := (hu2.add hw2).ps (by norm_num) (by norm_num) ht
  unfold piece piece2
  set xs := Nat.add (cand G.k G.q g0 g1 g2 g3 (c / 16)).1 (cand G.k G.q g0 g1 g2 g3 (c % 16)).1
  set y' := High.ps (Nat.add (cand G.k G.q g0 g1 g2 g3 (c / 16)).2 (cand G.k G.q g0 g1 g2 g3 (c % 16)).2)
  have k10 : G.k ≤ 2 ^ 10 := h.k1.trans (by norm_num)
  have t10 : 1000 ≤ 2 ^ 10 := by norm_num
  obtain ⟨z0, z00, e0, p0⟩ := zed_sound (fr := !fA && !fN) ht h.D_le k10 h0 hxs hry
  obtain ⟨z1, z10, e1, p1⟩ := zed_sound (fr := !fA) ht h.D_le k10 h1 hxs hry
  obtain ⟨z2, z20, e2, p2⟩ := zed_sound (fr := !fN) ht h.D_le t10 h2 hxs hry
  obtain ⟨z3, z30, e3, p3⟩ := zed_sound (fr := true) ht h.D_le t10 h3 hxs hry
  obtain ⟨xp, xm, xp0, xm0, hx, pp, pm⟩ := hxs.split (by norm_num) (by norm_num) ht
  have ky := ((Pk.const (t := t) k10).mul hry).mono (e' := 171) (d' := 5) (by norm_num) (by norm_num)
  have ty := ((Pk.const (t := t) t10).mul hry).mono (e' := 171) (d' := 5) (by norm_num) (by norm_num)
  have hA := ((hcb.mono (e' := 193) (d' := 6) (by norm_num) (by norm_num)).add (((pp.mul hhi).sub (pm.mul hlo)).mono (e' := 193) (d' := 6) (by norm_num) (by norm_num))).add
    ((((ky.add p0).mul h.ha).mono (e' := 193) (d' := 6) (by norm_num) (by norm_num)).add ((p3.mul h.hb).mono (e' := 193) (d' := 6) (by norm_num) (by norm_num)))
  have hC := (((p1.mono (e' := 172) (d' := 5) (by norm_num) le_rfl).sub (p0.add ky)).mul h.hb).mono (e' := 195) (d' := 6) (by norm_num) (by norm_num)
  have hE := (((ty.add p2).sub (p3.mono (e' := 172) (d' := 5) (by norm_num) le_rfl)).mul h.hb).mono (e' := 195) (d' := 6) (by norm_num) (by norm_num)
  have hV := h.V5_pos
  have hF := tab4_sound h hA hC hE
  have hk : (0 : ℝ) < G.k := by exact_mod_cast h.k0
  refine ⟨_, hF.eq ?_, xp / V5 G t, xm / V5 G t, ry * 1000 / V5 G t, z0 / V5 G t, z1 / V5 G t, z2 / V5 G t, z3 / V5 G t, by positivity, by positivity, by positivity,
    by positivity, by positivity, by positivity, by positivity, fun hf => ?_, fun hf => ?_, fun hf => ?_, ?_, le_of_eq rfl⟩
  · unfold K6
    field_simp
    ring
  · have := e0 (by simp [hf.1, hf.2])
    rw [← mul_le_mul_iff_of_pos_left hV]
    have e : V5 G t * (xp / V5 G t - xm / V5 G t + ry * 1000 / V5 G t * (G.k / 1000) + z0 / V5 G t) = xp - xm + G.k * ry + z0 := by field_simp
    rw [e]; unfold V5; rw [hx] at this; linarith
  · have := e1 (by simp [hf])
    rw [← mul_le_mul_iff_of_pos_left hV]
    have e : V5 G t * (xp / V5 G t - xm / V5 G t + ry * 1000 / V5 G t * (G.k / 1000) + z1 / V5 G t) = xp - xm + G.k * ry + z1 := by field_simp
    rw [e]; unfold V5; rw [hx] at this; linarith
  · have := e2 (by simp [hf])
    rw [← mul_le_mul_iff_of_pos_left hV]
    have e : V5 G t * (xp / V5 G t - xm / V5 G t + ry * 1000 / V5 G t + z2 / V5 G t) = xp - xm + (1000 : ℕ) * ry + z2 := by field_simp; push_cast; ring
    rw [e]; unfold V5; rw [hx] at this; linarith
  · have := e3 rfl
    rw [← mul_le_mul_iff_of_pos_left hV]
    have e : V5 G t * (xp / V5 G t - xm / V5 G t + ry * 1000 / V5 G t + z3 / V5 G t) = xp - xm + (1000 : ℕ) * ry + z3 := by field_simp; push_cast; ring
    rw [e]; unfold V5; rw [hx] at this; linarith

end PowersFive.High
