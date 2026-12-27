import PowersFive.Low.Pow
import PowersFive.Low.Tgt
import PowersFive.Dual.Sound

/-!
# From leaves to a cell

A cell is a box in `(p, a)` with one slope, or with two slopes and a threshold `d₀`. The box in `(p, a, ze, th)` is divided by a binary tree `Tr`; every end of the tree is
an accepted leaf, or a box without admissible points.

**What a consumer has to supply** for one box: the tree and the target `Tg` (written by `gen5/low_cell.py`), and `Tr.ok … = true` by `decide +kernel`. Then

* `Tr.ok_cert`: a certificate of type S at every point of the box, with `K = 1024` and the slack `σ₀` (`E.u = true`) or `σ₀ (p - 1)` (`E.u = false`);
* `cell_one`, `cell_two`: `CertOne`, `CertTwo` for the cell, so `RangeOn` by `special`.

Units: `1000 q`, `1000 a`, `1024 ze`, `2048 th`, `1000 k`, `1000 d₀`. The boxes are half open in `q` and `a`.
-/

namespace PowersFive.Low

open Finset Powers PowersFive.Dual Leaf

/-- The slope `k`, the half plane `kc x + y ≤ kc a + (1 - kc) d1`, the condition `d0 ≤ a - X`, and `u`: the slack does not depend on `p`. -/
structure Env where
  (k kc d1 d0 : Nat)
  (u : Bool)

/-- The tree. -/
inductive Tr
  | lf (L : Leaf) (D : PD)
  | no
  | sa (m : Nat) (l r : Tr)
  | sz (m : Nat) (l r : Tr)
  | st (m : Nat) (l r : Tr)
  | sq (m : Nat) (g h : Tg) (l r : Tr)

/-- No admissible point: `X < 0`, or `k th > 1`, or `a - X < d0`, or outside of the half plane. -/
def noB (E : Env) (a0 a1 z0 z1 t0 t1 : ℕ) : Bool :=
  Nat.ble a1 1000 &&
    (Nat.blt (a1 * 2097152) ((1000 - a1) * z0 * t0) || Nat.blt 2048000 (t0 * E.k) || Nat.blt ((1000 - a0) * z1 * t1) (E.d0 * 2097152) ||
      (Nat.ble E.kc 1000 && Nat.blt ((1000 - E.kc) * E.d1 * 2097152) ((1000 - a1) * z0 * (2048000 - E.kc * t1))))

/-- The data of the leaf fit the box. -/
def fitB (E : Env) (T0 T1 q0 q1 a0 a1 z0 z1 t0 t1 : ℕ) (L : Leaf) (D : PD) : Bool :=
  Nat.beq L.k E.k && Nat.beq L.kc E.kc && Nat.beq L.d1 E.d1 && Nat.beq L.a0 a0 && Nat.beq L.a1 a1 && Nat.beq L.z0 z0 && Nat.beq L.z1 z1 && Nat.beq L.t0 t0 && Nat.beq L.t1 t1 &&
    Nat.beq D.q0 q0 && Nat.beq D.q1 q1 && Nat.ble L.kc 1000 && Nat.ble q1 1000 && Nat.ble L.T.a T0 && Nat.ble L.T.b T1 && Nat.ble L.T.c T0 && Nat.ble L.T.d T1 &&
    Nat.ble (1000 * L.TT.a) (T0 * (5000 + q0)) && Nat.ble (1000 * L.TT.b) (T1 * (5000 + q1)) && Nat.ble (1000 * L.TT.c) (T0 * (5000 + q0)) &&
    Nat.ble (1000 * L.TT.d) (T1 * (5000 + q1)) && Nat.blt 0 L.sg' && (Nat.blt 0 L.sg || (!E.u && Nat.beq q0 0))

/-- The check of a tree. -/
noncomputable def Tr.ok (E : Env) : Tr → (T0 T1 q0 q1 a0 a1 z0 z1 t0 t1 : ℕ) → Bool
  | .lf L D, T0, T1, q0, q1, a0, a1, z0, z1, t0, t1 => fitB E T0 T1 q0 q1 a0 a1 z0 z1 t0 t1 L D && pchk L D && chk L
  | .no, _, _, _, _, a0, a1, z0, z1, t0, t1 => noB E a0 a1 z0 z1 t0 t1
  | .sa m l r, T0, T1, q0, q1, a0, a1, z0, z1, t0, t1 => l.ok E T0 T1 q0 q1 a0 m z0 z1 t0 t1 && r.ok E T0 T1 q0 q1 m a1 z0 z1 t0 t1
  | .sz m l r, T0, T1, q0, q1, a0, a1, z0, z1, t0, t1 => l.ok E T0 T1 q0 q1 a0 a1 z0 m t0 t1 && r.ok E T0 T1 q0 q1 a0 a1 m z1 t0 t1
  | .st m l r, T0, T1, q0, q1, a0, a1, z0, z1, t0, t1 => l.ok E T0 T1 q0 q1 a0 a1 z0 z1 t0 m && r.ok E T0 T1 q0 q1 a0 a1 z0 z1 m t1
  | .sq m g h l r, _, _, q0, q1, a0, a1, z0, z1, t0, t1 =>
    tgB q0 m g && tgB m q1 h && l.ok E g.T0 g.T1 q0 m a0 a1 z0 z1 t0 t1 && r.ok E h.T0 h.T1 m q1 a0 a1 z0 z1 t0 t1

/-- The slack of one leaf. -/
noncomputable def sig : ℝ := 1 / (81000000 * un ^ 2)

/-- The slack at the exponent `p`. -/
noncomputable def Env.sl (E : Env) (p : ℝ) : ℝ := if E.u then sig else sig * (p - 1)

theorem sig_pos : 0 < sig := by have := un_pos; unfold sig; positivity

/-- The target for one interval of exponents. -/
def TOk (T0 T1 q0 q1 : ℕ) : Prop := T1 ≤ T0 ∧ ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → mix T0 T1 θ / (81 * un) ≤ 24 * Powers.lam 5 (1 + mix q0 q1 θ / 1000)

theorem tok {q0 q1 : ℕ} {g : Tg} (h : tgB q0 q1 g = true) : TOk g.T0 g.T1 q0 q1 := ⟨(tg_ok h le_rfl zero_le_one).1, fun _ h0 h1 => (tg_ok h h0 h1).2⟩

/-- Parameters for a closed interval. -/
theorem ex_mix {x y : ℕ} {v : ℝ} (h0 : (x : ℝ) ≤ v) (h1 : v ≤ y) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ v = mix x y t := by
  rcases (h0.trans h1).eq_or_lt with h | h
  · exact ⟨0, le_rfl, zero_le_one, by unfold mix; linarith⟩
  · have hd : (0 : ℝ) < y - x := sub_pos.2 h
    exact ⟨(v - x) / (y - x), div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith), by unfold mix; field_simp; ring⟩

/-- Parameters for a half open interval. -/
theorem ex_mix' {x y : ℕ} {v : ℝ} (h0 : (x : ℝ) ≤ v) (h1 : v < y) : ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ v = mix x y t := by
  have hd : (0 : ℝ) < y - x := by linarith
  exact ⟨(v - x) / (y - x), div_nonneg (by linarith) hd.le, (div_lt_one hd).2 (by linarith), by unfold mix; field_simp; ring⟩

/-- The point `(p, a, X, Z)` lies in the box and is admissible. -/
structure InBx (E : Env) (q0 q1 a0 a1 z0 z1 t0 t1 : ℕ) (p a ze th X Z : ℝ) : Prop where
  iq0 : (q0 : ℝ) ≤ 1000 * (p - 1)
  iq1 : 1000 * (p - 1) < q1
  ia0 : (a0 : ℝ) ≤ 1000 * a
  ia1 : 1000 * a < a1
  iz0 : (z0 : ℝ) ≤ 1024 * ze
  iz1 : 1024 * ze ≤ z1
  it0 : (t0 : ℝ) ≤ 2048 * th
  it1 : 2048 * th ≤ t1
  ze0 : 0 ≤ ze
  ze1 : ze ≤ 1
  th1 : 1 ≤ th
  thk : th * (E.k / 1000) ≤ 1
  eZ : Z = ze * (1 - a)
  eX : X = a - th * Z
  X0 : 0 ≤ X
  d0 : (E.d0 : ℝ) / 1000 ≤ a - X
  cap : (E.kc : ℝ) / 1000 * X + Z ≤ E.kc / 1000 * a + (1 - E.kc / 1000) * (E.d1 / 1000)

variable {E : Env} {q0 q1 a0 a1 z0 z1 t0 t1 T0 T1 : ℕ} {p a ze th X Z : ℝ}

theorem noB_ok (h : noB E a0 a1 z0 z1 t0 t1 = true) (hb : InBx E q0 q1 a0 a1 z0 z1 t0 t1 p a ze th X Z) : False := by
  simp only [noB, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨h1, h⟩ := h
  replace h1 : a1 ≤ 1000 := Nat.le_of_ble_eq_true h1
  have h1' : (a1 : ℝ) ≤ 1000 := by exact_mod_cast h1
  have b1 : (1000 : ℝ) - a1 ≤ 1000 * (1 - a) := by linarith [hb.ia1]
  have b0 : 0 ≤ (1000 : ℝ) - a1 := by linarith
  have a00 : a0 ≤ 1000 := by
    have : (a0 : ℝ) ≤ 1000 := by linarith [hb.ia0, hb.ia1]
    exact_mod_cast this
  have aX : a - X = th * (ze * (1 - a)) := by rw [hb.eX, hb.eZ]; ring
  have hth : (0 : ℝ) ≤ th := by linarith [hb.th1]
  rcases h with ((h | h) | h) | h
  · have h2 := (Nat.cast_lt (α := ℝ)).2 (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h))
    push_cast [Nat.cast_sub h1] at h2
    have e1 : ((1000 : ℝ) - a1) * z0 ≤ 1000 * (1 - a) * (1024 * ze) := mul_le_mul b1 hb.iz0 (Nat.cast_nonneg _) (by linarith)
    have e2 := mul_le_mul e1 hb.it0 (Nat.cast_nonneg _) (mul_nonneg (by linarith) (by linarith [hb.ze0]))
    have := hb.X0
    have := hb.ia1
    linarith
  · have h2 := (Nat.cast_lt (α := ℝ)).2 (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h))
    push_cast at h2
    have e1 := mul_le_mul_of_nonneg_right hb.it0 (Nat.cast_nonneg (α := ℝ) E.k)
    have := hb.thk
    linarith
  · have h2 := (Nat.cast_lt (α := ℝ)).2 (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h))
    push_cast [Nat.cast_sub a00] at h2
    have e1 : 1000 * (1 - a) * (1024 * ze) ≤ ((1000 : ℝ) - a0) * z1 := mul_le_mul (by linarith [hb.ia0]) hb.iz1 (by linarith [hb.ze0]) (by linarith [hb.ia0, hb.ia1])
    have e2 := mul_le_mul e1 hb.it1 (by linarith) (mul_nonneg (by linarith [hb.ia0, hb.ia1]) (Nat.cast_nonneg _))
    have := hb.d0
    linarith
  · have k1 : E.kc ≤ 1000 := Nat.le_of_ble_eq_true h.1
    have h2 := (Nat.cast_lt (α := ℝ)).2 (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h.2))
    have hp : 0 < 2048000 - E.kc * t1 := by
      rcases Nat.eq_zero_or_pos (2048000 - E.kc * t1) with h0 | h0
      · rw [h0, Nat.mul_zero, Nat.cast_zero] at h2; exact absurd h2 (not_lt.2 (Nat.cast_nonneg _))
      · exact h0
    push_cast [Nat.cast_sub h1, Nat.cast_sub k1, Nat.cast_sub (Nat.lt_of_sub_pos hp).le] at h2
    have hp' : (0 : ℝ) < 2048000 - E.kc * t1 := by
      have := (Nat.cast_lt (α := ℝ)).2 hp; push_cast [Nat.cast_sub (Nat.lt_of_sub_pos hp).le] at this; exact this
    have e1 : ((1000 : ℝ) - a1) * z0 ≤ 1000 * (1 - a) * (1024 * ze) := mul_le_mul b1 hb.iz0 (Nat.cast_nonneg _) (by linarith)
    have e2 := mul_le_mul_of_nonneg_left hb.it1 (Nat.cast_nonneg (α := ℝ) E.kc)
    have e3 : ((1000 : ℝ) - a1) * z0 * (2048000 - E.kc * t1) ≤ 1000 * (1 - a) * (1024 * ze) * (2048000 - E.kc * (2048 * th)) :=
      mul_le_mul e1 (by linarith) hp'.le (mul_nonneg (by linarith) (by linarith [hb.ze0]))
    have c := hb.cap
    rw [hb.eX, hb.eZ] at c
    linarith

theorem lf_ok {L : Leaf} {D : PD} (h1 : fitB E T0 T1 q0 q1 a0 a1 z0 z1 t0 t1 L D = true) (h2 : pchk L D = true) (h3 : chk L = true) (hT : TOk T0 T1 q0 q1)
    (hb : InBx E q0 q1 a0 a1 z0 z1 t0 t1 p a ze th X Z) {H : List (ℝ × ℝ)}
    (hcap : ∀ τ ∈ tys, ∀ c, Point a (E.k / 1000) X Z H τ c → E.kc / 1000 * (c 0 + c 1) + c 2 + c 3 ≤ E.kc / 1000 * a + (1 - E.kc / 1000) * (E.d1 / 1000)) :
    CertS 1024 (E.sl p) p a (E.k / 1000) X Z H := by
  simp only [fitB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩, e9⟩, e10⟩, e11⟩, l1⟩, l2⟩, l3⟩, l4⟩, l5⟩, l6⟩, l7⟩, l8⟩, l9⟩, l10⟩, l11⟩, l12⟩ := h1
  replace e1 := Nat.eq_of_beq_eq_true e1
  replace e2 := Nat.eq_of_beq_eq_true e2
  replace e3 := Nat.eq_of_beq_eq_true e3
  replace e4 := Nat.eq_of_beq_eq_true e4
  replace e5 := Nat.eq_of_beq_eq_true e5
  replace e6 := Nat.eq_of_beq_eq_true e6
  replace e7 := Nat.eq_of_beq_eq_true e7
  replace e8 := Nat.eq_of_beq_eq_true e8
  replace e9 := Nat.eq_of_beq_eq_true e9
  replace e10 := Nat.eq_of_beq_eq_true e10
  replace e11 := Nat.eq_of_beq_eq_true e11
  replace l1 : L.kc ≤ 1000 := Nat.le_of_ble_eq_true l1
  replace l2 : q1 ≤ 1000 := Nat.le_of_ble_eq_true l2
  obtain ⟨θ, hθ, hθ1, hq⟩ := ex_mix' hb.iq0 hb.iq1
  obtain ⟨α, hα, hα1, ha⟩ := ex_mix' hb.ia0 hb.ia1
  obtain ⟨ζ, hζ, hζ1, hz⟩ := ex_mix hb.iz0 hb.iz1
  obtain ⟨τ', hτ, hτ1, ht⟩ := ex_mix hb.it0 hb.it1
  have hu := un_pos
  have hBox : L.Box := (Leaf.core h3).1
  have hp : p = 1 + mix q0 q1 θ / 1000 := by rw [← hq]; ring
  have hp1 : 1 ≤ p := by rw [hp]; have := mix_nonneg (x := q0) (y := q1) hθ hθ1.le; linarith
  have ha' : a = mix L.a0 L.a1 α / 1000 := by rw [e4, e5, ← ha]; ring
  have hze : ze = mix L.z0 L.z1 ζ / 1024 := by rw [e6, e7, ← hz]; ring
  have hth : th = mix L.t0 L.t1 τ' / 2048 := by rw [e8, e9, ← ht]; ring
  have hk : (E.k : ℝ) / 1000 = L.k / 1000 := by rw [e1]
  have a1' : (a1 : ℝ) ≤ 1000 := by have := hBox.a'; rw [e5] at this; exact_mod_cast this
  have b0 : 0 ≤ 1 - a := by linarith [hb.ia1]
  have hZ : 0 ≤ Z := by rw [hb.eZ]; exact mul_nonneg hb.ze0 b0
  have hZb : Z ≤ 1 - a := by rw [hb.eZ]; have := mul_le_mul_of_nonneg_right hb.ze1 b0; linarith
  have hXa : X ≤ a := by rw [hb.eX]; have := mul_nonneg (show 0 ≤ th by linarith [hb.th1]) hZ; linarith
  obtain ⟨hTT, hT⟩ := hT
  have cst : ∀ {x y : ℕ}, Nat.ble x y = true → (x : ℝ) ≤ y := fun h => Nat.cast_le.2 (Nat.le_of_ble_eq_true h)
  have s0 := sub_nonneg.2 hα1.le
  have o0 := sub_nonneg.2 hθ1.le
  have int_le : ∀ (Q : Quad) {x y : ℝ}, (Q.a : ℝ) ≤ x → (Q.b : ℝ) ≤ y → (Q.c : ℝ) ≤ x → (Q.d : ℝ) ≤ y → Q.int θ α ≤ (1 - θ) * x + θ * y := by
    intro Q x y ha hb hc hd
    have k1 := mul_le_mul_of_nonneg_left ha (mul_nonneg o0 s0)
    have k2 := mul_le_mul_of_nonneg_left hb (mul_nonneg hθ s0)
    have k3 := mul_le_mul_of_nonneg_left hc (mul_nonneg o0 hα)
    have k4 := mul_le_mul_of_nonneg_left hd (mul_nonneg hθ hα)
    unfold Quad.int; linarith
  refine soundS (T := mix T0 T1 θ / (81 * un)) (g := 1) (kc := E.kc / 1000) (hc := E.kc / 1000 * a + (1 - E.kc / 1000) * (E.d1 / 1000)) h3 hθ hθ1 hα hα1 hζ hζ1 hτ hτ1
    le_rfl hp1 (by norm_num) l1 hk ha' (by rw [hb.eZ, hze]) (by rw [hb.eX, hth]) (by rw [e2]) (by rw [e3]) hb.X0 hXa hZ hZb hcap ?_ ?_ ?_ ?_ ?_
  · intro τ hτ c hc
    refine pow_ok h2 hBox hθ hθ1.le hα hα1.le (ze := ze) (th := th) (by rw [e10, e11]; exact hp) hk ha' hb.eZ hb.eX ?_ ?_ ?_ ?_ hb.th1 hb.thk hc ?_
    · rw [e6]; linarith [hb.iz0]
    · rw [e7]; linarith [hb.iz1]
    · rw [e8]; linarith [hb.it0]
    · rw [e9]; linarith [hb.it1]
    · rw [e2, e3]; exact hcap τ hτ c hc
  · rw [mul_one, hp]; exact hT θ hθ hθ1.le
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact int_le L.T (cst l3) (cst l4) (cst l5) (cst l6)
  · have g7 := cst l7
    have g8 := cst l8
    have g9 := cst l9
    have g10 := cst l10
    push_cast at g7 g8 g9 g10
    have k := int_le L.TT (x := T0 * (5000 + q0) / 1000) (y := T1 * (5000 + q1) / 1000) (by linarith) (by linarith) (by linarith) (by linarith)
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (k.trans ?_) (by positivity)
    have q01 : (q0 : ℝ) ≤ q1 := by linarith [hb.iq0, hb.iq1]
    have := mul_nonneg (mul_nonneg hθ o0) (mul_nonneg (sub_nonneg.2 (Nat.cast_le (α := ℝ).2 hTT)) (sub_nonneg.2 q01))
    rw [hp]; unfold mix; linarith
  · replace l11 : 1 ≤ L.sg' := Nat.le_of_ble_eq_true l11
    have g11 : (1 : ℝ) ≤ L.sg' := by exact_mod_cast l11
    have pq : p - 1 ≤ 1 := by have : (q1 : ℝ) ≤ 1000 := by exact_mod_cast l2
                              linarith [hb.iq1]
    have m1 := mul_le_mul_of_nonneg_left g11 hθ
    have n0 := mul_nonneg o0 (Nat.cast_nonneg (α := ℝ) L.sg)
    have key : (if E.u then 1 else p - 1) ≤ mix L.sg L.sg' θ := by
      rcases l12 with h | ⟨h, h'⟩
      · have g12 : (1 : ℝ) ≤ L.sg := by exact_mod_cast (Nat.le_of_ble_eq_true h : 1 ≤ L.sg)
        have m0 := mul_le_mul_of_nonneg_left g12 o0
        unfold mix
        split_ifs <;> linarith
      · have q00 : (q0 : ℝ) = 0 := by exact_mod_cast Nat.eq_of_beq_eq_true h'
        have q1' : (q1 : ℝ) ≤ 1000 := by exact_mod_cast l2
        have g1 := mul_le_mul_of_nonneg_left q1' hθ
        have g2 : 1000 * (p - 1) = θ * q1 := by rw [hq]; unfold mix; rw [q00]; ring
        rw [h]
        simp only [Bool.false_eq_true, ite_false]
        unfold mix; linarith
    unfold Env.sl sig
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) key
    split_ifs <;> field_simp

/-- **A certificate at every point of the box.** -/
theorem Tr.ok_cert {H : List (ℝ × ℝ)} : ∀ (t : Tr) {T0 T1 q0 q1 a0 a1 z0 z1 t0 t1 : ℕ}, t.ok E T0 T1 q0 q1 a0 a1 z0 z1 t0 t1 = true → TOk T0 T1 q0 q1 →
    InBx E q0 q1 a0 a1 z0 z1 t0 t1 p a ze th X Z →
    (∀ τ ∈ tys, ∀ c, Point a (E.k / 1000) X Z H τ c → E.kc / 1000 * (c 0 + c 1) + c 2 + c 3 ≤ E.kc / 1000 * a + (1 - E.kc / 1000) * (E.d1 / 1000)) →
    CertS 1024 (E.sl p) p a (E.k / 1000) X Z H
  | .lf L D, _, _, _, _, _, _, _, _, _, _, h, hT, hb, hc => by
    simp only [Tr.ok, Bool.and_eq_true] at h
    exact lf_ok h.1.1 h.1.2 h.2 hT hb hc
  | .no, _, _, _, _, _, _, _, _, _, _, h, _, hb, _ => by simp only [Tr.ok] at h; exact (noB_ok h hb).elim
  | .sa m l r, _, _, _, _, _, _, _, _, _, _, h, hT, hb, hc => by
    simp only [Tr.ok, Bool.and_eq_true] at h
    rcases lt_or_ge (1000 * a) (m : ℝ) with g | g
    · exact l.ok_cert h.1 hT { hb with ia1 := g } hc
    · exact r.ok_cert h.2 hT { hb with ia0 := g } hc
  | .sz m l r, _, _, _, _, _, _, _, _, _, _, h, hT, hb, hc => by
    simp only [Tr.ok, Bool.and_eq_true] at h
    rcases le_total (1024 * ze) (m : ℝ) with g | g
    · exact l.ok_cert h.1 hT { hb with iz1 := g } hc
    · exact r.ok_cert h.2 hT { hb with iz0 := g } hc
  | .st m l r, _, _, _, _, _, _, _, _, _, _, h, hT, hb, hc => by
    simp only [Tr.ok, Bool.and_eq_true] at h
    rcases le_total (2048 * th) (m : ℝ) with g | g
    · exact l.ok_cert h.1 hT { hb with it1 := g } hc
    · exact r.ok_cert h.2 hT { hb with it0 := g } hc
  | .sq m g g' l r, _, _, _, _, _, _, _, _, _, _, h, _, hb, hc => by
    simp only [Tr.ok, Bool.and_eq_true] at h
    rcases lt_or_ge (1000 * (p - 1)) (m : ℝ) with f | f
    · exact l.ok_cert h.1.2 (tok h.1.1.1) { hb with iq1 := f } hc
    · exact r.ok_cert h.2 (tok h.1.1.2) { hb with iq0 := f } hc

/-! ## Cells -/

/-- The cell, with a lower bound for `p`. -/
def cset (P₀ : ℝ) (q0 q1 a0 a1 : ℕ) : Set (ℝ × ℝ) :=
  {x | P₀ ≤ x.1 ∧ (q0 : ℝ) ≤ 1000 * (x.1 - 1) ∧ 1000 * (x.1 - 1) < q1 ∧ (a0 : ℝ) ≤ 1000 * x.2 ∧ 1000 * x.2 < a1}

/-- Conditions for the ends of the cell and for one slope. -/
def endB (q1 a1 k t1 : ℕ) : Bool := Nat.ble q1 1000 && Nat.ble a1 1000 && Nat.blt 0 k && Nat.ble k 1000 && Nat.ble 2048000 (t1 * k)

theorem certS_mono {K σ σ' k : ℝ} {H : List (ℝ × ℝ)} (h : CertS K σ p a k X Z H) (hs : σ' ≤ σ) : CertS K σ' p a k X Z H := by
  obtain ⟨N, D, g, T, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨N, D, g, T, h1, h2, h3, h4, h5, by linarith⟩

theorem sl_ge {P₀ : ℝ} (hP : P₀ ≤ p) : sig * min 1 (P₀ - 1) ≤ E.sl p := by
  have := sig_pos
  unfold Env.sl
  split_ifs
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) this.le).trans (le_of_eq (mul_one _))
  · exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (by linarith)) this.le

/-- The box for all positions of one selection. -/
theorem inBx_of {P₀ : ℝ} (he : endB q1 a1 E.k t1 = true) (hq : (p, a) ∈ cset P₀ q0 q1 a0 a1) (hz : 0 ≤ ze) (hz1 : ze ≤ 1) (ht : 1 ≤ th) (htk : th * (E.k / 1000) ≤ 1)
    (eZ : Z = ze * (1 - a)) (eX : X = a - th * Z) (hX : 0 ≤ X) (hd : (E.d0 : ℝ) / 1000 ≤ a - X)
    (hc : (E.kc : ℝ) / 1000 * X + Z ≤ E.kc / 1000 * a + (1 - E.kc / 1000) * (E.d1 / 1000)) : InBx E q0 q1 a0 a1 0 1024 2048 t1 p a ze th X Z := by
  simp only [endB, Bool.and_eq_true] at he
  obtain ⟨⟨⟨⟨_, _⟩, k0⟩, _⟩, e⟩ := he
  replace k0 : (0 : ℝ) < E.k := by exact_mod_cast (Nat.le_of_ble_eq_true k0 : 0 < E.k)
  have e' := (Nat.cast_le (α := ℝ)).2 (Nat.le_of_ble_eq_true e)
  push_cast at e'
  obtain ⟨_, h1, h2, h3, h4⟩ := hq
  refine ⟨h1, h2, h3, h4, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, ?_, hz, hz1, ht, htk, eZ, eX, hX, hd, hc⟩
  refine le_of_mul_le_mul_right ?_ k0
  linarith

/-- **One slope.** -/
theorem cell_one {t : Tr} {g : Tg} (he : endB q1 a1 E.k t1 = true) (h0 : E.kc = 0) (h1 : E.d1 = 1000) (h2 : E.d0 = 0) (hg : tgB q0 q1 g = true)
    (h : t.ok E g.T0 g.T1 q0 q1 a0 a1 0 1024 2048 t1 = true) {P₀ : ℝ} (hP : 1 < P₀) : CertOne (cset P₀ q0 q1 a0 a1) := by
  have he' := he
  simp only [endB, Bool.and_eq_true] at he'
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, _⟩ := he'
  have q1' : (q1 : ℝ) ≤ 1000 := by exact_mod_cast Nat.le_of_ble_eq_true c1
  have a1' : (a1 : ℝ) ≤ 1000 := by exact_mod_cast Nat.le_of_ble_eq_true c2
  have k0 : (0 : ℝ) < E.k := by exact_mod_cast (Nat.le_of_ble_eq_true c3 : 0 < E.k)
  have k1 : (E.k : ℝ) ≤ 1000 := by exact_mod_cast Nat.le_of_ble_eq_true c4
  refine ⟨1024, sig * min 1 (P₀ - 1), 1, 1, mul_pos sig_pos (lt_min one_pos (by linarith)), one_pos, one_pos, fun p a hq => ?_⟩
  obtain ⟨g0, g1, g2, g3, g4⟩ := id hq
  simp only at g0 g1 g2 g3 g4
  refine ⟨by linarith, by linarith, by linarith, E.k / 1000, by positivity, by linarith, fun ze th X Z hz hz1 ht htk eZ eX hX => Or.inl ?_⟩
  have hb : 0 ≤ 1 - a := by linarith
  have hZ : 0 ≤ Z := by rw [eZ]; exact mul_nonneg hz hb
  have hZb : Z ≤ 1 := by rw [eZ]; have := mul_le_mul_of_nonneg_right hz1 hb; linarith [mul_nonneg hz hb, (Nat.cast_nonneg a0 : (0 : ℝ) ≤ a0)]
  have bx := inBx_of (E := E) he hq hz hz1 ht htk eZ eX hX (by rw [h2, eX]; have := mul_nonneg (show 0 ≤ th by linarith) hZ; push_cast; linarith) (by rw [h0, h1]; push_cast; linarith)
  refine certS_mono (t.ok_cert h (tok hg) bx fun τ _ c hc => ?_) (sl_ge g0)
  have u2 := hc.le 2
  have u3 := hc.le 3
  simp only [atoms, Matrix.cons_val] at u2 u3
  have : (0 : ℝ) ≤ a0 := Nat.cast_nonneg _
  rw [h0, h1]; push_cast; linarith

/-- **Two slopes**: `E` for the first selection with `a - X ≥ d₀`, `E'` for the second one with the half plane of the first. -/
theorem cell_two {E' : Env} {t t' : Tr} {g : Tg} {t1' : ℕ} (he : endB q1 a1 E.k t1 = true) (he' : endB q1 a1 E'.k t1' = true) (h0 : E.kc = 0) (h1 : E.d1 = 1000)
    (h0' : E'.kc = E.k) (h1' : E'.d1 = E.d0) (h2' : E'.d0 = 0) (hg : tgB q0 q1 g = true) (h : t.ok E g.T0 g.T1 q0 q1 a0 a1 0 1024 2048 t1 = true)
    (h' : t'.ok E' g.T0 g.T1 q0 q1 a0 a1 0 1024 2048 t1' = true) {P₀ : ℝ} (hP : 1 < P₀) : CertTwo (cset P₀ q0 q1 a0 a1) := by
  have he2 := he
  have he3 := he'
  simp only [endB, Bool.and_eq_true] at he2 he3
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, _⟩ := he2
  obtain ⟨⟨⟨⟨_, _⟩, d3⟩, d4⟩, _⟩ := he3
  have q1' : (q1 : ℝ) ≤ 1000 := by exact_mod_cast Nat.le_of_ble_eq_true c1
  have a1' : (a1 : ℝ) ≤ 1000 := by exact_mod_cast Nat.le_of_ble_eq_true c2
  have k0 : (0 : ℝ) < E.k := by exact_mod_cast (Nat.le_of_ble_eq_true c3 : 0 < E.k)
  have k1 : (E.k : ℝ) ≤ 1000 := by exact_mod_cast Nat.le_of_ble_eq_true c4
  have k0' : (0 : ℝ) < E'.k := by exact_mod_cast (Nat.le_of_ble_eq_true d3 : 0 < E'.k)
  have k1' : (E'.k : ℝ) ≤ 1000 := by exact_mod_cast Nat.le_of_ble_eq_true d4
  refine ⟨1024, sig * min 1 (P₀ - 1), 1, 1, mul_pos sig_pos (lt_min one_pos (by linarith)), one_pos, one_pos, fun p a hq => ?_⟩
  obtain ⟨g0, g1, g2, g3, g4⟩ := id hq
  simp only at g0 g1 g2 g3 g4
  have hb : 0 ≤ 1 - a := by linarith
  have n0 : (0 : ℝ) ≤ a0 := Nat.cast_nonneg _
  refine ⟨by linarith, by linarith, by linarith, E.k / 1000, E'.k / 1000, E.d0 / 1000, by positivity, by linarith, by positivity, by linarith,
    fun ze th X Z hz hz1 ht htk eZ eX hX hd => Or.inl ?_, fun ze th X Z hz hz1 ht htk eZ eX hX hc => Or.inl ?_⟩
  · have hZ : 0 ≤ Z := by rw [eZ]; exact mul_nonneg hz hb
    have hZb : Z ≤ 1 := by rw [eZ]; have := mul_le_mul_of_nonneg_right hz1 hb; linarith
    have bx := inBx_of (E := E) he hq hz hz1 ht htk eZ eX hX hd (by rw [h0, h1]; push_cast; linarith)
    refine certS_mono (t.ok_cert h (tok hg) bx fun τ _ c hc => ?_) (sl_ge g0)
    have u2 := hc.le 2
    have u3 := hc.le 3
    simp only [atoms, Matrix.cons_val] at u2 u3
    rw [h0, h1]; push_cast; linarith
  · have hZ : 0 ≤ Z := by rw [eZ]; exact mul_nonneg hz hb
    have bx := inBx_of (E := E') he' hq hz hz1 ht htk eZ eX hX (by rw [h2', eX]; have := mul_nonneg (show 0 ≤ th by linarith) hZ; push_cast; linarith) (by rw [h0', h1']; exact hc)
    refine certS_mono (t'.ok_cert h' (tok hg) bx fun τ _ c hc => ?_) (sl_ge g0)
    have := hc.extra _ (List.mem_singleton.2 rfl)
    rw [h0', h1']; exact this

/-- `RangeOn` for a cell with one slope. -/
theorem range_one {t : Tr} {g : Tg} (he : endB q1 a1 E.k t1 = true) (h0 : E.kc = 0) (h1 : E.d1 = 1000) (h2 : E.d0 = 0) (hg : tgB q0 q1 g = true)
    (h : t.ok E g.T0 g.T1 q0 q1 a0 a1 0 1024 2048 t1 = true) {P₀ : ℝ} (hP : 1 < P₀) : RangeOn (cset P₀ q0 q1 a0 a1) := (special _).1 (cell_one he h0 h1 h2 hg h hP)

/-- `RangeOn` for a cell with two slopes. -/
theorem range_two {E' : Env} {t t' : Tr} {g : Tg} {t1' : ℕ} (he : endB q1 a1 E.k t1 = true) (he' : endB q1 a1 E'.k t1' = true) (h0 : E.kc = 0) (h1 : E.d1 = 1000)
    (h0' : E'.kc = E.k) (h1' : E'.d1 = E.d0) (h2' : E'.d0 = 0) (hg : tgB q0 q1 g = true) (h : t.ok E g.T0 g.T1 q0 q1 a0 a1 0 1024 2048 t1 = true)
    (h' : t'.ok E' g.T0 g.T1 q0 q1 a0 a1 0 1024 2048 t1' = true) {P₀ : ℝ} (hP : 1 < P₀) : RangeOn (cset P₀ q0 q1 a0 a1) :=
  (special _).2 (cell_two he he' h0 h1 h0' h1' h2' hg h h' hP)

end PowersFive.Low
