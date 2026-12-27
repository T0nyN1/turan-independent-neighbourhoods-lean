import PowersFive.Low.Pw

/-!
# From the check of the powers to `Leaf.Pow`

`PD` holds the exponents and upper bounds for the powers at the tangent points. `pchk L D = true` gives all bounds that `Leaf.sound` needs, with the unit `g = 1`.
The rows `1, …, 4` of the leaf are lines for the selection (`1`), for the half plane of the leaf (`2`), or they are not used (`0`).
-/

namespace PowersFive.Low

open Finset Powers PowersFive.Dual Leaf

variable {θ α : ℝ}

/-- Data for the powers: `1000 q` at both ends, the bounds at the tangent points for `a`, `b`, the vertices in `N(S)`, and for the lines. -/
structure PD where
  (q0 q1 A0 A1 B0 B1 G0 G1 V0 V1 : Nat)
  (Es : Quad) (S0 S1 : Nat)
  (Ec : Quad) (C0 C1 : Nat)
  (r1 r2 r3 r4 : Nat)

/-- The check for one line `VA x + VB y`; `e + b = (E0, E1) / (1000 D)`, `r = (r0, r1) / (1000 S)`. -/
def lineB (a0 a1 q0 q1 D E0 E1 S r0 r1 K0 K1 : ℕ) (A B EQ VA VB : Quad) : Bool :=
  Nat.blt 0 D && Nat.blt 0 S && Nat.ble ((1000 - a0) * D) E0 && Nat.ble ((1000 - a1) * D) E1 && Nat.ble r0 ((1000 - a0) * S) && Nat.ble r1 ((1000 - a1) * S) &&
    Nat.ble r0 (a0 * S) && Nat.ble r1 (a1 * S) && leB VB VA && leB B VB && bilB E0 E1 (1000 * D) q0 q1 K0 K1 EQ &&
    v3B EQ VA VB (E0 - (1000 - a0) * D) (E1 - (1000 - a1) * D) ((1000 - a0) * D) ((1000 - a1) * D) && v3B A VA VB (a0 * S - r0) (a1 * S - r1) r0 r1

theorem lineB_ok {a0 a1 q0 q1 D E0 E1 S r0 r1 K0 K1 : ℕ} {A B EQ VA VB : Quad} (h : lineB a0 a1 q0 q1 D E0 E1 S r0 r1 K0 K1 A B EQ VA VB = true)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hα : 0 ≤ α) (hα1 : α ≤ 1) (h0 : a0 ≤ 1000) (h1 : a1 ≤ 1000) {a k e r p : ℝ} (ha : a = mix a0 a1 α / 1000) (ha0 : 0 < a)
    (hp : p = 1 + mix q0 q1 θ / 1000) (hk : 0 < k) (hk1 : k < 1) (heb : e + (1 - a) = mix E0 E1 α / (1000 * D)) (hr : r = mix r0 r1 α / (1000 * S))
    (he : k * e = k * a - (1 - a) + (1 - k) * r) (hA : a ^ (p - 1) ≤ A.int θ α / un) (hB : (1 - a) ^ (p - 1) ≤ B.int θ α / un)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hyb : y ≤ 1 - a) (hxy : x + y ≤ a) (hl : k * x + y ≤ k * a + (1 - k) * r) :
    (x + y) ^ p ≤ (VA.int θ α * x + VB.int θ α * y) / un := by
  simp only [lineB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩, c13⟩ := h
  have hD : 0 < D := Nat.le_of_ble_eq_true c1
  have hS : 0 < S := Nat.le_of_ble_eq_true c2
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hu := un_pos
  replace c3 := Nat.le_of_ble_eq_true c3
  replace c4 := Nat.le_of_ble_eq_true c4
  replace c5 := Nat.le_of_ble_eq_true c5
  replace c6 := Nat.le_of_ble_eq_true c6
  replace c7 := Nat.le_of_ble_eq_true c7
  replace c8 := Nat.le_of_ble_eq_true c8
  have hq : 0 ≤ mix q0 q1 θ / 1000 := div_nonneg (mix_nonneg hθ hθ1) (by norm_num)
  have hp1 : 1 ≤ p := by rw [hp]; linarith
  have hpq : p - 1 = mix q0 q1 θ / 1000 := by rw [hp]; ring
  -- the numbers
  have b' : mix ((1000 - a0) * D) ((1000 - a1) * D) α = (1 - a) * (1000 * D) := by
    rw [ha]; unfold mix; push_cast [Nat.cast_sub h0, Nat.cast_sub h1]; ring
  have e' : mix (E0 - (1000 - a0) * D) (E1 - (1000 - a1) * D) α = e * (1000 * D) := by
    have h2 : mix E0 E1 α = (e + (1 - a)) * (1000 * D) := by rw [heb]; field_simp
    have h3 : mix (E0 - (1000 - a0) * D) (E1 - (1000 - a1) * D) α = mix E0 E1 α - mix ((1000 - a0) * D) ((1000 - a1) * D) α := by
      unfold mix; rw [Nat.cast_sub c3, Nat.cast_sub c4]; ring
    rw [h3, h2, b']; ring
  have r' : mix r0 r1 α = r * (1000 * S) := by rw [hr]; field_simp
  have s' : mix (a0 * S - r0) (a1 * S - r1) α = (a - r) * (1000 * S) := by
    have h3 : mix (a0 * S - r0) (a1 * S - r1) α = mix a0 a1 α * S - mix r0 r1 α := by unfold mix; rw [Nat.cast_sub c7, Nat.cast_sub c8]; push_cast; ring
    rw [h3, r', ha]; ring
  have he0 : 0 ≤ e := by
    have := mix_nonneg (x := E0 - (1000 - a0) * D) (y := E1 - (1000 - a1) * D) hα hα1
    rw [e'] at this
    exact (mul_nonneg_iff_of_pos_right (by positivity)).1 this
  have hr0 : 0 ≤ r := by rw [hr]; exact div_nonneg (mix_nonneg hα hα1) (by positivity)
  have hrb : r ≤ 1 - a := by
    have h2 := mix_mono c5 c6 hα hα1
    have h3 : mix ((1000 - a0) * S) ((1000 - a1) * S) α = (1 - a) * (1000 * S) := by rw [ha]; unfold mix; push_cast [Nat.cast_sub h0, Nat.cast_sub h1]; ring
    rw [r', h3] at h2
    exact le_of_mul_le_mul_right h2 (by positivity)
  have pw : ∀ s : ℝ, 0 ≤ s → s ^ p = s ^ (p - 1) * s := fun s hs => by
    rcases hs.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by linarith), mul_zero]
    · rw [Real.rpow_sub_one h.ne', div_mul_cancel₀ _ h.ne']
  have hEQ : (e + (1 - a)) ^ (p - 1) ≤ EQ.int θ α / un := by
    have := bil_ok c11 hθ hθ1 hα hα1
    rw [heb, hpq]; push_cast at this; exact this
  have v2 := v3_ok c12 hθ hθ1 hα hα1
  have v3 := v3_ok c13 hθ hθ1 hα hα1
  rw [e', b'] at v2
  rw [s', r'] at v3
  have w2 : EQ.int θ α * (e + (1 - a)) ≤ VA.int θ α * e + VB.int θ α * (1 - a) := le_of_mul_le_mul_right (a := 1000 * (D : ℝ)) (by linarith) (by positivity)
  have w3 : A.int θ α * a ≤ VA.int θ α * (a - r) + VB.int θ α * r := le_of_mul_le_mul_right (a := 1000 * (S : ℝ)) (by linarith) (by positivity)
  have key := tri_ok (VA := VA.int θ α / un) (VB := VB.int θ α / un) hp1 hk hk1 hr0 hrb hx hy hyb hxy hl (div_le_div_of_nonneg_right (le_ok c9 hθ hθ1 hα hα1) hu.le)
    (hB.trans (div_le_div_of_nonneg_right (le_ok c10 hθ hθ1 hα hα1) hu.le)) he he0
    (by
      rw [pw _ (by linarith)]
      refine (mul_le_mul_of_nonneg_right hEQ (by linarith)).trans ?_
      have := div_le_div_of_nonneg_right w2 hu.le
      calc _ = EQ.int θ α * (e + (1 - a)) / un := by ring
        _ ≤ _ := this
        _ = _ := by ring)
    (by
      rw [pw _ ha0.le]
      refine (mul_le_mul_of_nonneg_right hA ha0.le).trans ?_
      have := div_le_div_of_nonneg_right w3 hu.le
      calc _ = A.int θ α * a / un := by ring
        _ ≤ _ := this
        _ = _ := by ring)
  refine key.trans (le_of_eq ?_)
  ring

/-- `1 - max (ze (1 - k th))` on the box, times `2097152000`. -/
def psi (L : Leaf) : ℕ := 2097152000 - L.z1 * (2048000 - L.k * L.t0)

/-- One row. -/
def rowB (L : Leaf) (D : PD) (r : ℕ) (VA VB : Quad) : Bool :=
  match r with
  | 0 => leB L.A VA && leB L.A VB
  | 1 => Nat.blt 0 L.k && Nat.blt L.k 1000 && Nat.ble ((1000 - L.a0) * psi L) (1000 * (L.k * 2097152)) && Nat.ble ((1000 - L.a1) * psi L) (1000 * (L.k * 2097152)) &&
      lineB L.a0 L.a1 D.q0 D.q1 (L.k * 2097152) (1000 * (L.k * 2097152) - (1000 - L.a0) * psi L) (1000 * (L.k * 2097152) - (1000 - L.a1) * psi L)
        (2097152000 * (1000 - L.k)) (1000 * ((1000 - L.a0) * (2097152000 - psi L))) (1000 * ((1000 - L.a1) * (2097152000 - psi L))) D.S0 D.S1 L.A L.B D.Es VA VB
  | _ => Nat.blt 0 L.kc && Nat.blt L.kc 1000 && Nat.ble (1000 * (1000 - L.a0)) (1000 * L.kc + (1000 - L.kc) * L.d1) &&
      Nat.ble (1000 * (1000 - L.a1)) (1000 * L.kc + (1000 - L.kc) * L.d1) &&
      lineB L.a0 L.a1 D.q0 D.q1 L.kc (1000 * L.kc + (1000 - L.kc) * L.d1 - 1000 * (1000 - L.a0)) (1000 * L.kc + (1000 - L.kc) * L.d1 - 1000 * (1000 - L.a1))
        1 L.d1 L.d1 D.C0 D.C1 L.A L.B D.Ec VA VB

/-- The check of all bounds for the powers. -/
def pchk (L : Leaf) (D : PD) : Bool :=
  Nat.ble D.q0 D.q1 && Nat.blt 0 L.a0 && Nat.ble 2048 L.t1 && bilB L.a0 L.a1 1000 D.q0 D.q1 D.A0 D.A1 L.A && bilB (1000 - L.a0) (1000 - L.a1) 1000 D.q0 D.q1 D.B0 D.B1 L.B &&
    bilB ((1000 - L.a0) * (2097152 + L.z1 * (L.t1 - 2048))) ((1000 - L.a1) * (2097152 + L.z1 * (L.t1 - 2048))) 2097152000 D.q0 D.q1 D.G0 D.G1 L.G &&
    bilB ((1000 - L.a0) * (1024 - L.z0)) ((1000 - L.a1) * (1024 - L.z0)) 1024000 D.q0 D.q1 D.V0 D.V1 L.V &&
    rhB D.q0 D.q1 L.A L.PA && rhB D.q0 D.q1 L.B L.PB && rhB D.q0 D.q1 L.G L.PG && rhB D.q0 D.q1 L.V L.PV &&
    rowB L D D.r1 L.A1 L.B1 && rowB L D D.r2 L.A2 L.B2 && rowB L D D.r3 L.A3 L.B3 && rowB L D D.r4 L.A4 L.B4

/-- **The powers of an accepted leaf.** -/
theorem pow_ok {L : Leaf} {D : PD} (h : pchk L D = true) (hB : L.Box) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hα : 0 ≤ α) (hα1 : α ≤ 1) {p a k ze th X Z : ℝ} {H : List (ℝ × ℝ)}
    (hp : p = 1 + mix D.q0 D.q1 θ / 1000) (ek : k = L.k / 1000) (ea : a = mix L.a0 L.a1 α / 1000) (eZ : Z = ze * (1 - a)) (eX : X = a - th * Z)
    (hz0 : L.z0 / 1024 ≤ ze) (hz1 : ze ≤ L.z1 / 1024) (ht0 : L.t0 / 2048 ≤ th) (ht1 : th ≤ L.t1 / 2048) (hth : 1 ≤ th) (hthk : th * k ≤ 1)
    {τ : Fin 4 → ℕ} {c : Fin 4 → ℝ} (hc : Point a k X Z H τ c)
    (hcap : L.kc / 1000 * (c 0 + c 1) + c 2 + c 3 ≤ L.kc / 1000 * a + (1 - L.kc / 1000) * (L.d1 / 1000)) : L.Pow θ α 1 p τ c := by
  simp only [pchk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, cA⟩, cB⟩, cG⟩, cV⟩, dA⟩, dB⟩, dG⟩, dV⟩, l1⟩, l2⟩, l3⟩, l4⟩ := h
  have hq : D.q0 ≤ D.q1 := Nat.le_of_ble_eq_true c1
  have ha0' : 0 < L.a0 := Nat.le_of_ble_eq_true c2
  have ht : 2048 ≤ L.t1 := Nat.le_of_ble_eq_true c3
  have h1 : L.a1 ≤ 1000 := hB.a'
  have h0 : L.a0 ≤ 1000 := hB.a.trans h1
  have hu := un_pos
  have hq0 : 0 ≤ mix D.q0 D.q1 θ / 1000 := div_nonneg (mix_nonneg hθ hθ1) (by norm_num)
  have hp1 : 1 ≤ p := by rw [hp]; linarith
  have hpq : p - 1 = mix D.q0 D.q1 θ / 1000 := by rw [hp]; ring
  have ha0 : 0 < a := by rw [ea]; exact div_pos (mix_pos ha0' (ha0'.trans_le hB.a) hα hα1) (by norm_num)
  have hb1 : 0 ≤ 1 - a := by
    rw [ea, sub_nonneg, div_le_one (by norm_num)]
    have := mix_mono (y := L.a1) (y' := 1000) h0 h1 hα hα1
    refine this.trans (le_of_eq ?_); unfold mix; push_cast; ring
  have mb : ∀ m : ℕ, mix ((1000 - L.a0) * m) ((1000 - L.a1) * m) α = 1000 * (1 - a) * m := fun m => by
    rw [ea]; unfold mix; push_cast [Nat.cast_sub h0, Nat.cast_sub h1]; ring
  have hz0' : 0 ≤ ze := (by positivity : (0 : ℝ) ≤ L.z0 / 1024).trans hz0
  -- the four classes
  have pA : a ^ (p - 1) ≤ L.A.int θ α / un := by have := bil_ok cA hθ hθ1 hα hα1; rw [hpq, ea]; exact_mod_cast this
  have pB : (1 - a) ^ (p - 1) ≤ L.B.int θ α / un := by
    have := bil_ok cB hθ hθ1 hα hα1
    have e := mb 1
    simp only [mul_one, Nat.cast_one] at e
    rw [e] at this
    rw [hpq]; refine le_trans (le_of_eq (congrArg (· ^ (mix D.q0 D.q1 θ / 1000)) ?_)) this; push_cast; ring
  have pG : ((1 - a) * (1 + L.z1 / 1024 * (L.t1 / 2048 - 1))) ^ (p - 1) ≤ L.G.int θ α / un := by
    have := bil_ok cG hθ hθ1 hα hα1
    rw [mb] at this
    rw [hpq]; refine le_trans (le_of_eq (congrArg (· ^ (mix D.q0 D.q1 θ / 1000)) ?_)) this; push_cast [Nat.cast_sub ht]; ring
  have pV : ((1 - a) * (1 - L.z0 / 1024)) ^ (p - 1) ≤ L.V.int θ α / un := by
    have := bil_ok cV hθ hθ1 hα hα1
    rw [mb] at this
    rw [hpq]; refine le_trans (le_of_eq (congrArg (· ^ (mix D.q0 D.q1 θ / 1000)) ?_)) this; push_cast [Nat.cast_sub (hB.z.trans hB.z')]; ring
  have n0 := hc.nonneg 0
  have n1 := hc.nonneg 1
  have n2 := hc.nonneg 2
  have n3 := hc.nonneg 3
  have u1 := hc.le 1
  have u2 := hc.le 2
  have u3 := hc.le 3
  have usum := hc.sum
  have usel := hc.sel
  simp only [atoms, Matrix.cons_val_one, Matrix.cons_val] at u1 u2 u3
  rw [Fin.sum_univ_four] at usum
  set s := ∑ i, c i with hs
  have es : s = c 0 + c 1 + c 2 + c 3 := by rw [hs, Fin.sum_univ_four]
  have s0 : 0 ≤ s := by rw [es]; positivity
  -- the class of `τ`
  have cl : s ^ (p - 1) ≤ (L.CP τ).1.int θ α / un ∧ rhB D.q0 D.q1 (L.CP τ).1 (L.CP τ).2 = true := by
    have mono : ∀ {t : ℝ}, s ≤ t → s ^ (p - 1) ≤ t ^ (p - 1) := fun h => Real.rpow_le_rpow s0 h (by linarith)
    by_cases hA : inA τ
    · obtain ⟨x0, x1⟩ := hc.inA hA
      by_cases hN : inN τ
      · obtain ⟨-, x2⟩ := hc.inN hN
        simp only [CP, ite_eq_left hA, ite_eq_left hN]
        refine ⟨(mono ?_).trans pV, dV⟩
        have : (L.z0 : ℝ) / 1024 * (1 - a) ≤ Z := by rw [eZ]; exact mul_le_mul_of_nonneg_right hz0 hb1
        rw [es, x0, x1, x2]; linarith
      · simp only [CP, ite_eq_left hA, ite_eq_right hN]
        exact ⟨(mono (by rw [es, x0, x1]; linarith)).trans pB, dB⟩
    · by_cases hN : inN τ
      · obtain ⟨x0, x2⟩ := hc.inN hN
        simp only [CP, ite_eq_right hA, ite_eq_left hN]
        refine ⟨(mono ?_).trans pG, dG⟩
        have e1 : ze * (th - 1) ≤ L.z1 / 1024 * (L.t1 / 2048 - 1) := mul_le_mul hz1 (by linarith) (by linarith) (by positivity)
        have e2 := mul_le_mul_of_nonneg_left e1 hb1
        have e3 : a - X = th * (ze * (1 - a)) := by rw [eX, eZ]; ring
        rw [es, x0, x2]
        rw [eZ] at u3
        linarith
      · simp only [CP, ite_eq_right hA, ite_eq_right hN]
        exact ⟨(mono (by rw [es]; exact usum)).trans pA, dA⟩
  have pw : s ^ p = s ^ (p - 1) * s := by
    rcases s0.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by linarith), mul_zero]
    · rw [Real.rpow_sub_one h.ne', div_mul_cancel₀ _ h.ne']
  have hy : c 2 + c 3 ≤ 1 - a := by linarith
  -- the rows
  have row : ∀ {r : ℕ} {VA VB : Quad}, rowB L D r VA VB = true → s ^ p ≤ 1 * ((VA.int θ α * (c 0 + c 1) + VB.int θ α * (c 2 + c 3)) / un) := by
    intro r VA VB hr
    have es' : s = (c 0 + c 1) + (c 2 + c 3) := by rw [es]; ring
    rw [one_mul]
    match r with
    | 0 =>
      simp only [rowB, Bool.and_eq_true] at hr
      have g1 := le_ok hr.1 hθ hθ1 hα hα1
      have g2 := le_ok hr.2 hθ hθ1 hα hα1
      rw [pw]
      refine (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow s0 (by rw [es]; exact usum) (by linarith)).trans pA) s0).trans ?_
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hu.le
      rw [es', mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right g1 (add_nonneg n0 n1)) (mul_le_mul_of_nonneg_right g2 (add_nonneg n2 n3))
    | 1 =>
      simp only [rowB, Bool.and_eq_true] at hr
      obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := hr
      replace g1 : 0 < L.k := Nat.le_of_ble_eq_true g1
      replace g2 : L.k < 1000 := Nat.le_of_ble_eq_true g2
      replace g3 := Nat.le_of_ble_eq_true g3
      replace g4 := Nat.le_of_ble_eq_true g4
      have k0 : (0 : ℝ) < L.k := by exact_mod_cast g1
      have k1 : (L.k : ℝ) < 1000 := by exact_mod_cast g2
      have hk0 : 0 < k := by rw [ek]; positivity
      have hk1 : k < 1 := by rw [ek, div_lt_one (by norm_num)]; exact k1
      have kt : L.k * L.t0 ≤ 2048000 := by
        have : (L.k : ℝ) * L.t0 ≤ 2048000 := by
          have := mul_le_mul_of_nonneg_right ht0 hk0.le
          rw [ek] at this hthk
          have := this.trans hthk
          linarith
        exact_mod_cast this
      have pz : L.z1 * (2048000 - L.k * L.t0) ≤ 2097152000 := (Nat.mul_le_mul hB.z' (Nat.sub_le _ _)).trans (by norm_num)
      have cpsi : ((psi L : ℕ) : ℝ) = 2097152000 - L.z1 * (2048000 - L.k * L.t0) := by unfold psi; push_cast [Nat.cast_sub pz, Nat.cast_sub kt]; ring
      have cpsi' : ((2097152000 - psi L : ℕ) : ℝ) = L.z1 * (2048000 - L.k * L.t0) := by
        have ple : psi L ≤ 2097152000 := Nat.sub_le _ _
        rw [Nat.cast_sub ple, cpsi]; push_cast; ring
      have hk1' : (0 : ℝ) < 1000 - L.k := by linarith
      set r := (1 - a) * (L.z1 * (2048000 - L.k * L.t0) / 2097152000) / (1 - k) with hrd
      have hr1 : (1 - k) * r = (1 - a) * (L.z1 * (2048000 - L.k * L.t0) / 2097152000) := by rw [hrd]; field_simp
      refine (le_of_eq (by rw [es'])).trans (lineB_ok (e := (k * a - (1 - a) + (1 - k) * r) / k) (r := r) (k := k) g5 hθ hθ1 hα hα1 h0 h1 ea ha0 hp hk0 hk1 ?_ ?_ ?_ pA pB
        (add_nonneg n0 n1) (add_nonneg n2 n3) hy (by linarith) ?_)
      · have e1 : mix (1000 * (L.k * 2097152) - (1000 - L.a0) * psi L) (1000 * (L.k * 2097152) - (1000 - L.a1) * psi L) α = 1000 * (L.k * 2097152) - 1000 * (1 - a) * psi L := by
          rw [← mb (psi L)]; unfold mix; rw [Nat.cast_sub g3, Nat.cast_sub g4]; push_cast; ring
        rw [e1, hr1, cpsi, ek]; push_cast; field_simp; ring
      · have e1 : mix (1000 * ((1000 - L.a0) * (2097152000 - psi L))) (1000 * ((1000 - L.a1) * (2097152000 - psi L))) α = 1000 * (1000 * (1 - a) * ((2097152000 - psi L : ℕ) : ℝ)) := by
          rw [← mb (2097152000 - psi L)]; unfold mix; push_cast; ring
        have e2 : (1 : ℝ) - k = (1000 - L.k) / 1000 := by rw [ek]; ring
        rw [e1, cpsi', hrd, e2]; push_cast [Nat.cast_sub g2.le]; field_simp
      · field_simp
      · rw [hr1]
        have f1 : ze * (1 - th * k) ≤ L.z1 / 1024 * (1 - L.t0 / 2048 * k) :=
          mul_le_mul hz1 (by have := mul_le_mul_of_nonneg_right ht0 hk0.le; linarith) (by linarith) (by positivity)
        have f2 := mul_le_mul_of_nonneg_left f1 hb1
        have f3 : k * X + Z = k * a + (1 - a) * (ze * (1 - th * k)) := by rw [eX, eZ]; ring
        have f4 : (1 - a) * (L.z1 * (2048000 - L.k * L.t0) / 2097152000) = (1 - a) * (L.z1 / 1024 * (1 - L.t0 / 2048 * k)) := by rw [ek]; ring
        rw [f4]; linarith
    | n + 2 =>
      simp only [rowB, Bool.and_eq_true] at hr
      obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := hr
      replace g1 : 0 < L.kc := Nat.le_of_ble_eq_true g1
      replace g2 : L.kc < 1000 := Nat.le_of_ble_eq_true g2
      replace g3 := Nat.le_of_ble_eq_true g3
      replace g4 := Nat.le_of_ble_eq_true g4
      have k0 : (0 : ℝ) < L.kc := by exact_mod_cast g1
      have k1 : (L.kc : ℝ) < 1000 := by exact_mod_cast g2
      refine (le_of_eq (by rw [es'])).trans (lineB_ok (e := (L.kc / 1000 * a - (1 - a) + (1 - L.kc / 1000) * (L.d1 / 1000)) / (L.kc / 1000)) (r := L.d1 / 1000) (k := L.kc / 1000) g5 hθ hθ1
        hα hα1 h0 h1 ea ha0 hp (by positivity) (by rw [div_lt_one (by norm_num)]; exact k1) ?_ ?_ ?_ pA pB (add_nonneg n0 n1) (add_nonneg n2 n3) hy (by linarith) (by linarith))
      · have e1 : mix (1000 * L.kc + (1000 - L.kc) * L.d1 - 1000 * (1000 - L.a0)) (1000 * L.kc + (1000 - L.kc) * L.d1 - 1000 * (1000 - L.a1)) α =
            1000 * L.kc + (1000 - L.kc) * L.d1 - 1000 * (1000 * (1 - a)) := by
          rw [ea]; unfold mix; rw [Nat.cast_sub g3, Nat.cast_sub g4]; push_cast [Nat.cast_sub h0, Nat.cast_sub h1, Nat.cast_sub g2.le]; ring
        rw [e1]; field_simp; ring
      · unfold mix; push_cast; ring
      · field_simp
  refine ⟨?_, row l1, row l2, row l3, row l4, ?_⟩
  · rw [pw, one_mul]; exact mul_le_mul_of_nonneg_right cl.1 s0
  · rw [one_mul, le_div_iff₀ hu, hp]
    have g1 := rh_ok' cl.2 hq hθ hθ1 hα hα1
    refine le_trans ?_ g1
    have g2 := (le_div_iff₀ hu).1 cl.1
    rw [hpq] at g2
    have : (1 : ℝ) + mix D.q0 D.q1 θ / 1000 - 1 = mix D.q0 D.q1 θ / 1000 := by ring
    rw [this, mul_assoc]
    exact mul_le_mul_of_nonneg_left g2 (by linarith)

end PowersFive.Low
