import PowersFive.Low.Cert
import PowersFive.Dual.Reduce
import Powers.Adm.Check
import Powers.Band.Real

/-!
# The bounds for the powers of one leaf

`p = 1 + q` with `1000 q = mix q0 q1 θ`, `1000 a = mix a0 a1 α`. All powers have an exponent `q ≤ 1` and a base that is affine in `α`:

* `bilB`, `bil_ok`: `x ^ q ≤ C`, where `C` is given by its values at the four corners `(θ, α)`: chord in `q`, tangent in `α` at the middle.
* `rhB`, `rh_ok'`: `(1 + q) C ≤ P` for the corner values.
* `tri_ok`: a linear function `VA x + VB y` lies above `(x + y) ^ p` on the polygon `0 ≤ y ≤ b`, `x + y ≤ a`, `k x + y ≤ k a + (1 - k) r`, if it does so at three vertices.
* `v3B`, `v3_ok`: the conditions at the vertices are products of affine functions; three Bernstein coefficients in `α` are compared.
-/

namespace PowersFive.Low

open Finset Powers PowersFive.Dual Leaf

/-! ## Real inequalities -/

variable {θ α : ℝ}

theorem mix_pos {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h0 : 0 ≤ α) (h1 : α ≤ 1) : 0 < mix x y α := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  unfold mix
  rcases h0.eq_or_lt with h | h
  · rw [← h]; linarith
  · have := mul_pos h hy'
    have := mul_nonneg (sub_nonneg.2 h1) hx'.le
    linarith

/-- The chord in the exponent. -/
theorem rpow_chord {x u v : ℝ} (hx : 0 < x) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : x ^ ((1 - θ) * u + θ * v) ≤ (1 - θ) * x ^ u + θ * x ^ v := by
  have h := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 h1) h0 (Real.rpow_nonneg hx.le u) (Real.rpow_nonneg hx.le v) (by ring)
  rwa [← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, ← Real.rpow_add hx, mul_comm u, mul_comm v] at h

/-- `Quad.int` as an iterated `mix`. -/
theorem int_eq (C : Quad) : C.int θ α = (1 - α) * mix C.a C.b θ + α * mix C.c C.d θ := by unfold Quad.int mix; ring

/-- Three vertices are enough. `s = x + y`; the largest `y` for a given `s` is `s`, then `b`, then the bound from the half plane. -/
theorem tri_ok {p a b k r x y VA VB : ℝ} (hp : 1 ≤ p) (hk : 0 < k) (hk1 : k < 1) (hr : 0 ≤ r) (hrb : r ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hyb : y ≤ b)
    (hxy : x + y ≤ a) (hl : k * x + y ≤ k * a + (1 - k) * r) (hV : VB ≤ VA) (h1 : b ^ (p - 1) ≤ VB) {e : ℝ} (he : k * e = k * a - b + (1 - k) * r) (he0 : 0 ≤ e)
    (h2 : (e + b) ^ p ≤ VA * e + VB * b) (h3 : a ^ p ≤ VA * (a - r) + VB * r) : (x + y) ^ p ≤ VA * x + VB * y := by
  have hb : 0 ≤ b := hr.trans hrb
  have hk2 : 0 < 1 - k := by linarith
  have pw : ∀ s : ℝ, 0 ≤ s → s ^ p = s ^ (p - 1) * s := fun s hs => by
    rcases hs.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by linarith), mul_zero]
    · rw [Real.rpow_sub_one h.ne', div_mul_cancel₀ _ h.ne']
  have hVB : 0 ≤ VB := (Real.rpow_nonneg hb _).trans h1
  rcases le_total (x + y) b with h | h
  · calc (x + y) ^ p = (x + y) ^ (p - 1) * (x + y) := pw _ (by linarith)
      _ ≤ VB * (x + y) := mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow (by linarith) h (by linarith)).trans h1) (by linarith)
      _ ≤ _ := by have := mul_le_mul_of_nonneg_right hV hx; linarith
  rcases le_total (x + y) (e + b) with h' | h'
  · have h4 := line_ok (g := 1) (al := VA) (be := (VB - VA) * b) hp hb (by rw [pw b hb, one_mul]; have := mul_le_mul_of_nonneg_right h1 hb; linarith)
      (by rw [one_mul]; linarith) h h'
    have := mul_nonneg (sub_nonneg.2 hV) (sub_nonneg.2 hyb)
    linarith
  · have e1 : (1 - k) * (((k * a + (1 - k) * r) - k * (e + b)) / (1 - k)) = (1 - k) * b := by rw [mul_div_cancel₀ _ hk2.ne']; linarith
    have e1' : ((k * a + (1 - k) * r) - k * (e + b)) / (1 - k) = b := mul_left_cancel₀ hk2.ne' e1
    have e2 : ((k * a + (1 - k) * r) - k * a) / (1 - k) = r := by rw [div_eq_iff hk2.ne']; ring
    have eq : ∀ s : ℝ, (VA + (VA - VB) * k / (1 - k)) * s + -((VA - VB) * (k * a + (1 - k) * r) / (1 - k)) =
        VA * s - (VA - VB) * (((k * a + (1 - k) * r) - k * s) / (1 - k)) := fun s => by field_simp; ring
    have h4 := line_ok (g := 1) (al := VA + (VA - VB) * k / (1 - k)) (be := -((VA - VB) * (k * a + (1 - k) * r) / (1 - k))) hp (by linarith : 0 ≤ e + b)
      (by rw [eq, e1', one_mul]; linarith) (by rw [eq, e2, one_mul]; linarith) h' hxy
    rw [eq, one_mul] at h4
    have h5 : y ≤ ((k * a + (1 - k) * r) - k * (x + y)) / (1 - k) := by rw [le_div_iff₀ hk2]; linarith
    have := mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 hV)
    linarith

/-! ## Checks -/

/-- `((u0 + u1) / (2 D)) ^ (q i / 1000) ≤ K i / 2 ^ 30`, and the tangents lie below the corner values. -/
def bilB (u0 u1 D q0 q1 K0 K1 : ℕ) (C : Quad) : Bool :=
  Nat.blt 0 u0 && Nat.blt 0 u1 && Nat.blt 0 D && Nat.ble q0 1000 && Nat.ble q1 1000 && AdmPart.pw 1000 q0 1073741824 (u0 + u1) (2 * D) K0 &&
    AdmPart.pw 1000 q1 1073741824 (u0 + u1) (2 * D) K1 && Nat.ble (K0 * ((1000 - q0) * (u0 + u1) + 2 * q0 * u0)) (1000 * (u0 + u1) * C.a) &&
    Nat.ble (K1 * ((1000 - q1) * (u0 + u1) + 2 * q1 * u0)) (1000 * (u0 + u1) * C.b) && Nat.ble (K0 * ((1000 - q0) * (u0 + u1) + 2 * q0 * u1)) (1000 * (u0 + u1) * C.c) &&
    Nat.ble (K1 * ((1000 - q1) * (u0 + u1) + 2 * q1 * u1)) (1000 * (u0 + u1) * C.d)

/-- `(1 + q) C ≤ P`. -/
def rhB (q0 q1 : ℕ) (C P : Quad) : Bool :=
  Nat.ble (4 * (1000 + q0) * C.a + (q1 - q0) * (C.a - C.b)) (4000 * P.a) && Nat.ble (4 * (1000 + q1) * C.b + (q1 - q0) * (C.a - C.b)) (4000 * P.b) &&
    Nat.ble (4 * (1000 + q0) * C.c + (q1 - q0) * (C.c - C.d)) (4000 * P.c) && Nat.ble (4 * (1000 + q1) * C.d + (q1 - q0) * (C.c - C.d)) (4000 * P.d)

/-- `C ≤ C'` at the corners. -/
def leB (C C' : Quad) : Bool := Nat.ble C.a C'.a && Nat.ble C.b C'.b && Nat.ble C.c C'.c && Nat.ble C.d C'.d

/-- `P (e + b) ≤ VA e + VB b`, where `e` and `b` are affine in `α`, with the values `e0, e1` and `b0, b1`. -/
def v3B (P VA VB : Quad) (e0 e1 b0 b1 : ℕ) : Bool :=
  Nat.ble (P.a * (e0 + b0)) (VA.a * e0 + VB.a * b0) && Nat.ble (P.b * (e0 + b0)) (VA.b * e0 + VB.b * b0) &&
    Nat.ble (P.c * (e1 + b1)) (VA.c * e1 + VB.c * b1) && Nat.ble (P.d * (e1 + b1)) (VA.d * e1 + VB.d * b1) &&
    Nat.ble (P.a * (e1 + b1) + P.c * (e0 + b0)) (VA.a * e1 + VB.a * b1 + (VA.c * e0 + VB.c * b0)) &&
    Nat.ble (P.b * (e1 + b1) + P.d * (e0 + b0)) (VA.b * e1 + VB.b * b1 + (VA.d * e0 + VB.d * b0))

theorem bil_ok {u0 u1 D q0 q1 K0 K1 : ℕ} {C : Quad} (h : bilB u0 u1 D q0 q1 K0 K1 C = true) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    (mix u0 u1 α / D) ^ (mix q0 q1 θ / 1000) ≤ C.int θ α / un := by
  simp only [bilB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, p0⟩, p1⟩, c1⟩, c2⟩, c3⟩, c4⟩ := h
  replace h1 : 0 < u0 := Nat.le_of_ble_eq_true h1
  replace h2 : 0 < u1 := Nat.le_of_ble_eq_true h2
  replace h3 : 0 < D := Nat.le_of_ble_eq_true h3
  have hD : (0 : ℝ) < D := by exact_mod_cast h3
  have hu := mix_pos h1 h2 hα hα1
  have hx : 0 < mix u0 u1 α / D := div_pos hu hD
  have hU : (0 : ℝ) < u0 + u1 := by exact_mod_cast Nat.add_pos_left h1 u1
  -- one exponent
  have one : ∀ {q K : ℕ} {c d : ℕ}, Nat.ble q 1000 = true → AdmPart.pw 1000 q 1073741824 (u0 + u1) (2 * D) K = true →
      Nat.ble (K * ((1000 - q) * (u0 + u1) + 2 * q * u0)) (1000 * (u0 + u1) * c) = true → Nat.ble (K * ((1000 - q) * (u0 + u1) + 2 * q * u1)) (1000 * (u0 + u1) * d) = true →
      (mix u0 u1 α / D) ^ ((q : ℝ) / 1000) ≤ mix c d α / un := by
    intro q K c d hq hp hc hd
    have hq' : q ≤ 1000 := Nat.le_of_ble_eq_true hq
    have t0 := AdmPart.pw_sound (by norm_num) (by norm_num) (by omega) hp
    have hx0 : (0 : ℝ) < ((u0 + u1 : ℕ) : ℝ) / ((2 * D : ℕ) : ℝ) := by push_cast; positivity
    have t1 := Band.pow_le_tangent hx hx0 (by positivity) (by rw [div_le_one (by norm_num)]; exact_mod_cast hq') t0
    refine t1.trans ?_
    have c' : (K : ℝ) * ((1000 - q) * (u0 + u1) + 2 * q * u0) ≤ 1000 * (u0 + u1) * c := by
      have := (Nat.cast_le (α := ℝ)).2 (Nat.le_of_ble_eq_true hc); push_cast [Nat.cast_sub hq'] at this; exact this
    have d' : (K : ℝ) * ((1000 - q) * (u0 + u1) + 2 * q * u1) ≤ 1000 * (u0 + u1) * d := by
      have := (Nat.cast_le (α := ℝ)).2 (Nat.le_of_ble_eq_true hd); push_cast [Nat.cast_sub hq'] at this; exact this
    have h6 := add_le_add (mul_le_mul_of_nonneg_left c' (sub_nonneg.2 hα1)) (mul_le_mul_of_nonneg_left d' hα)
    have e : (K : ℝ) / ((1073741824 : ℕ) : ℝ) * (1 - ((q : ℕ) : ℝ) / ((1000 : ℕ) : ℝ) + ((q : ℕ) : ℝ) / ((1000 : ℕ) : ℝ) * (mix u0 u1 α / D / (((u0 + u1 : ℕ) : ℝ) / ((2 * D : ℕ) : ℝ)))) =
        ((1 - α) * (K * ((1000 - q) * (u0 + u1) + 2 * q * u0)) + α * (K * ((1000 - q) * (u0 + u1) + 2 * q * u1))) / (1000 * (u0 + u1) * un) := by
      unfold mix un; push_cast; field_simp; ring
    rw [e, div_le_div_iff₀ (by have := un_pos; positivity) un_pos]
    have := mul_le_mul_of_nonneg_right h6 un_pos.le
    refine this.trans (le_of_eq ?_)
    unfold mix; ring
  have b0 := one h4 p0 c1 c3
  have b1 := one h5 p1 c2 c4
  have e : mix q0 q1 θ / 1000 = (1 - θ) * ((q0 : ℝ) / 1000) + θ * ((q1 : ℝ) / 1000) := by unfold mix; ring
  rw [e]
  refine (rpow_chord hx hθ hθ1).trans ((add_le_add (mul_le_mul_of_nonneg_left b0 (sub_nonneg.2 hθ1)) (mul_le_mul_of_nonneg_left b1 hθ)).trans (le_of_eq ?_))
  unfold Quad.int mix; ring

/-- One side of the box in `a`. -/
theorem rh_aux {q0 q1 c0 c1 r0 r1 : ℕ} (hq : q0 ≤ q1) (h0 : 4 * (1000 + q0) * c0 + (q1 - q0) * (c0 - c1) ≤ 4000 * r0) (h1 : 4 * (1000 + q1) * c1 + (q1 - q0) * (c0 - c1) ≤ 4000 * r1)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) : (1 + mix q0 q1 θ / 1000) * mix c0 c1 θ ≤ mix r0 r1 θ := by
  have h0' : 4 * (1000 + (q0 : ℝ)) * c0 + (q1 - q0) * ((c0 - c1 : ℕ) : ℝ) ≤ 4000 * r0 := by
    have := (Nat.cast_le (α := ℝ)).2 h0; push_cast [Nat.cast_sub hq] at this; exact this
  have h1' : 4 * (1000 + (q1 : ℝ)) * c1 + (q1 - q0) * ((c0 - c1 : ℕ) : ℝ) ≤ 4000 * r1 := by
    have := (Nat.cast_le (α := ℝ)).2 h1; push_cast [Nat.cast_sub hq] at this; exact this
  have hd : (c0 : ℝ) - c1 ≤ ((c0 - c1 : ℕ) : ℝ) := by rw [sub_le_iff_le_add]; exact_mod_cast (by omega : c0 ≤ c0 - c1 + c1)
  have hq' : (0 : ℝ) ≤ q1 - q0 := sub_nonneg.2 (by exact_mod_cast hq)
  have hn : (0 : ℝ) ≤ ((c0 - c1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have a0 := mul_le_mul_of_nonneg_left h0' (sub_nonneg.2 hθ1)
  have a1 := mul_le_mul_of_nonneg_left h1' hθ
  have a2 := mul_le_mul_of_nonneg_left hd (mul_nonneg (mul_nonneg hθ (sub_nonneg.2 hθ1)) hq')
  have a3 : 4 * (θ * (1 - θ)) ≤ 1 := by nlinarith [sq_nonneg (2 * θ - 1)]
  have a4 := mul_le_mul_of_nonneg_right a3 (mul_nonneg hq' hn)
  unfold mix
  linarith

theorem rh_ok' {q0 q1 : ℕ} {C P : Quad} (h : rhB q0 q1 C P = true) (hq : q0 ≤ q1) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    (1 + mix q0 q1 θ / 1000) * C.int θ α ≤ P.int θ α := by
  simp only [rhB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have a := mul_le_mul_of_nonneg_left (rh_aux hq (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2) hθ hθ1) (sub_nonneg.2 hα1)
  have b := mul_le_mul_of_nonneg_left (rh_aux hq (Nat.le_of_ble_eq_true h3) (Nat.le_of_ble_eq_true h4) hθ hθ1) hα
  rw [int_eq, int_eq]
  linarith

theorem mix_mono {x y x' y' : ℕ} (h : x ≤ x') (h' : y ≤ y') (h0 : 0 ≤ α) (h1 : α ≤ 1) : mix x y α ≤ mix x' y' α :=
  add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h) (sub_nonneg.2 h1)) (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h') h0)

theorem le_ok {C C' : Quad} (h : leB C C' = true) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hα : 0 ≤ α) (hα1 : α ≤ 1) : C.int θ α ≤ C'.int θ α := by
  simp only [leB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [int_eq, int_eq]
  exact add_le_add (mul_le_mul_of_nonneg_left (mix_mono (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2) hθ hθ1) (sub_nonneg.2 hα1))
    (mul_le_mul_of_nonneg_left (mix_mono (Nat.le_of_ble_eq_true h3) (Nat.le_of_ble_eq_true h4) hθ hθ1) hα)

theorem v3_ok {P VA VB : Quad} {e0 e1 b0 b1 : ℕ} (h : v3B P VA VB e0 e1 b0 b1 = true) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    P.int θ α * (mix e0 e1 α + mix b0 b1 α) ≤ VA.int θ α * mix e0 e1 α + VB.int θ α * mix b0 b1 α := by
  simp only [v3B, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have c : ∀ {x y : ℕ}, Nat.ble x y = true → (x : ℝ) ≤ y := fun h => Nat.cast_le.2 (Nat.le_of_ble_eq_true h)
  replace h1 := c h1; replace h2 := c h2; replace h3 := c h3; replace h4 := c h4; replace h5 := c h5; replace h6 := c h6
  push_cast at h1 h2 h3 h4 h5 h6
  have t := sub_nonneg.2 hθ1
  have s := sub_nonneg.2 hα1
  have k1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg t (mul_nonneg s s))
  have k2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hθ (mul_nonneg s s))
  have k3 := mul_le_mul_of_nonneg_left h3 (mul_nonneg t (mul_nonneg hα hα))
  have k4 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hθ (mul_nonneg hα hα))
  have k5 := mul_le_mul_of_nonneg_left h5 (mul_nonneg t (mul_nonneg s hα))
  have k6 := mul_le_mul_of_nonneg_left h6 (mul_nonneg hθ (mul_nonneg s hα))
  unfold Quad.int mix
  linarith

end PowersFive.Low
