import PowersFive.High.Cert
import Powers.Band.Real

/-!
# The real powers: checks with packed numbers

`P = 100 p`, `am` is a point in the interval for `10⁶ a`. All bounds are linear in `a`, in units of `10⁻⁶`.
-/

namespace PowersFive.High

open PowersFive.Dual Powers

/-! ## Computation -/

def pk (z : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => ml (pk z n) z

/-- `(X / Y) ^ (r / 100) ≤ K / 10 ^ 6` -/
def pwU (X Y r K : ℕ) : Bool := Nat.ble (X ^ r * 1000000 ^ 100) (K ^ 100 * Y ^ r)
/-- `K / 10 ^ 6 ≤ (X / Y) ^ (r / 100)` -/
def pwL (X Y r K : ℕ) : Bool := Nat.ble (K ^ 100 * Y ^ r) (X ^ r * 1000000 ^ 100)

/-- `((1 - a) / a) ^ (p - 1) ≤ R` for `P = 100 (n + 1) + f` -/
def up1 (n f am K a b R : ℕ) : Bool :=
  Nat.ble f 100 && Nat.ble n 4 && pwU (1000000 - am) am f K &&
    nn (sb (ml (100 * (1000000 - am)) (ml R (pk a (n + 1)))) (ml K (ml (ml (pk b n) (Nat.add (ml ((100 - f) * (1000000 - am)) a) (ml (f * am) b))) b1)))

/-- `(1 / (2 a)) ^ (p - 1) ≤ R` for `P = 100 (n + 1) + f` -/
def up2 (n f am K a R : ℕ) : Bool :=
  Nat.ble f 100 && Nat.ble n 4 && pwU 1000000 (2 * am) f K &&
    nn (sb (ml (100 * 2 ^ n) (ml R (pk a (n + 1)))) (ml (K * 1000000 ^ n) (ml (Nat.add (ml (100 - f) a) (ml (f * am) b1)) (pk b1 (n + 1)))))

/-- `R ≤ ((1 - a) / a) ^ (p - 1)` for `P = 100 + r` -/
def low1 (r am K a b R : ℕ) : Bool :=
  Nat.ble r 420 && pwL (1000000 - am) am r K && nn (sb (ml K (ml (sb (ml ((100 + r) * am) b) (ml (r * (1000000 - am)) a)) b1)) (ml (100 * am) (ml R b)))

/-- The lines for the second and the third piece lie above the power at `1/2`. -/
def lin1 (a b r1 m1 m2 r2 : ℕ) : Bool :=
  nn (sb (Nat.add (ml 2 (ml r1 b)) (ml m1 (sb (ml 2 a) (ml 1000000 b1)))) (ml 1000000 (ml r2 b1))) &&
    nn (sb (ml 2000000 (ml a b1)) (Nat.add (ml m2 (sb (ml 2 a) (ml 1000000 b1))) (ml 1000000 (ml r2 b1))))

/-! ## Soundness -/

attribute [local irreducible] Wm H H1 ml ng sb ps mx nn ln iz b1 b4 b5 b8 b10

variable {t a : ℝ}

theorem Pk.pow {e d z : ℕ} {r : ℝ} (h : Pk t e d z r) : ∀ n, Pk t (e * n) (d * n) (pk z n) (r ^ n)
  | 0 => (Pk.const (c := 1) (e := e * 0) (by simp)).eq (by norm_num)
  | n + 1 => ((h.pow n).mul h).eq (pow_succ _ _).symm

theorem pwU_ok {X Y r K : ℕ} (hY : 0 < Y) (h : pwU X Y r K = true) : ((X : ℝ) / Y) ^ ((r : ℝ) / 100) ≤ (K : ℝ) / 10 ^ 6 := by
  have := Powers.AdmPart.pw_sound (D := 100) (S := 1000000) (T := r) (by norm_num) (by norm_num) hY h
  norm_num at this ⊢; exact this

theorem pwL_ok {X Y r K : ℕ} (hY : 0 < Y) (h : pwL X Y r K = true) : (K : ℝ) / 10 ^ 6 ≤ ((X : ℝ) / Y) ^ ((r : ℝ) / 100) := by
  have h1 : K ^ 100 * Y ^ r ≤ X ^ r * 1000000 ^ 100 := Nat.le_of_ble_eq_true h
  have := Powers.AdmPart.pw_sound_low (D := 100) (S := 1000000) (T := r) (by norm_num) (by norm_num) hY h1
  norm_num at this ⊢; exact this

/-- What `a` and `1 - a` stand for. -/
structure AOk (t a : ℝ) (A B : ℕ) : Prop where
  ht : 0 ≤ t
  a0 : 1 / 2 < a
  a1 : a < 1
  ha : Pk t 21 1 A (10 ^ 6 * (1 + t) * a)
  hb : Pk t 21 1 B (10 ^ 6 * (1 + t) * (1 - a))

theorem up1_ok {A B : ℕ} (h : AOk t a A B) {n f am K R : ℕ} {r1 : ℝ} (hR : Pk t 23 1 R (10 ^ 6 * (1 + t) * r1)) (ham : 0 < am) (ham1 : am < 1000000) (hK : K ≤ 2 ^ 21)
    (hc : up1 n f am K A B R = true) : ((1 - a) / a) ^ ((n : ℝ) + f / 100) ≤ r1 := by
  simp only [up1, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
  have hf : f ≤ 100 := Nat.le_of_ble_eq_true h1
  have hn : n ≤ 4 := Nat.le_of_ble_eq_true h2
  have ht := h.ht
  have a0 : 0 < a := by linarith [h.a0]
  have b0 : 0 < 1 - a := by linarith [h.a1]
  have w0 : 0 < 1 + t := by linarith
  have hd : ((1000000 - am : ℕ) : ℝ) = 1000000 - am := by rw [Nat.cast_sub ham1.le]; norm_num
  have hd0 : (0 : ℝ) < 1000000 - am := by rw [← hd]; exact_mod_cast Nat.sub_pos_of_lt ham1
  have ha0 : (0 : ℝ) < am := by exact_mod_cast ham
  -- the tangent
  have p1 := pwU_ok ham h3
  rw [hd] at p1
  have hf' : (f : ℝ) / 100 ≤ 1 := by rw [div_le_one (by norm_num)]; exact_mod_cast hf
  have p2 := Powers.Band.pow_le_tangent (div_pos b0 a0) (div_pos hd0 ha0) (by positivity) hf' p1
  have p3 : ((1 - a) / a) ^ ((n : ℝ) + f / 100) ≤ ((1 - a) / a) ^ n * (K / 10 ^ 6 * (1 - f / 100 + f / 100 * ((1 - a) / a / ((1000000 - am) / am)))) := by
    rw [Real.rpow_add (div_pos b0 a0), Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left p2 (by positivity)
  refine p3.trans ?_
  -- the polynomial
  have c1 : 100 * (1000000 - am) ≤ 2 ^ 27 := by omega
  have c2 : (100 - f) * (1000000 - am) ≤ 2 ^ 27 := (Nat.mul_le_mul (Nat.sub_le 100 f) (Nat.sub_le 1000000 am)).trans (by norm_num)
  have c3 : f * am ≤ 2 ^ 27 := (Nat.mul_le_mul hf ham1.le).trans (by norm_num)
  have q1 := ((Pk.const (t := t) c1).mul (hR.mul (h.ha.pow (n + 1)))).mono (e' := 300) (d' := 10) (by omega) (by omega)
  have q2 := ((Pk.const (t := t) hK).mul (((h.hb.pow n).mul (((Pk.const (t := t) c2).mul h.ha).add ((Pk.const (t := t) c3).mul h.hb))).mul b1_Pk)).mono (e' := 300) (d' := 10)
    (by omega) (by omega)
  have q := (q1.sub q2).nn (by norm_num) (by norm_num) ht h4
  have hc2 : (((100 - f) * (1000000 - am) : ℕ) : ℝ) = (100 - f) * (1000000 - am) := by rw [Nat.cast_mul, Nat.cast_sub hf, hd]; norm_num
  rw [hc2] at q
  push_cast at q
  rw [hd] at q
  have e : 100 * (1000000 - (am : ℝ)) * (10 ^ 6 * (1 + t) * r1 * (10 ^ 6 * (1 + t) * a) ^ (n + 1)) -
      K * ((10 ^ 6 * (1 + t) * (1 - a)) ^ n * ((100 - f) * (1000000 - am) * (10 ^ 6 * (1 + t) * a) + f * am * (10 ^ 6 * (1 + t) * (1 - a))) * (1 + t)) =
      100 * (1000000 - am) * (10 ^ 6 * (1 + t)) ^ (n + 2) * a ^ (n + 1) *
        (r1 - ((1 - a) / a) ^ n * (K / 10 ^ 6 * (1 - f / 100 + f / 100 * ((1 - a) / a / ((1000000 - am) / am))))) := by
    generalize 1 + t = w at w0; generalize 1 - a = b at b0; generalize 1000000 - (am : ℝ) = m at hd0
    simp only [div_pow, mul_pow, pow_add]
    field_simp
  rw [e] at q
  have := (mul_nonneg_iff_of_pos_left (by positivity)).1 q
  linarith

theorem up2_ok {A B : ℕ} (h : AOk t a A B) {n f am K R : ℕ} {r2 : ℝ} (hR : Pk t 23 1 R (10 ^ 6 * (1 + t) * r2)) (ham : 0 < am) (ham1 : am < 1000000) (hK : K ≤ 2 ^ 21)
    (hc : up2 n f am K A R = true) : (1 / (2 * a)) ^ ((n : ℝ) + f / 100) ≤ r2 := by
  simp only [up2, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
  have hf : f ≤ 100 := Nat.le_of_ble_eq_true h1
  have hn : n ≤ 4 := Nat.le_of_ble_eq_true h2
  have ht := h.ht
  have a0 : 0 < a := by linarith [h.a0]
  have w0 : 0 < 1 + t := by linarith
  have ha0 : (0 : ℝ) < am := by exact_mod_cast ham
  have p1 := pwU_ok (by omega) h3
  push_cast at p1
  have hf' : (f : ℝ) / 100 ≤ 1 := by rw [div_le_one (by norm_num)]; exact_mod_cast hf
  have p2 := Powers.Band.pow_le_tangent (x := 1 / (2 * a)) (x₀ := 1000000 / (2 * am)) (by positivity) (by positivity) (by positivity) hf' p1
  have p3 : (1 / (2 * a)) ^ ((n : ℝ) + f / 100) ≤ (1 / (2 * a)) ^ n * (K / 10 ^ 6 * (1 - f / 100 + f / 100 * (1 / (2 * a) / (1000000 / (2 * am))))) := by
    rw [Real.rpow_add (by positivity), Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left p2 (by positivity)
  refine p3.trans ?_
  have c1 : 100 * 2 ^ n ≤ 2 ^ 11 := (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_right (by norm_num) hn)).trans (by norm_num)
  have c2 : 100 - f ≤ 2 ^ 7 := by omega
  have c3 : f * am ≤ 2 ^ 27 := (Nat.mul_le_mul hf ham1.le).trans (by norm_num)
  have c4 : K * 1000000 ^ n ≤ 2 ^ 101 := (Nat.mul_le_mul hK (Nat.pow_le_pow_right (by norm_num) hn)).trans (by norm_num)
  have q1 := ((Pk.const (t := t) c1).mul (hR.mul (h.ha.pow (n + 1)))).mono (e' := 300) (d' := 10) (by omega) (by omega)
  have q2 := ((Pk.const (t := t) c4).mul (((((Pk.const (t := t) c2).mul h.ha).mono (e' := 28) (d' := 1) (by norm_num) (by norm_num)).add
    (((Pk.const (t := t) c3).mul b1_Pk).mono (e' := 28) (d' := 1) (by norm_num) (by norm_num))).mul (b1_Pk.pow (n + 1)))).mono (e' := 300) (d' := 10) (by omega) (by omega)
  have q := (q1.sub q2).nn (by norm_num) (by norm_num) ht h4
  push_cast [Nat.cast_sub hf] at q
  have e : 100 * 2 ^ n * (10 ^ 6 * (1 + t) * r2 * (10 ^ 6 * (1 + t) * a) ^ (n + 1)) -
      K * 1000000 ^ n * (((100 - f) * (10 ^ 6 * (1 + t) * a) + f * am * (1 + t)) * (1 + t) ^ (n + 1)) =
      100 * (10 ^ 6 * (1 + t)) ^ (n + 2) * (2 ^ n * a ^ (n + 1)) *
        (r2 - (1 / (2 * a)) ^ n * (K / 10 ^ 6 * (1 - f / 100 + f / 100 * (1 / (2 * a) / (1000000 / (2 * am)))))) := by
    have : (1000000 : ℝ) = 10 ^ 6 := by norm_num
    rw [this]
    generalize 1 + t = w at w0
    generalize (10 : ℝ) ^ 6 = Q at this
    have hQ : 0 < Q := by rw [← this]; norm_num
    simp only [div_pow, one_pow, mul_pow, pow_add]
    field_simp
  rw [e] at q
  have := (mul_nonneg_iff_of_pos_left (by positivity)).1 q
  linarith

theorem low1_ok {A B : ℕ} (h : AOk t a A B) {r am K R : ℕ} {r1 : ℝ} (hR : Pk t 23 1 R (10 ^ 6 * (1 + t) * r1)) (ham : 0 < am) (ham1 : am < 1000000) (hK : K ≤ 2 ^ 21)
    (hc : low1 r am K A B R = true) : r1 ≤ ((1 - a) / a) ^ ((r : ℝ) / 100) := by
  simp only [low1, Bool.and_eq_true] at hc
  obtain ⟨⟨h1, h3⟩, h4⟩ := hc
  have hr : r ≤ 420 := Nat.le_of_ble_eq_true h1
  have ht := h.ht
  have a0 : 0 < a := by linarith [h.a0]
  have b0 : 0 < 1 - a := by linarith [h.a1]
  have w0 : 0 < 1 + t := by linarith
  have hd : ((1000000 - am : ℕ) : ℝ) = 1000000 - am := by rw [Nat.cast_sub ham1.le]; norm_num
  have hd0 : (0 : ℝ) < 1000000 - am := by rw [← hd]; exact_mod_cast Nat.sub_pos_of_lt ham1
  have ha0 : (0 : ℝ) < am := by exact_mod_cast ham
  have p1 := pwL_ok ham h3
  rw [hd] at p1
  refine le_trans ?_ (Powers.Band.le_pow (div_pos b0 a0) (div_pos hd0 ha0) (by positivity) (by positivity) p1)
  have c1 : (100 + r) * am ≤ 2 ^ 30 := (Nat.mul_le_mul (show 100 + r ≤ 520 by omega) ham1.le).trans (by norm_num)
  have c2 : r * (1000000 - am) ≤ 2 ^ 30 := (Nat.mul_le_mul hr (Nat.sub_le 1000000 am)).trans (by norm_num)
  have c3 : 100 * am ≤ 2 ^ 27 := by omega
  have q1 := ((Pk.const (t := t) hK).mul ((((Pk.const (t := t) c1).mul h.hb).sub ((Pk.const (t := t) c2).mul h.ha)).mul b1_Pk)).mono (e' := 100) (d' := 10) (by norm_num) (by norm_num)
  have q2 := ((Pk.const (t := t) c3).mul (hR.mul h.hb)).mono (e' := 100) (d' := 10) (by norm_num) (by norm_num)
  have q := (q1.sub q2).nn (by norm_num) (by norm_num) ht h4
  push_cast at q
  rw [hd] at q
  have e : K * (((100 + r) * am * (10 ^ 6 * (1 + t) * (1 - a)) - r * (1000000 - am) * (10 ^ 6 * (1 + t) * a)) * (1 + t)) - 100 * am * (10 ^ 6 * (1 + t) * r1 * (10 ^ 6 * (1 + t) * (1 - a))) =
      100 * am * (10 ^ 6 * (1 + t)) ^ 2 * (1 - a) * (K / 10 ^ 6 * (1 + r / 100 - r / 100 * ((1000000 - am) / am / ((1 - a) / a))) - r1) := by
    field_simp
  rw [e] at q
  have := (mul_nonneg_iff_of_pos_left (by positivity)).1 q
  linarith

theorem lin1_ok {A B : ℕ} (h : AOk t a A B) {R1 M1 M2 R2 : ℕ} {r1 m1 m2 r2 : ℝ} (hr1 : Pk t 23 1 R1 (10 ^ 6 * (1 + t) * r1)) (hm1 : Pk t 23 1 M1 (10 ^ 6 * (1 + t) * m1))
    (hm2 : Pk t 23 1 M2 (10 ^ 6 * (1 + t) * m2)) (hr2 : Pk t 23 1 R2 (10 ^ 6 * (1 + t) * r2)) (hc : lin1 A B R1 M1 M2 R2 = true) :
    r2 / 2 ≤ m1 * (1 / 2) + (r1 - m1) * (1 - a) ∧ r2 / 2 ≤ m2 * (1 / 2) + (1 - m2) * a := by
  simp only [lin1, Bool.and_eq_true] at hc
  have ht := h.ht
  have w0 : 0 < 1 + t := by linarith
  have c2 := Pk.const (t := t) (c := 2) (e := 1) (by norm_num)
  have c6 := Pk.const (t := t) (c := 1000000) (e := 20) (by norm_num)
  have c7 := Pk.const (t := t) (c := 2000000) (e := 21) (by norm_num)
  have hh := (c2.mul h.ha).sub ((c6.mul b1_Pk).mono (e' := 22) (d' := 1) (by norm_num) (by norm_num))
  have r2' := (c6.mul (hr2.mul b1_Pk)).mono (e' := 60) (d' := 2) (by norm_num) (by norm_num)
  have q1 := ((((c2.mul (hr1.mul h.hb)).mono (e' := 59) (d' := 2) (by norm_num) (by norm_num)).add ((hm1.mul hh).mono (e' := 59) (d' := 2) (by norm_num) (by norm_num))).sub r2').nn
    (by norm_num) (by norm_num) ht hc.1
  have q2 := (((c7.mul (h.ha.mul b1_Pk)).mono (e' := 61) (d' := 2) (by norm_num) (by norm_num)).sub (((hm2.mul hh).mono (e' := 60) (d' := 2) (by norm_num) (by norm_num)).add r2')).nn
    (by norm_num) (by norm_num) ht hc.2
  push_cast at q1 q2
  constructor
  · have e : 2 * (10 ^ 6 * (1 + t) * r1 * (10 ^ 6 * (1 + t) * (1 - a))) + 10 ^ 6 * (1 + t) * m1 * (2 * (10 ^ 6 * (1 + t) * a) - 1000000 * (1 + t)) -
        1000000 * (10 ^ 6 * (1 + t) * r2 * (1 + t)) = 2 * (10 ^ 6 * (1 + t)) ^ 2 * (m1 * (1 / 2) + (r1 - m1) * (1 - a) - r2 / 2) := by ring
    rw [e] at q1
    have := (mul_nonneg_iff_of_pos_left (by positivity)).1 q1
    linarith
  · have e : 2000000 * (10 ^ 6 * (1 + t) * a * (1 + t)) - (10 ^ 6 * (1 + t) * m2 * (2 * (10 ^ 6 * (1 + t) * a) - 1000000 * (1 + t)) + 1000000 * (10 ^ 6 * (1 + t) * r2 * (1 + t))) =
        2 * (10 ^ 6 * (1 + t)) ^ 2 * (m2 * (1 / 2) + (1 - m2) * a - r2 / 2) := by ring
    rw [e] at q2
    have := (mul_nonneg_iff_of_pos_left (by positivity)).1 q2
    linarith

end PowersFive.High
