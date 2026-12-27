import PowersFive.Low.Pw

/-!
# The lower bound for `L(p)`

`L(p) ≥ F_p(c)` for a fixed rational `c`. On an interval of exponents `F_p(c)` is convex in `p`, and its tangent at the middle is a lower bound. The logarithms are bounded by
`log x ≤ R (w / S - 1)` for `x ≤ (w / S) ^ R`, with `S = 2 ^ 48` and `R = 2 ^ 15`.
-/

namespace PowersFive.Low

open Finset Powers PowersFive.Dual Leaf

variable {θ : ℝ}

/-- `c = N / D`; the tangent point `qm / 1000`; lower bounds `K`, `K'` for `c ^ q`, `(1 - c) ^ q` there; the numbers `w`, `v` for `c` and `w'`, `v'` for `1 - c`; the target
at the two ends, in units of `2 ^ (-30) / 81`. -/
structure Tg where
  (N D qm K K' w v w' v' T0 T1 : Nat)

/-- `K / 2 ^ 30 ≤ (X / Y) ^ (q / 1000)` and bounds for the logarithm of `X / Y`. -/
def lgB (X Y q K w v : ℕ) : Bool :=
  Nat.ble (K ^ 1000 * Y ^ q) (X ^ q * 1073741824 ^ 1000) && Nat.ble w 281474976710656 && Nat.ble 281474976710656 v &&
    Nat.ble (X * 281474976710656 ^ 32768) (w ^ 32768 * Y) && Nat.ble (Y * 281474976710656 ^ 32768) (v ^ 32768 * X)

/-- The check of a target. -/
def tgB (q0 q1 : ℕ) (g : Tg) : Bool :=
  Nat.blt 0 g.N && Nat.blt g.N g.D && Nat.ble q0 g.qm && Nat.ble g.qm q1 && Nat.ble g.T1 g.T0 && lgB g.N g.D g.qm g.K g.w g.v && lgB (g.D - g.N) g.D g.qm g.K' g.w' g.v' &&
    Nat.ble ((q1 - g.qm) * (g.v - 281474976710656)) 8589934592000 && Nat.ble ((q1 - g.qm) * (g.v' - 281474976710656)) 8589934592000 &&
    Nat.ble (g.T0 * g.D ^ 5 * 8589934592000)
      (81 * ((4 * g.N ^ 3 * (g.D - g.N) + 4 * g.N * (g.D - g.N) ^ 3) * g.N * (g.K * (8589934592000 + (g.qm - q0) * (281474976710656 - g.w))) +
        (g.N ^ 4 + 6 * g.N ^ 2 * (g.D - g.N) ^ 2) * (g.D - g.N) * (g.K' * (8589934592000 + (g.qm - q0) * (281474976710656 - g.w'))))) &&
    Nat.ble (g.T1 * g.D ^ 5 * 8589934592000)
      (81 * ((4 * g.N ^ 3 * (g.D - g.N) + 4 * g.N * (g.D - g.N) ^ 3) * g.N * (g.K * (8589934592000 - (q1 - g.qm) * (g.v - 281474976710656))) +
        (g.N ^ 4 + 6 * g.N ^ 2 * (g.D - g.N) ^ 2) * (g.D - g.N) * (g.K' * (8589934592000 - (q1 - g.qm) * (g.v' - 281474976710656)))))

theorem log_le_of_pow {x w : ℝ} {R : ℕ} (hx : 0 < x) (hw : 0 < w) (h : x ≤ w ^ R) : Real.log x ≤ R * (w - 1) := by
  refine (Real.log_le_log hx h).trans ?_
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hw) (Nat.cast_nonneg _)

/-- The tangent at `u`, as a combination of its values at the ends. -/
theorem rpow_ge_tangent {x K l l' q₀ q₁ u : ℝ} (hx : 0 < x) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hK : 0 ≤ K) (hKx : K ≤ x ^ u) (hl : l ≤ -Real.log x) (hl' : -Real.log x ≤ l')
    (hu0 : q₀ ≤ u) (hu1 : u ≤ q₁) (hl0 : 0 ≤ l) (hpos : 0 ≤ 1 - (q₁ - u) * l') :
    (1 - θ) * (K * (1 + (u - q₀) * l)) + θ * (K * (1 - (q₁ - u) * l')) ≤ x ^ ((1 - θ) * q₀ + θ * q₁) := by
  have e : x ^ ((1 - θ) * q₀ + θ * q₁) = x ^ u * Real.exp (Real.log x * ((1 - θ) * q₀ + θ * q₁ - u)) := by
    rw [← Real.rpow_def_of_pos hx, ← Real.rpow_add hx]; congr 1; ring
  rw [e]
  have b := Real.add_one_le_exp (Real.log x * ((1 - θ) * q₀ + θ * q₁ - u))
  have c1 := mul_le_mul_of_nonneg_left hl (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hu0))
  have c2 := mul_le_mul_of_nonneg_left hl' (mul_nonneg h0 (sub_nonneg.2 hu1))
  have d0 : 0 ≤ (1 - θ) * (1 + (u - q₀) * l) + θ * (1 - (q₁ - u) * l') :=
    add_nonneg (mul_nonneg (sub_nonneg.2 h1) (by have := mul_nonneg (sub_nonneg.2 hu0) hl0; linarith)) (mul_nonneg h0 hpos)
  calc _ = K * ((1 - θ) * (1 + (u - q₀) * l) + θ * (1 - (q₁ - u) * l')) := by ring
    _ ≤ x ^ u * ((1 - θ) * (1 + (u - q₀) * l) + θ * (1 - (q₁ - u) * l')) := mul_le_mul_of_nonneg_right hKx d0
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (hK.trans hKx)

theorem lg_ok {X Y q K w v : ℕ} (h : lgB X Y q K w v = true) (hX : 0 < X) (hY : 0 < Y) :
    (K : ℝ) / un ≤ ((X : ℝ) / Y) ^ ((q : ℝ) / 1000) ∧ ((281474976710656 - w : ℕ) : ℝ) / 8589934592 ≤ -Real.log ((X : ℝ) / Y) ∧
      -Real.log ((X : ℝ) / Y) ≤ ((v - 281474976710656 : ℕ) : ℝ) / 8589934592 := by
  simp only [lgB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := h
  replace c2 := Nat.le_of_ble_eq_true c2
  replace c3 := Nat.le_of_ble_eq_true c3
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have key : ∀ {x y z : ℕ}, 0 < x → 0 < y → Nat.ble (x * 281474976710656 ^ 32768) (z ^ 32768 * y) = true → Real.log ((x : ℝ) / y) ≤ (z - 281474976710656) / 8589934592 := by
    intro x y z hx hy hz
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    have hy' : (0 : ℝ) < y := by exact_mod_cast hy
    have hz' : (x : ℝ) * 281474976710656 ^ 32768 ≤ (z : ℝ) ^ 32768 * y := by exact_mod_cast Nat.le_of_ble_eq_true hz
    have z0 : 0 < z := by
      rcases Nat.eq_zero_or_pos z with h0 | h0
      · rw [h0, Nat.cast_zero, zero_pow (by norm_num), zero_mul] at hz'
        exact absurd hz' (not_le.2 (by positivity))
      · exact h0
    have z0' : (0 : ℝ) < z := by exact_mod_cast z0
    have := log_le_of_pow (x := (x : ℝ) / y) (w := z / 281474976710656) (R := 32768) (by positivity) (by positivity)
      (by rw [div_pow, div_le_div_iff₀ hy' (by positivity)]; exact hz')
    refine this.trans (le_of_eq ?_)
    push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · have := AdmPart.pw_sound_low (D := 1000) (S := 1073741824) (T := q) (by norm_num) (by norm_num) hY (Nat.le_of_ble_eq_true c1)
    refine (le_of_eq ?_).trans (this.trans (le_of_eq ?_))
    · unfold un; norm_num
    · norm_num
  · have := key hX hY c4
    rw [Nat.cast_sub c2]; push_cast; linarith
  · have := key hY hX c5
    have e : Real.log ((Y : ℝ) / X) = -Real.log ((X : ℝ) / Y) := by rw [← Real.log_inv, inv_div]
    rw [← e, Nat.cast_sub c3]; push_cast; exact this

/-- **The target.** -/
theorem tg_ok {q0 q1 : ℕ} {g : Tg} (h : tgB q0 q1 g = true) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    g.T1 ≤ g.T0 ∧ mix g.T0 g.T1 θ / (81 * un) ≤ 24 * Powers.lam 5 (1 + mix q0 q1 θ / 1000) := by
  simp only [tgB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩ := h
  refine ⟨Nat.le_of_ble_eq_true c5, ?_⟩
  replace c1 : 0 < g.N := Nat.le_of_ble_eq_true c1
  replace c2 : g.N < g.D := Nat.le_of_ble_eq_true c2
  replace c3 := Nat.le_of_ble_eq_true c3
  replace c4 := Nat.le_of_ble_eq_true c4
  replace c8 := Nat.le_of_ble_eq_true c8
  replace c9 := Nat.le_of_ble_eq_true c9
  have hM : 0 < g.D - g.N := Nat.sub_pos_of_lt c2
  have hD : 0 < g.D := c1.trans c2
  obtain ⟨k1, k2, k3⟩ := lg_ok c6 c1 hD
  obtain ⟨m1, m2, m3⟩ := lg_ok c7 hM hD
  have hN' : (0 : ℝ) < g.N := by exact_mod_cast c1
  have hD' : (0 : ℝ) < g.D := by exact_mod_cast hD
  have hM' : (0 : ℝ) < ((g.D - g.N : ℕ) : ℝ) := by exact_mod_cast hM
  have hu := un_pos
  have hMe : ((g.D - g.N : ℕ) : ℝ) / g.D = 1 - g.N / g.D := by rw [Nat.cast_sub c2.le]; field_simp
  have q0' : (q0 : ℝ) / 1000 ≤ g.qm / 1000 := div_le_div_of_nonneg_right (Nat.cast_le.2 c3) (by norm_num)
  have q1' : (g.qm : ℝ) / 1000 ≤ q1 / 1000 := div_le_div_of_nonneg_right (Nat.cast_le.2 c4) (by norm_num)
  have pos : ∀ {v : ℕ}, (q1 - g.qm) * (v - 281474976710656) ≤ 8589934592000 → 0 ≤ 1 - ((q1 : ℝ) / 1000 - g.qm / 1000) * (((v - 281474976710656 : ℕ) : ℝ) / 8589934592) := by
    intro v hv
    have h2 := (Nat.cast_le (α := ℝ)).2 hv
    push_cast [Nat.cast_sub c4] at h2
    have h3 : ((q1 : ℝ) - g.qm) * ((v - 281474976710656 : ℕ) : ℝ) / 8589934592000 ≤ 1 := by rw [div_le_one (by norm_num)]; exact h2
    linarith
  have r1 := rpow_ge_tangent (θ := θ) (div_pos hN' hD') hθ hθ1 (by positivity) k1 k2 k3 q0' q1' (by positivity) (pos c8)
  have r2 := rpow_ge_tangent (θ := θ) (div_pos hM' hD') hθ hθ1 (by positivity) m1 m2 m3 q0' q1' (by positivity) (pos c9)
  have eq : mix q0 q1 θ / 1000 = (1 - θ) * ((q0 : ℝ) / 1000) + θ * ((q1 : ℝ) / 1000) := by unfold mix; ring
  set r := mix q0 q1 θ / 1000 with hr
  rw [← eq] at r1 r2
  set c : ℝ := g.N / g.D with hc
  have c0 : 0 < c := div_pos hN' hD'
  have c1' : 0 < 1 - c := by rw [← hMe]; exact div_pos hM' hD'
  have hr0 : 0 ≤ r := div_nonneg (mix_nonneg hθ hθ1) (by norm_num)
  have hlam := targetS (1 + r) c _ (by linarith) c0.le (by linarith) le_rfl
  rw [Real.rpow_add c0, Real.rpow_add c1', Real.rpow_one, Real.rpow_one] at hlam
  refine le_trans ?_ hlam
  rw [hMe] at r2
  have s1 := mul_le_mul_of_nonneg_left r1 (show 0 ≤ (4 * c ^ 3 * (1 - c) + 4 * c * (1 - c) ^ 3) * c by positivity)
  have s2 := mul_le_mul_of_nonneg_left r2 (show 0 ≤ (c ^ 4 + 6 * c ^ 2 * (1 - c) ^ 2) * (1 - c) by positivity)
  refine le_trans ?_ (le_trans (add_le_add s1 s2) (le_of_eq (by ring)))
  -- the two ends
  have t0 := (Nat.cast_le (α := ℝ)).2 (Nat.le_of_ble_eq_true c10)
  have t1 := (Nat.cast_le (α := ℝ)).2 (Nat.le_of_ble_eq_true c11)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_sub c3, Nat.cast_sub c4, Nat.cast_sub c8, Nat.cast_sub c9, Nat.cast_ofNat] at t0 t1
  have eM : ((g.D - g.N : ℕ) : ℝ) = (1 - c) * g.D := by rw [← hMe]; field_simp
  have eN : (g.N : ℝ) = c * g.D := by rw [hc]; field_simp
  rw [eM, eN] at t0 t1
  clear s1 s2 r1 r2 k2 k3 m2 m3 c6 c7 c8 c9 c10 c11 pos hlam
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = ((281474976710656 - g.w : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w : ℝ, w = ((281474976710656 - g.w' : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ w : ℝ, w = ((g.v - 281474976710656 : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ w : ℝ, w = ((g.v' - 281474976710656 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hw, ← hw'] at t0
  rw [← hv, ← hv'] at t1
  rw [← hw, ← hw', ← hv, ← hv']
  have D5 : (0 : ℝ) < (g.D : ℝ) ^ 5 := by positivity
  have u0 : (g.T0 : ℝ) / (81 * un) ≤ (4 * c ^ 3 * (1 - c) + 4 * c * (1 - c) ^ 3) * c * (g.K / un * (1 + ((g.qm : ℝ) / 1000 - q0 / 1000) * (w / 8589934592))) +
      (c ^ 4 + 6 * c ^ 2 * (1 - c) ^ 2) * (1 - c) * (g.K' / un * (1 + ((g.qm : ℝ) / 1000 - q0 / 1000) * (w' / 8589934592))) := by
    rw [div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right (a := (g.D : ℝ) ^ 5 * 8589934592000) ?_ (by positivity)
    refine (le_of_eq (by ring)).trans (t0.trans (le_of_eq ?_))
    field_simp; ring
  have u1 : (g.T1 : ℝ) / (81 * un) ≤ (4 * c ^ 3 * (1 - c) + 4 * c * (1 - c) ^ 3) * c * (g.K / un * (1 - ((q1 : ℝ) / 1000 - g.qm / 1000) * (v / 8589934592))) +
      (c ^ 4 + 6 * c ^ 2 * (1 - c) ^ 2) * (1 - c) * (g.K' / un * (1 - ((q1 : ℝ) / 1000 - g.qm / 1000) * (v' / 8589934592))) := by
    rw [div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right (a := (g.D : ℝ) ^ 5 * 8589934592000) ?_ (by positivity)
    refine (le_of_eq (by ring)).trans (t1.trans (le_of_eq ?_))
    field_simp; ring
  have f := add_le_add (mul_le_mul_of_nonneg_left u0 (sub_nonneg.2 hθ1)) (mul_le_mul_of_nonneg_left u1 hθ)
  have e : mix g.T0 g.T1 θ / (81 * un) = (1 - θ) * (g.T0 / (81 * un)) + θ * (g.T1 / (81 * un)) := by unfold mix; ring
  rw [e]
  linarith

end PowersFive.Low
