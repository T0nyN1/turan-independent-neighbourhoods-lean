import Powers.Stable.Bound
import Powers.Sizes

/-!
# Exponents from `2.45` to `3.89`: no certificate is needed

All codegrees are at most `a n`, so `S_p ≤ (a n) ^ (p - 12/5) S_{12/5}`. For `a ≤ 0.722` and `p ≥ 2.45` this is less than the maximum of `F_p`,
because `6 F_p(a₀) / 0.722 ^ p` is increasing in `p` for `a₀ = 0.791`. So the bound for the single exponent `12/5` is enough.
The numbers are from `gen4/tail_cert.py`.
-/

namespace Powers.Tail

open Finset

/-! ## The maximum for the exponent `12/5` -/

theorem G_symm (p a : ℝ) : Sz.G p (1 - a) = Sz.G p a := by
  unfold Sz.G
  rw [sub_sub_cancel]; ring

/-- The tangent bound for `x ^ (12/5)` at `x₀`. -/
theorem rpow_tangent {x x₀ u : ℝ} (hx : 0 ≤ x) (hx₀ : 0 < x₀) (hu : 0 ≤ u) (h : x₀ ^ 2 ≤ u ^ 5) :
    x ^ (12 / 5 : ℝ) ≤ x ^ 2 * (u * (3 / 5 + 2 / 5 * (x / x₀))) := by
  have h1 : x₀ ^ (2 / 5 : ℝ) ≤ u := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) hu (le_trans (le_of_eq ?_) h)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx₀.le, ← Real.rpow_natCast]
    norm_num
  have h2 := rpow_one_add_le_one_add_mul_self (s := x / x₀ - 1) (by linarith [div_nonneg hx hx₀.le]) (show (0 : ℝ) ≤ 2 / 5 by norm_num) (by norm_num)
  rw [add_sub_cancel] at h2
  have h3 : x ^ (2 / 5 : ℝ) = x₀ ^ (2 / 5 : ℝ) * (x / x₀) ^ (2 / 5 : ℝ) := by
    rw [← Real.mul_rpow hx₀.le (div_nonneg hx hx₀.le), mul_div_cancel₀ _ hx₀.ne']
  have h4 : x ^ (12 / 5 : ℝ) = x ^ 2 * x ^ (2 / 5 : ℝ) := by
    rw [show (12 / 5 : ℝ) = ((2 : ℕ) : ℝ) + 2 / 5 by norm_num, Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num), Real.rpow_natCast]
  have h5 : 0 ≤ 3 / 5 + 2 / 5 * (x / x₀) := by linarith [div_nonneg hx hx₀.le]
  rw [h4, h3]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg x)
  exact mul_le_mul h1 (h2.trans (le_of_eq (by ring))) (Real.rpow_nonneg (div_nonneg hx hx₀.le) _) hu

theorem G_le_right {a : ℝ} (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1) : Sz.G (12 / 5) a ≤ 24273 / 100000 := by
  have hb : 0 ≤ 1 - a := by linarith
  have ha0 : 0 ≤ a := by linarith
  have h1 := rpow_tangent (x₀ := 787 / 1000) (u := 227159 / 250000) ha0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := rpow_tangent (x₀ := 213 / 1000) (u := 538707 / 1000000) hb (by norm_num) (by norm_num) (by norm_num)
  have k1 : 0 ≤ 3 * a ^ 2 * (1 - a) + (1 - a) ^ 3 := by positivity
  have k2 : 0 ≤ a ^ 3 + 3 * a * (1 - a) ^ 2 := by positivity
  have e : Sz.G (12 / 5) a = (3 * a ^ 2 * (1 - a) + (1 - a) ^ 3) * a ^ (12 / 5 : ℝ) + (a ^ 3 + 3 * a * (1 - a) ^ 2) * (1 - a) ^ (12 / 5 : ℝ) := by
    unfold Sz.G; ring
  rw [e]
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 k1) (mul_le_mul_of_nonneg_left h2 k2)).trans ?_
  rcases le_total a (787 / 1000) with h | h
  · have key : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → 0 ≤
      2351686374175000000000/31226582838863426693 * (s ^ 0 * t ^ 6) +
      15636955441088700000000/31226582838863426693 * (s ^ 1 * t ^ 5) +
      35824747374248022300000/31226582838863426693 * (s ^ 2 * t ^ 4) +
      34256352061025538139400/31226582838863426693 * (s ^ 3 * t ^ 3) +
      1065511421601203676/2794225069247045 * (s ^ 4 * t ^ 2) +
      178140962858772909/698556267311761250 * (s ^ 5 * t ^ 1) +
      6118123124478303/139711253462352250 * (s ^ 6 * t ^ 0) := fun s t hs ht => by positivity
    have := key (a - 1 / 2) (787 / 1000 - a) (by linarith) (by linarith)
    linarith
  · have key : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → 0 ≤
      679791458275367/2594030749400250 * (s ^ 0 * t ^ 6) +
      20839265109661601/12970153747001250 * (s ^ 1 * t ^ 5) +
      65316653204309194/51880614988005 * (s ^ 2 * t ^ 4) +
      49556991777275136200/8166008799111987 * (s ^ 3 * t ^ 3) +
      113333972155000000/10376122997601 * (s ^ 4 * t ^ 2) +
      71083965336800000000/8166008799111987 * (s ^ 5 * t ^ 1) +
      8990000000000000/3458707665867 * (s ^ 6 * t ^ 0) := fun s t hs ht => by positivity
    have := key (a - 787 / 1000) (1 - a) (by linarith) (by linarith)
    linarith

theorem lam_le : 6 * lam 4 (12 / 5) ≤ 24273 / 100000 := by
  have : lam 4 (12 / 5) ≤ 24273 / 100000 / 6 := by
    refine lam_le_of fun a ha => ?_
    rw [Sz.F_eq_G]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    rcases le_total (1 / 2) a with h | h
    · exact G_le_right h ha.2
    · rw [← G_symm]; exact G_le_right (by linarith) (by linarith [ha.1])
  linarith

/-! ## Larger exponents -/

theorem rpow_le_of_pow {x u q : ℝ} (T D : ℕ) (hx : 0 ≤ x) (hu : 0 ≤ u) (hD : 0 < D) (hq : q = T / D) (h : x ^ T ≤ u ^ D) : x ^ q ≤ u := by
  have hD' : (D : ℝ) ≠ 0 := by positivity
  have h1 : (x ^ q) ^ D = x ^ T := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx, hq, div_mul_cancel₀ _ hD', Real.rpow_natCast]
  exact le_of_pow_le_pow_left₀ hD.ne' hu (h1 ▸ h)

theorem le_rpow_of_pow {x l q : ℝ} (T D : ℕ) (hx : 0 ≤ x) (hD : 0 < D) (hq : q = T / D) (h : l ^ D ≤ x ^ T) : l ≤ x ^ q := by
  have hD' : (D : ℝ) ≠ 0 := by positivity
  have h1 : (x ^ q) ^ D = x ^ T := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx, hq, div_mul_cancel₀ _ hD', Real.rpow_natCast]
  exact le_of_pow_le_pow_left₀ hD.ne' (Real.rpow_nonneg hx _) (h1 ▸ h)

/-- If `X ≥ 15 Y` and `y x ^ 15 ≥ z ^ 16`, `z ≤ x`, then `(X x ^ q + Y y ^ q) / z ^ q` is at least its value for `q = 0`. -/
theorem grow {x y z X Y q : ℝ} (hx : 0 < x) (hz : 0 < z) (hzx : z ≤ x) (hyx : z ^ 16 ≤ y * x ^ 15) (hY : 0 ≤ Y) (hXY : 15 * Y ≤ X)
    (hq : 0 ≤ q) : z ^ q * (X + Y) ≤ X * x ^ q + Y * y ^ q := by
  obtain ⟨t, ht⟩ : ∃ t, t = (z / x) ^ q := ⟨_, rfl⟩
  have hzx0 : 0 ≤ z / x := (div_pos hz hx).le
  have hxq : 0 < x ^ q := Real.rpow_pos_of_pos hx _
  have ht0 : 0 ≤ t := by rw [ht]; exact Real.rpow_nonneg hzx0 _
  have ht1 : t ≤ 1 := by rw [ht]; exact Real.rpow_le_one hzx0 ((div_le_one hx).2 hzx) hq
  have e1 : z ^ q = x ^ q * t := by rw [ht, Real.div_rpow hz.le hx.le]; field_simp
  have e2 : x ^ q * t ^ 16 ≤ y ^ q := by
    have h1 : x * (z / x) ^ 16 ≤ y := by
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hyx hx.le
      linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 hq
    rw [Real.mul_rpow hx.le (by positivity)] at h2
    refine le_trans (le_of_eq ?_) h2
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hzx0, ← Real.rpow_mul hzx0, mul_comm q]
  have h3 : 1 + 15 * (t - 1) ≤ t ^ 15 := by
    have := one_add_mul_le_pow (a := t - 1) (by linarith) 15
    rw [add_sub_cancel] at this
    exact_mod_cast this
  have h4 : t * (X + Y) ≤ X + Y * t ^ 16 := by
    have k1 := mul_nonneg (mul_nonneg hY ht0) (show 0 ≤ t ^ 15 - (1 + 15 * (t - 1)) by linarith)
    have k2 := mul_nonneg (sub_nonneg.2 hXY) (sub_nonneg.2 ht1)
    have k3 := mul_nonneg hY (sq_nonneg (1 - t))
    have e : t ^ 16 = t * t ^ 15 := by ring
    rw [e]
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hxq.le
  have h6 := mul_le_mul_of_nonneg_left e2 hY
  rw [e1]
  linarith

/-- The numerical inequality. -/
theorem numeric {p : ℝ} (hp : 49 / 20 ≤ p) (hp2 : p ≤ 389 / 100) :
    24273 / 100000 * (722 / 1000 : ℝ) ^ (p - 12 / 5) ≤ 6 * lam 4 p - 1 / 20000 := by
  have h0 : Sz.G p (791 / 1000) ≤ 6 * lam 4 p := by
    have := F_le_lam (k := 4) (p := p) (by linarith) (a := 791 / 1000) (by constructor <;> norm_num)
    rw [Sz.F_eq_G] at this
    linarith
  have hA : (563031 / 1000000 : ℝ) ≤ (791 / 1000 : ℝ) ^ (49 / 20 : ℝ) := le_rpow_of_pow 49 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hB : (4319 / 200000 : ℝ) ≤ (209 / 1000 : ℝ) ^ (49 / 20 : ℝ) := le_rpow_of_pow 49 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hB' : (209 / 1000 : ℝ) ^ (49 / 20 : ℝ) ≤ 5399 / 250000 := rpow_le_of_pow 49 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hZ : (722 / 1000 : ℝ) ^ (1 / 20 : ℝ) ≤ 491923 / 500000 := rpow_le_of_pow 1 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨q, hq⟩ : ∃ q, q = p - 49 / 20 := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by linarith
  have g := grow (x := 791 / 1000) (y := 209 / 1000) (z := 722 / 1000) (q := q)
    (X := (3 * (791 / 1000) ^ 2 * (209 / 1000) + (209 / 1000) ^ 3) * (791 / 1000 : ℝ) ^ (49 / 20 : ℝ))
    (Y := ((791 / 1000) ^ 3 + 3 * (791 / 1000) * (209 / 1000) ^ 2) * (209 / 1000 : ℝ) ^ (49 / 20 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) (by norm_num at hA hB' ⊢; linarith) hq0
  have e1 : (791 / 1000 : ℝ) ^ p = (791 / 1000 : ℝ) ^ (49 / 20 : ℝ) * (791 / 1000 : ℝ) ^ q := by
    rw [← Real.rpow_add (by norm_num), hq]; congr 1; ring
  have e2 : (209 / 1000 : ℝ) ^ p = (209 / 1000 : ℝ) ^ (49 / 20 : ℝ) * (209 / 1000 : ℝ) ^ q := by
    rw [← Real.rpow_add (by norm_num), hq]; congr 1; ring
  have e3 : (722 / 1000 : ℝ) ^ (p - 12 / 5) = (722 / 1000 : ℝ) ^ q * (722 / 1000 : ℝ) ^ (1 / 20 : ℝ) := by
    rw [← Real.rpow_add (by norm_num), hq]; congr 1; ring
  have hG : Sz.G p (791 / 1000) = (3 * (791 / 1000) ^ 2 * (209 / 1000) + (209 / 1000) ^ 3) * (791 / 1000 : ℝ) ^ (49 / 20 : ℝ) * (791 / 1000 : ℝ) ^ q +
      ((791 / 1000) ^ 3 + 3 * (791 / 1000) * (209 / 1000) ^ 2) * (209 / 1000 : ℝ) ^ (49 / 20 : ℝ) * (209 / 1000 : ℝ) ^ q := by
    unfold Sz.G
    rw [show (1 : ℝ) - 791 / 1000 = 209 / 1000 by norm_num, e1, e2]; ring
  have hz : 1 / 2 ≤ (722 / 1000 : ℝ) ^ q := by
    have h1 : (722 / 1000 : ℝ) ^ (2 : ℝ) ≤ (722 / 1000 : ℝ) ^ q := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    refine le_trans ?_ h1
    norm_num
  have hs : 24273 / 100000 * (722 / 1000 : ℝ) ^ (1 / 20 : ℝ) + 1 / 10000 ≤
      (3 * (791 / 1000) ^ 2 * (209 / 1000) + (209 / 1000) ^ 3) * (791 / 1000 : ℝ) ^ (49 / 20 : ℝ) +
        ((791 / 1000) ^ 3 + 3 * (791 / 1000) * (209 / 1000) ^ 2) * (209 / 1000 : ℝ) ^ (49 / 20 : ℝ) := by
    norm_num at hA hB hZ ⊢
    linarith
  have h7 := mul_le_mul_of_nonneg_left hs (show 0 ≤ (722 / 1000 : ℝ) ^ q by linarith)
  rw [← hG] at g
  rw [e3]
  linarith

/-! ## The sums -/

theorem Sn_mono {n : ℕ} {G : KGraph 4 (Fin n)} {A : Finset (Fin n)} (h : Setup G A) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Sn G (p + q) ≤ ratio A ^ q * Sn G p := by
  unfold Sn
  rw [mul_sum]
  refine sum_le_sum fun T hT => ?_
  have h0 := (codeg_div_mem h.one_le (G.nbhd T)).1
  have h1 := codeg_le_a h (mem_powersetCard.1 hT).2
  rw [Real.rpow_add_of_nonneg h0 hp hq, mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h0 h1 hq) (Real.rpow_nonneg h0 _)

end Powers.Tail

namespace Powers

open Finset

/-- The bound for `2.45 ≤ p ≤ 3.89` and `a ≤ 0.722` follows from the bound for the exponent `12/5`. -/
theorem tail_of (h : FourBoundAt (12 / 5)) : RangeOn {q : ℝ × ℝ | 49 / 20 ≤ q.1 ∧ q.1 ≤ 389 / 100 ∧ 1 / 2 ≤ q.2 ∧ q.2 ≤ 722 / 1000} := by
  refine rangeOn_of_margin (m := 1 / 20000) (C := 1) (by norm_num) one_pos 1 fun p n hn G A hs hq e he _ => ?_
  obtain ⟨hp, hp2, ha, ha1⟩ := hq
  simp only at hp hp2 ha ha1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  have h1 := Tail.Sn_mono hs (p := 12 / 5) (q := p - 12 / 5) (by norm_num) (by linarith)
  rw [add_sub_cancel] at h1
  have h2 : 6 * Sn G (12 / 5) ≤ 24273 / 100000 * (n : ℝ) ^ 3 := by
    have h3 := h n G hs.indep
    rw [← Sn_mul hn, rpow_three_add hn, ← mul_assoc] at h3
    have h4 := le_of_mul_le_mul_right h3 (Real.rpow_pos_of_pos hnR _)
    have h5 := mul_le_mul_of_nonneg_right Tail.lam_le hn3.le
    linarith
  have h6 : ratio A ^ (p - 12 / 5) ≤ (722 / 1000 : ℝ) ^ (p - 12 / 5) := Real.rpow_le_rpow (by linarith) ha1 (by linarith)
  have h7 := mul_le_mul h6 h2 (mul_nonneg (by norm_num) (Sn_nonneg G _)) (Real.rpow_nonneg (by norm_num) _)
  have h8 := mul_le_mul_of_nonneg_right (Tail.numeric hp hp2) hn3.le
  have h9 : 6 * G.S p / (n : ℝ) ^ (3 + p) ≤ 6 * lam 4 p - 1 / 20000 := by
    rw [six_S_div hn, div_le_iff₀ hn3]
    linarith
  have h10 : 0 ≤ 1 * (e + 1 / (n : ℝ)) := by positivity
  linarith

/-- The bound for one exponent from the range `1/2 ≤ a ≤ 0.722` and the hinge inequality. -/
theorem fourBoundAt_of_rangeOn (hH : Hinge) {p : ℝ} (hp : 1 ≤ p) (h : RangeOn {q : ℝ × ℝ | q.1 = p ∧ 1 / 2 ≤ q.2 ∧ q.2 ≤ 722 / 1000}) :
    FourBoundAt p := by
  have h1 : RangeBound {p} (Set.Icc (1 / 2) (722 / 1000)) := (rangeBound_iff _ _).2 (h.mono fun q hq => ⟨hq.1, hq.2.1, hq.2.2⟩)
  exact fourBoundAt_of (range_univ (P := p) (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact ⟨hp, le_rfl⟩) h1 hH) (Set.mem_singleton p) hp

/-- Gluing: the exponent `12/5` gives the exponents from `2.45` to `3.89`. -/
theorem tail_of_rangeOn (hH : Hinge) (h : RangeOn {q : ℝ × ℝ | q.1 = 12 / 5 ∧ 1 / 2 ≤ q.2 ∧ q.2 ≤ 722 / 1000}) :
    RangeOn {q : ℝ × ℝ | 49 / 20 ≤ q.1 ∧ q.1 ≤ 389 / 100 ∧ 1 / 2 ≤ q.2 ∧ q.2 ≤ 722 / 1000} :=
  tail_of (fourBoundAt_of_rangeOn hH (by norm_num) h)

end Powers
