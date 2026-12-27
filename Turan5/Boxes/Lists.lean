import Turan5.Middle
import Turan5.Boxes.Geometry

/-!
# Boxes of parameters: from natural numbers to real points

* roundings: `div_le_real`, `le_cdiv`, `cdiv_le`.
* `lowY`, `highY`, `lowD`, `highD` are bounds for the heights of the supporting line; `between_heights`, `between_dist`.
* the lists `leftV`, `leftB`, `rightH`, `rightL` contain the corners used in `Boxes/Geometry.lean`.

Scales: `x / S` for `a, e, ζ, r`; `x / KK` for heights and slopes; `x / 1024` for `f`; `KK = 6400 S`.
-/

namespace Turan5.Boxes

open Checker

theorem S_eq : S = 16384000 := rfl
theorem KK_eq : KK = 104857600000 := rfl
theorem S_real : (S : ℝ) = 16384000 := by rw [S_eq]; norm_num
theorem KK_real : (KK : ℝ) = 104857600000 := by rw [KK_eq]; norm_num
theorem up_eq (x : ℕ) : up x = 6400 * x := rfl
theorem up_div (x : ℕ) : (up x : ℝ) / KK = (x : ℝ) / S := by
  rw [up_eq, S_real, KK_real]; push_cast; ring

/-! ### Roundings -/

theorem div_le_real (x y : ℕ) : ((Nat.div x y : ℕ) : ℝ) ≤ (x : ℝ) / y := Nat.cast_div_le

theorem cdiv_eq (x y : ℕ) : cdiv x y = (x + (y - 1)) / y := rfl

theorem le_cdiv (x : ℕ) {y : ℕ} (hy : 0 < y) : (x : ℝ) / y ≤ (cdiv x y : ℕ) := by
  rw [div_le_iff₀ (by exact_mod_cast hy)]
  have h : x ≤ cdiv x y * y := by
    rw [cdiv_eq]
    have := Nat.lt_mul_div_succ (x + (y - 1)) hy
    rw [Nat.mul_add, mul_one, mul_comm] at this
    omega
  exact_mod_cast h

theorem cdiv_le {x y m : ℕ} (hy : 0 < y) (h : x ≤ m * y) : cdiv x y ≤ m := by
  rw [cdiv_eq]
  refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hy).2 ?_)
  rw [Nat.succ_mul]; omega

theorem nmin_eq (x y : ℕ) : nmin x y = min x y := by
  unfold nmin
  by_cases h : x ≤ y
  · rw [Nat.ble_eq_true_of_le h, min_eq_left h]; rfl
  · rw [Bool.eq_false_iff.2 (fun h' => h (Nat.le_of_ble_eq_true h')), min_eq_right (le_of_not_ge h)]; rfl

theorem nmax_eq (x y : ℕ) : nmax x y = max x y := by
  unfold nmax
  by_cases h : x ≤ y
  · rw [Nat.ble_eq_true_of_le h, max_eq_right h]; rfl
  · rw [Bool.eq_false_iff.2 (fun h' => h (Nat.le_of_ble_eq_true h')), max_eq_left (le_of_not_ge h)]; rfl

/-! ### Heights -/

/-- A mixture with the weights `k` and `KK - k`. -/
theorem mixture_le {k x y M : ℕ} (hk : k ≤ KK) (hx : x ≤ M) (hy : y ≤ M) : k * x + (KK - k) * y ≤ M * KK := by
  calc k * x + (KK - k) * y ≤ k * M + (KK - k) * M := Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy)
    _ = M * KK := by rw [← Nat.add_mul, Nat.add_sub_cancel' hk, mul_comm]

theorem hgt_eq (d4 k r : ℕ) : hgt d4 k r = k * d4 + (KK - k) * (4 * r) := rfl
theorem lowY_eq (km rl t4 : ℕ) : lowY km rl t4 = Nat.div (hgt t4 km rl) 65536000 := rfl
theorem highY_pos {kp rh ah t4 : ℕ} (h : 4 * rh ≤ S - ah) : highY kp rh ah t4 = cdiv (hgt t4 kp rh) 65536000 := by
  have : Nat.ble (Nat.mul (nat_lit 4) rh) (Nat.sub S ah) = true := Nat.ble_eq_true_of_le h
  unfold highY; rw [this, Bool.cond_true]
theorem highY_neg {kp rh ah t4 : ℕ} (h : ¬ 4 * rh ≤ S - ah) : highY kp rh ah t4 = 1600 * t4 := by
  have : Nat.ble (Nat.mul (nat_lit 4) rh) (Nat.sub S ah) = false :=
    Bool.eq_false_iff.2 fun h' => h (Nat.le_of_ble_eq_true h')
  unfold highY; rw [this, Bool.cond_false]; rfl
theorem lowD_eq (km rl d : ℕ) : lowD km rl d = Nat.div (km * d + (KK - km) * up rl) KK := rfl
theorem highD_eq (kp rh d : ℕ) : highD kp rh d = cdiv (kp * d + (KK - kp) * up rh) KK := rfl

theorem hgt_real {k a : ℕ} (r : ℕ) (hk : k ≤ KK) (ha : a ≤ S) :
    (hgt (S - a) k r : ℝ) / 65536000 / KK = (k : ℝ) / KK * ((1 - (a : ℝ) / S) / 4) + (1 - (k : ℝ) / KK) * ((r : ℝ) / S) := by
  rw [hgt_eq]; push_cast [Nat.cast_sub hk, Nat.cast_sub ha]; rw [S_real, KK_real]; ring

theorem lowY_le {k a : ℕ} (r : ℕ) (hk : k ≤ KK) (ha : a ≤ S) :
    (lowY k r (S - a) : ℝ) / KK ≤ (k : ℝ) / KK * ((1 - (a : ℝ) / S) / 4) + (1 - (k : ℝ) / KK) * ((r : ℝ) / S) := by
  rw [← hgt_real r hk ha, lowY_eq]
  refine div_le_div_of_nonneg_right ((div_le_real _ _).trans_eq ?_) (Nat.cast_nonneg _)
  norm_num

theorem le_highY {k r a ah : ℕ} (hk : k ≤ KK) (ha : a ≤ S) (h : 4 * r ≤ S - ah) :
    (k : ℝ) / KK * ((1 - (a : ℝ) / S) / 4) + (1 - (k : ℝ) / KK) * ((r : ℝ) / S) ≤ (highY k r ah (S - a) : ℝ) / KK := by
  rw [← hgt_real r hk ha, highY_pos h]
  refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) (le_cdiv _ (by norm_num))) (Nat.cast_nonneg _)
  norm_num

theorem highY_real_neg {k r a ah : ℕ} (ha : a ≤ S) (h : ¬ 4 * r ≤ S - ah) :
    (highY k r ah (S - a) : ℝ) / KK = (1 - (a : ℝ) / S) / 4 := by
  rw [highY_neg h]; push_cast [Nat.cast_sub ha]; rw [S_real, KK_real]; ring

theorem lowY_nat {k r a : ℕ} (hk : k ≤ KK) (hr : r ≤ S - a) : lowY k r (S - a) ≤ 6400 * (S - a) := by
  rw [lowY_eq]
  refine Nat.div_le_of_le_mul ?_
  have := mixture_le (M := 4 * (S - a)) hk (by omega : S - a ≤ 4 * (S - a)) (Nat.mul_le_mul_left 4 hr)
  rw [hgt_eq]; refine this.trans (le_of_eq ?_); rw [KK_eq]; ring

theorem highY_nat {k r a : ℕ} (ah : ℕ) (hk : k ≤ KK) (hr : r ≤ S - a) : highY k r ah (S - a) ≤ 6400 * (S - a) := by
  by_cases h : 4 * r ≤ S - ah
  · rw [highY_pos h]
    refine cdiv_le (by norm_num) ?_
    have := mixture_le (M := 4 * (S - a)) hk (by omega : S - a ≤ 4 * (S - a)) (Nat.mul_le_mul_left 4 hr)
    rw [hgt_eq]; refine this.trans (le_of_eq ?_); rw [KK_eq]; ring
  · rw [highY_neg h]; omega

theorem lineD_real {k : ℕ} (r d : ℕ) (hk : k ≤ KK) :
    ((k * d + (KK - k) * up r : ℕ) : ℝ) / KK / KK = (k : ℝ) / KK * ((d : ℝ) / KK) + (1 - (k : ℝ) / KK) * ((r : ℝ) / S) := by
  rw [← up_div]; push_cast [Nat.cast_sub hk]; rw [KK_real]; ring

theorem lowD_le {k : ℕ} (r d : ℕ) (hk : k ≤ KK) :
    (lowD k r d : ℝ) / KK ≤ (k : ℝ) / KK * ((d : ℝ) / KK) + (1 - (k : ℝ) / KK) * ((r : ℝ) / S) := by
  rw [← lineD_real r d hk, lowD_eq]
  exact div_le_div_of_nonneg_right (div_le_real _ _) (Nat.cast_nonneg _)

theorem le_highD {k : ℕ} (r d : ℕ) (hk : k ≤ KK) :
    (k : ℝ) / KK * ((d : ℝ) / KK) + (1 - (k : ℝ) / KK) * ((r : ℝ) / S) ≤ (highD k r d : ℝ) / KK := by
  rw [← lineD_real r d hk, highD_eq]
  exact div_le_div_of_nonneg_right (le_cdiv _ (by rw [KK_eq]; norm_num)) (Nat.cast_nonneg _)

theorem lowD_nat {k r d M : ℕ} (hk : k ≤ KK) (hd : d ≤ M) (hr : up r ≤ M) : lowD k r d ≤ M := by
  rw [lowD_eq]
  exact Nat.div_le_of_le_mul ((mixture_le hk hd hr).trans_eq (mul_comm _ _))

theorem highD_nat {k r d M : ℕ} (hk : k ≤ KK) (hd : d ≤ M) (hr : up r ≤ M) : highD k r d ≤ M := by
  rw [highD_eq]
  exact cdiv_le (by rw [KK_eq]; norm_num) (mixture_le hk hd hr)

/-- The bounds for the slope and for `r` in a final box. -/
structure Slopes (km kp rl rh : ℕ) (κ r : ℝ) : Prop where
  km_le : km ≤ KK
  kp_le : kp ≤ KK
  ge : (km : ℝ) / KK ≤ κ
  le : κ ≤ (kp : ℝ) / KK
  r_ge : (rl : ℝ) / S ≤ r
  r_le : r ≤ (rh : ℝ) / S

theorem Slopes.kp_real {km kp rl rh : ℕ} {κ r : ℝ} (h : Slopes km kp rl rh κ r) : (kp : ℝ) / KK ≤ 1 := by
  rw [div_le_one (by rw [KK_real]; norm_num)]; exact_mod_cast h.kp_le

/-- The rounded heights at `d = b / 4`. -/
theorem between_heights {al ah km kp rl rh : ℕ} {κ r a : ℝ} (h : Slopes km kp rl rh κ r) (hal : al ≤ S) (hah : ah ≤ S)
    (hr : r ≤ (1 - a) / 4) (hκ : κ ≤ 1) :
    Between ((al : ℝ) / S) ((ah : ℝ) / S) ((lowY km rl (S - al) : ℝ) / KK) ((highY kp rh ah (S - al) : ℝ) / KK)
      ((lowY km rl (S - ah) : ℝ) / KK) ((highY kp rh ah (S - ah) : ℝ) / KK) a (κ * ((1 - a) / 4) + (1 - κ) * r) := by
  have hd : ∀ s, a = (1 - s) * ((al : ℝ) / S) + s * ((ah : ℝ) / S) →
      (1 - a) / 4 = (1 - s) * ((1 - (al : ℝ) / S) / 4) + s * ((1 - (ah : ℝ) / S) / 4) := fun s hs => by rw [hs]; ring
  by_cases hc : 4 * rh ≤ S - ah
  · exact between_line hd h.ge h.le h.kp_real h.r_ge h.r_le hr (lowY_le rl h.km_le hal) (lowY_le rl h.km_le hah)
      (le_highY h.kp_le hal hc) (le_highY h.kp_le hah hc)
  · rw [highY_real_neg hal hc, highY_real_neg hah hc]
    refine (between_line hd h.ge h.le h.kp_real h.r_ge h.r_le hr (lowY_le rl h.km_le hal) (lowY_le rl h.km_le hah)
      le_rfl le_rfl).of_le hd ?_
    nlinarith [mul_nonneg (sub_nonneg.2 hκ) (sub_nonneg.2 hr)]

/-- The rounded heights at an arbitrary distance. -/
theorem between_dist {al ah km kp rl rh d₀ d₁ : ℕ} {κ r a d : ℝ} (h : Slopes km kp rl rh κ r) (hr : r ≤ d)
    (hd : ∀ s, a = (1 - s) * ((al : ℝ) / S) + s * ((ah : ℝ) / S) → d = (1 - s) * ((d₀ : ℝ) / KK) + s * ((d₁ : ℝ) / KK)) :
    Between ((al : ℝ) / S) ((ah : ℝ) / S) ((lowD km rl d₀ : ℝ) / KK) ((highD kp rh d₀ : ℝ) / KK)
      ((lowD km rl d₁ : ℝ) / KK) ((highD kp rh d₁ : ℝ) / KK) a (κ * d + (1 - κ) * r) :=
  between_line hd h.ge h.le h.kp_real h.r_ge h.r_le hr (lowD_le rl _ h.km_le) (lowD_le rl _ h.km_le)
    (le_highD rh _ h.kp_le) (le_highD rh _ h.kp_le)

/-! ### Lists of vectors -/

theorem subset_cons (D a b c d : ℕ) (l : L) : vecs D l ⊆ vecs D (L.cons a b c d l) := Set.subset_insert _ _

/-- The first vector of `vec`. -/
theorem mem_vec {a d y : ℕ} (l : L) (ha : a ≤ S) (hd : d ≤ 6400 * a) (hy : y ≤ 6400 * (S - a)) :
    pt ((a : ℝ) / S) ((d : ℝ) / KK) ((y : ℝ) / KK) ∈ vecs KK (vec (up a) d y l) := by
  refine Set.mem_insert_iff.2 (Or.inl ?_)
  have hS : 6400 * S = KK := rfl
  have e1 : ((Nat.sub (up a) d : ℕ) : ℝ) = 6400 * a - d := by
    change ((6400 * a - d : ℕ) : ℝ) = _; push_cast [Nat.cast_sub hd]; ring
  have e2 : ((Nat.sub (Nat.sub KK (up a)) y : ℕ) : ℝ) = 6400 * S - 6400 * a - y := by
    change ((KK - 6400 * a - y : ℕ) : ℝ) = _
    rw [← hS, ← Nat.mul_sub]; push_cast [Nat.cast_sub hy, Nat.cast_sub ha]; ring
  have hs := S_real
  have hk := KK_real
  unfold pt
  rw [e1, e2, hs, hk]
  congr 1; congr 1
  · ring
  · congr 1; ring

theorem subset_vec (A d y : ℕ) (l : L) : vecs KK l ⊆ vecs KK (vec A d y l) := subset_cons _ _ _ _ _ _

/-- The conditions on one end `a` of the box: no truncated subtraction occurs. -/
structure EndOK (a : ℕ) : Prop where
  le : a ≤ S
  half : S ≤ 2 * a

theorem quarter_real {a : ℕ} (h : a ≤ S) : ((Nat.mul 1600 (Nat.sub S a) : ℕ) : ℝ) / KK = (1 - (a : ℝ) / S) / 4 := by
  change ((1600 * (S - a) : ℕ) : ℝ) / KK = _
  push_cast [Nat.cast_sub h]; rw [S_real, KK_real]; ring

theorem quarter_le {a : ℕ} (h : EndOK a) : Nat.mul 1600 (Nat.sub S a) ≤ 6400 * a := by
  have := h.half
  change 1600 * (S - a) ≤ 6400 * a
  omega

theorem quarter_le' (a : ℕ) : Nat.mul 1600 (Nat.sub S a) ≤ 6400 * (S - a) := by
  change 1600 * (S - a) ≤ 6400 * (S - a)
  omega

section leftV

variable {a y0 y1 rl rh : ℕ} (l : L)

theorem leftV_eq : leftV a y0 y1 rl rh l = vec (up a) (up rl) (up rl) (vec (up a) (up rh) (up rh)
    (vec (up a) (Nat.mul 1600 (Nat.sub S a)) y0 (vec (up a) (Nat.mul 1600 (Nat.sub S a)) y1 l))) := rfl

theorem subset_leftV : vecs KK l ⊆ vecs KK (leftV a y0 y1 rl rh l) :=
  (((subset_vec _ _ _ _).trans (subset_vec _ _ _ _)).trans (subset_vec _ _ _ _)).trans (subset_vec _ _ _ _)

theorem mem_leftV_r (h : EndOK a) (hr : rl ≤ S - a) :
    pt ((a : ℝ) / S) ((rl : ℝ) / S) ((rl : ℝ) / S) ∈ vecs KK (leftV a y0 y1 rl rh l) := by
  have := h.half
  rw [leftV_eq, ← up_div rl]
  exact mem_vec _ h.le (by rw [up_eq]; omega) (by rw [up_eq]; omega)

theorem mem_leftV_r' (h : EndOK a) (hr : rh ≤ S - a) :
    pt ((a : ℝ) / S) ((rh : ℝ) / S) ((rh : ℝ) / S) ∈ vecs KK (leftV a y0 y1 rl rh l) := by
  have := h.half
  rw [leftV_eq, ← up_div rh]
  exact subset_vec _ _ _ _ (mem_vec _ h.le (by rw [up_eq]; omega) (by rw [up_eq]; omega))

theorem mem_leftV_y (h : EndOK a) (hy : y0 ≤ 6400 * (S - a)) :
    pt ((a : ℝ) / S) ((1 - (a : ℝ) / S) / 4) ((y0 : ℝ) / KK) ∈ vecs KK (leftV a y0 y1 rl rh l) := by
  rw [leftV_eq, ← quarter_real h.le]
  exact subset_vec _ _ _ _ (subset_vec _ _ _ _ (mem_vec _ h.le (quarter_le h) hy))

theorem mem_leftV_y' (h : EndOK a) (hy : y1 ≤ 6400 * (S - a)) :
    pt ((a : ℝ) / S) ((1 - (a : ℝ) / S) / 4) ((y1 : ℝ) / KK) ∈ vecs KK (leftV a y0 y1 rl rh l) := by
  rw [leftV_eq, ← quarter_real h.le]
  exact subset_vec _ _ _ _ (subset_vec _ _ _ _ (subset_vec _ _ _ _ (mem_vec _ h.le (quarter_le h) hy)))

end leftV

section leftB

variable {a km kp rl rh : ℕ} (l : L)

theorem leftB_eq : leftB a km kp rl rh l =
    vec (up a) (Nat.mul 192 a) (lowD km rl (Nat.mul 192 a)) (vec (up a) (Nat.mul 192 a) (highD kp rh (Nat.mul 192 a))
      (vec (up a) (Nat.mul 1600 (Nat.sub S a)) (lowD km rl (Nat.mul 1600 (Nat.sub S a)))
        (vec (up a) (Nat.mul 1600 (Nat.sub S a)) (highD kp rh (Nat.mul 1600 (Nat.sub S a))) l))) := rfl

theorem subset_leftB : vecs KK l ⊆ vecs KK (leftB a km kp rl rh l) :=
  (((subset_vec _ _ _ _).trans (subset_vec _ _ _ _)).trans (subset_vec _ _ _ _)).trans (subset_vec _ _ _ _)

theorem three_real (a : ℕ) : ((Nat.mul 192 a : ℕ) : ℝ) / KK = 3 / 100 * ((a : ℝ) / S) := by
  change ((192 * a : ℕ) : ℝ) / KK = _
  push_cast; rw [S_real, KK_real]; ring

theorem three_le (a : ℕ) : Nat.mul 192 a ≤ 6400 * a := by change 192 * a ≤ 6400 * a; omega

/-- The four vectors of `leftB`. -/
theorem mem_leftB (h : EndOK a) (hkm : km ≤ KK) (hkp : kp ≤ KK) (hrl : rl ≤ S - a) (hrh : rh ≤ S - a)
    (h3 : 192 * a ≤ 6400 * (S - a)) :
    (pt ((a : ℝ) / S) (3 / 100 * ((a : ℝ) / S)) ((lowD km rl (Nat.mul 192 a) : ℝ) / KK) ∈ vecs KK (leftB a km kp rl rh l) ∧
      pt ((a : ℝ) / S) (3 / 100 * ((a : ℝ) / S)) ((highD kp rh (Nat.mul 192 a) : ℝ) / KK) ∈ vecs KK (leftB a km kp rl rh l)) ∧
    (pt ((a : ℝ) / S) ((1 - (a : ℝ) / S) / 4) ((lowD km rl (Nat.mul 1600 (Nat.sub S a)) : ℝ) / KK) ∈
        vecs KK (leftB a km kp rl rh l) ∧
      pt ((a : ℝ) / S) ((1 - (a : ℝ) / S) / 4) ((highD kp rh (Nat.mul 1600 (Nat.sub S a)) : ℝ) / KK) ∈
        vecs KK (leftB a km kp rl rh l)) := by
  have hl : up rl ≤ 6400 * (S - a) := Nat.mul_le_mul_left 6400 hrl
  have hh : up rh ≤ 6400 * (S - a) := Nat.mul_le_mul_left 6400 hrh
  rw [leftB_eq, ← three_real a, ← quarter_real h.le]
  refine ⟨⟨mem_vec _ h.le (three_le a) (lowD_nat hkm h3 hl),
    subset_vec _ _ _ _ (mem_vec _ h.le (three_le a) (highD_nat hkp h3 hh))⟩, ?_, ?_⟩
  · exact subset_vec _ _ _ _ (subset_vec _ _ _ _
      (mem_vec _ h.le (quarter_le h) (lowD_nat hkm (quarter_le' a) hl)))
  · exact subset_vec _ _ _ _ (subset_vec _ _ _ _ (subset_vec _ _ _ _
      (mem_vec _ h.le (quarter_le h) (highD_nat hkp (quarter_le' a) hh))))

end leftB

/-! ### Mixtures for the right witness -/

theorem subset_mix (A t y fl fh p0 p1 p2 p3 : ℕ) (l : L) :
    vecs (1024 * KK) l ⊆ vecs (1024 * KK) (mix A t y fl fh p0 p1 p2 p3 l) :=
  (subset_cons _ _ _ _ _ _).trans (subset_cons _ _ _ _ _ _)

/-- One coordinate of a mixture. -/
theorem mix_coord {f x p : ℕ} (hf : f ≤ 1024) :
    ((Nat.add (Nat.mul (Nat.sub 1024 f) x) (Nat.mul f p) : ℕ) : ℝ) / ((1024 * KK : ℕ) : ℝ) =
      (1 - (f : ℝ) / 1024) * ((x : ℝ) / KK) + (f : ℝ) / 1024 * ((p : ℝ) / KK) := by
  change (((1024 - f) * x + f * p : ℕ) : ℝ) / ((1024 * KK : ℕ) : ℝ) = _
  push_cast [Nat.cast_sub hf]; rw [KK_real]; ring

/-- The two vectors of `mix`. -/
theorem mem_mix {a t y fl fh p0 p1 p2 p3 : ℕ} (l : L) (ha : a ≤ S) (ht : t ≤ 6400 * a) (hy : y ≤ 6400 * (S - a))
    (hfl : fl ≤ 1024) (hfh : fh ≤ 1024) {f : ℝ} (hf : f = (fl : ℝ) / 1024 ∨ f = (fh : ℝ) / 1024) {q0 q3 : ℝ}
    (h0 : (p0 : ℝ) / KK = q0) (h1 : (p1 : ℝ) / KK = (a : ℝ) / S - q0) (h2 : (p2 : ℝ) / KK = 1 - (a : ℝ) / S - q3)
    (h3 : (p3 : ℝ) / KK = q3) :
    pt ((a : ℝ) / S) ((1 - f) * ((t : ℝ) / KK) + f * q0) ((1 - f) * ((y : ℝ) / KK) + f * q3) ∈
      vecs (1024 * KK) (mix (up a) t y fl fh p0 p1 p2 p3 l) := by
  have hS : 6400 * S = KK := rfl
  have e1 : ((Nat.sub (up a) t : ℕ) : ℝ) / KK = (a : ℝ) / S - (t : ℝ) / KK := by
    change ((6400 * a - t : ℕ) : ℝ) / KK = _; push_cast [Nat.cast_sub ht]; rw [S_real, KK_real]; ring
  have e2 : ((Nat.sub (Nat.sub KK (up a)) y : ℕ) : ℝ) / KK = 1 - (a : ℝ) / S - (y : ℝ) / KK := by
    change ((KK - 6400 * a - y : ℕ) : ℝ) / KK = _
    rw [← hS, ← Nat.mul_sub]; push_cast [Nat.cast_sub hy, Nat.cast_sub ha]; rw [S_real]; ring
  have key : ∀ g : ℕ, g ≤ 1024 → f = (g : ℝ) / 1024 →
      pt ((a : ℝ) / S) ((1 - f) * ((t : ℝ) / KK) + f * q0) ((1 - f) * ((y : ℝ) / KK) + f * q3) =
        ![((Nat.add (Nat.mul (Nat.sub 1024 g) t) (Nat.mul g p0) : ℕ) : ℝ) / ((1024 * KK : ℕ) : ℝ),
          ((Nat.add (Nat.mul (Nat.sub 1024 g) (Nat.sub (up a) t)) (Nat.mul g p1) : ℕ) : ℝ) / ((1024 * KK : ℕ) : ℝ),
          ((Nat.add (Nat.mul (Nat.sub 1024 g) (Nat.sub (Nat.sub KK (up a)) y)) (Nat.mul g p2) : ℕ) : ℝ) /
            ((1024 * KK : ℕ) : ℝ),
          ((Nat.add (Nat.mul (Nat.sub 1024 g) y) (Nat.mul g p3) : ℕ) : ℝ) / ((1024 * KK : ℕ) : ℝ)] := by
    intro g hg e
    rw [mix_coord hg, mix_coord hg, mix_coord hg, mix_coord hg, e1, e2, h0, h1, h2, h3, ← e]
    unfold pt
    congr 1; congr 1
    · ring
    · congr 1; ring
  rcases hf with hf | hf
  · exact Set.mem_insert_iff.2 (Or.inl (key fl hfl hf))
  · exact Set.mem_insert_iff.2 (Or.inr (Set.mem_insert_iff.2 (Or.inl (key fh hfh hf))))

section rightH

variable {a y0 y1 el eh fl fh : ℕ} (l : L)

theorem rightH_eq : rightH a y0 y1 el eh fl fh l =
    mix (up a) (Nat.mul 1600 (Nat.sub S a)) y0 fl fh (up (Nat.sub a el)) (up el) 0 (up (Nat.sub S a))
      (mix (up a) (Nat.mul 1600 (Nat.sub S a)) y0 fl fh (up (Nat.sub a eh)) (up eh) 0 (up (Nat.sub S a))
        (mix (up a) (Nat.mul 1600 (Nat.sub S a)) y1 fl fh (up (Nat.sub a el)) (up el) 0 (up (Nat.sub S a))
          (mix (up a) (Nat.mul 1600 (Nat.sub S a)) y1 fl fh (up (Nat.sub a eh)) (up eh) 0 (up (Nat.sub S a)) l))) := rfl

theorem subset_rightH : vecs (1024 * KK) l ⊆ vecs (1024 * KK) (rightH a y0 y1 el eh fl fh l) :=
  (((subset_mix _ _ _ _ _ _ _ _ _ _).trans (subset_mix _ _ _ _ _ _ _ _ _ _)).trans
    (subset_mix _ _ _ _ _ _ _ _ _ _)).trans (subset_mix _ _ _ _ _ _ _ _ _ _)

/-- The vectors of `rightH` are the corners for a high intercept. -/
theorem mem_rightH (h : EndOK a) (hel : el ≤ a) (heh : eh ≤ a) (hy0 : y0 ≤ 6400 * (S - a)) (hy1 : y1 ≤ 6400 * (S - a))
    (hfl : fl ≤ 1024) (hfh : fh ≤ 1024) :
    ∀ y, y = (y0 : ℝ) / KK ∨ y = (y1 : ℝ) / KK → ∀ e, e = (el : ℝ) / S ∨ e = (eh : ℝ) / S →
      ∀ f, f = (fl : ℝ) / 1024 ∨ f = (fh : ℝ) / 1024 →
        ptH ((a : ℝ) / S) e f y ∈ vecs (1024 * KK) (rightH a y0 y1 el eh fl fh l) := by
  have key : ∀ (y e : ℕ) (l : L), e ≤ a → y ≤ 6400 * (S - a) → ∀ f, f = (fl : ℝ) / 1024 ∨ f = (fh : ℝ) / 1024 →
      ptH ((a : ℝ) / S) ((e : ℝ) / S) f ((y : ℝ) / KK) ∈ vecs (1024 * KK)
        (mix (up a) (Nat.mul 1600 (Nat.sub S a)) y fl fh (up (Nat.sub a e)) (up e) 0 (up (Nat.sub S a)) l) := by
    intro y e l he hy f hf
    unfold ptH
    rw [← quarter_real h.le]
    refine mem_mix l h.le (quarter_le h) hy hfl hfh hf ?_ ?_ ?_ ?_
    · rw [up_div]; change ((a - e : ℕ) : ℝ) / S = _; rw [Nat.cast_sub he]; ring
    · rw [up_div]; ring
    · rw [Nat.cast_zero]; ring
    · rw [up_div]; change ((S - a : ℕ) : ℝ) / S = _; rw [Nat.cast_sub h.le, S_real]; ring
  rw [rightH_eq]
  rintro y (rfl | rfl) e (rfl | rfl) f hf
  · exact key _ _ _ hel hy0 f hf
  · exact subset_mix _ _ _ _ _ _ _ _ _ _ (key _ _ _ heh hy0 f hf)
  · exact subset_mix _ _ _ _ _ _ _ _ _ _ (subset_mix _ _ _ _ _ _ _ _ _ _ (key _ _ _ hel hy1 f hf))
  · exact subset_mix _ _ _ _ _ _ _ _ _ _ (subset_mix _ _ _ _ _ _ _ _ _ _
      (subset_mix _ _ _ _ _ _ _ _ _ _ (key _ _ _ heh hy1 f hf)))

end rightH

section rightL

variable {a y0 y1 zl zh fl fh : ℕ} (l : L)

theorem rightL_eq : rightL a y0 y1 zl zh fl fh l =
    mix (up a) (Nat.mul 1600 (Nat.sub S a)) y0 fl fh (up a) 0 (up zh) (up (Nat.sub (Nat.sub S a) zh))
      (mix (up a) (Nat.mul 1600 (Nat.sub S a)) y1 fl fh (up a) 0 (up zl) (up (Nat.sub (Nat.sub S a) zl)) l) := rfl

theorem subset_rightL : vecs (1024 * KK) l ⊆ vecs (1024 * KK) (rightL a y0 y1 zl zh fl fh l) :=
  (subset_mix _ _ _ _ _ _ _ _ _ _).trans (subset_mix _ _ _ _ _ _ _ _ _ _)

/-- The vectors of `rightL` are the corners for a low intercept. -/
theorem mem_rightL (h : EndOK a) (hzl : zl ≤ S - a) (hzh : zh ≤ S - a) (hy0 : y0 ≤ 6400 * (S - a))
    (hy1 : y1 ≤ 6400 * (S - a)) (hfl : fl ≤ 1024) (hfh : fh ≤ 1024) :
    ∀ f, f = (fl : ℝ) / 1024 ∨ f = (fh : ℝ) / 1024 →
      ptL ((a : ℝ) / S) ((zh : ℝ) / S) f ((y0 : ℝ) / KK) ∈ vecs (1024 * KK) (rightL a y0 y1 zl zh fl fh l) ∧
      ptL ((a : ℝ) / S) ((zl : ℝ) / S) f ((y1 : ℝ) / KK) ∈ vecs (1024 * KK) (rightL a y0 y1 zl zh fl fh l) := by
  have key : ∀ (y z : ℕ) (l : L), z ≤ S - a → y ≤ 6400 * (S - a) → ∀ f, f = (fl : ℝ) / 1024 ∨ f = (fh : ℝ) / 1024 →
      ptL ((a : ℝ) / S) ((z : ℝ) / S) f ((y : ℝ) / KK) ∈ vecs (1024 * KK)
        (mix (up a) (Nat.mul 1600 (Nat.sub S a)) y fl fh (up a) 0 (up z) (up (Nat.sub (Nat.sub S a) z)) l) := by
    intro y z l hz hy f hf
    unfold ptL
    rw [← quarter_real h.le]
    refine mem_mix l h.le (quarter_le h) hy hfl hfh hf ?_ ?_ ?_ ?_
    · rw [up_div]
    · rw [Nat.cast_zero]; ring
    · rw [up_div]; ring
    · rw [up_div]; change ((S - a - z : ℕ) : ℝ) / S = _
      rw [Nat.cast_sub hz, Nat.cast_sub h.le, S_real]; ring
  rw [rightL_eq]
  exact fun f hf => ⟨key _ _ _ hzh hy0 f hf, subset_mix _ _ _ _ _ _ _ _ _ _ (key _ _ _ hzl hy1 f hf)⟩

end rightL

end Turan5.Boxes
