import PowersFive.Low.Corner.Ex

/-!
# The kernel evaluation computes values of one polynomial

`hom e` is the polynomial `P` behind an expression, with its denominator and its degrees. The variable `X 5` stands for `-1`; so all coefficients are natural numbers,
and the value at `(1, …, 1)` bounds the sum of the absolute values of the coefficients.
-/

namespace PowersFive.Low.Corner

open Finset MvPolynomial

/-- Polynomials in `y 0, …, y 4` and a variable for `-1`. -/
abbrev F := MvPolynomial (Fin 6) ℕ

/-- A polynomial with a denominator and with degrees. -/
structure Hm where
  P : F
  d : ℕ
  g : Fin 5 → ℕ

/-- Increase the degrees from `e` to `f`. -/
noncomputable def upP (f e : Fin 5 → ℕ) (P : F) : F := P * ∏ i, (1 + X i.castSucc) ^ (f i - e i)

/-- `x + m y` -/
noncomputable def addH (m : F) (x y : Hm) : Hm :=
  ⟨upP (fun i => max (x.g i) (y.g i)) x.g (x.P * C (y.d / Nat.gcd x.d y.d)) + m * upP (fun i => max (x.g i) (y.g i)) y.g (y.P * C (x.d / Nat.gcd x.d y.d)),
    x.d * (y.d / Nat.gcd x.d y.d), fun i => max (x.g i) (y.g i)⟩

/-- The polynomial behind an expression. -/
noncomputable def hom : Ex → Hm
  | .c (.ofNat n) d => ⟨C n, d, 0⟩
  | .c (.negSucc n) d => ⟨X 5 * C (n + 1), d, 0⟩
  | .v i => if h : i < 5 then ⟨X (Fin.castSucc ⟨i, h⟩), 1, Pi.single ⟨i, h⟩ 1⟩ else ⟨0, 0, 0⟩
  | .add a b => addH 1 (hom a) (hom b)
  | .sub a b => addH (X 5) (hom a) (hom b)
  | .mul a b => if (or (isZ a) (isZ b)) = true then ⟨0, 1, 0⟩ else ⟨(hom a).P * (hom b).P, (hom a).d * (hom b).d, fun i => (hom a).g i + (hom b).g i⟩

/-! ## The values -/

/-- The shifts as a function. -/
def Sh.f (S : Sh) : Fin 5 → ℕ := ![S.s0, S.s1, S.s2, S.s3, S.s4]

/-- The point `(2 ^ s, μ)`. -/
def ptZ (S : Sh) (μ : ℤ) : Fin 6 → ℤ := ![2 ^ S.s0, 2 ^ S.s1, 2 ^ S.s2, 2 ^ S.s3, 2 ^ S.s4, μ]

theorem ptZ_cast (S : Sh) (μ : ℤ) (i : Fin 5) : ptZ S μ i.castSucc = 2 ^ S.f i := by fin_cases i <;> rfl

theorem ptZ_five (S : Sh) (μ : ℤ) : ptZ S μ 5 = μ := rfl

/-- The value at `(2 ^ s, μ)`. -/
noncomputable def evZ (S : Sh) (μ : ℤ) : F →+* ℤ := eval₂Hom (Nat.castRingHom ℤ) (ptZ S μ)

theorem evZ_X (S : Sh) (μ : ℤ) (i : Fin 6) : evZ S μ (X i) = ptZ S μ i := eval₂Hom_X' _ _ _

theorem evZ_C (S : Sh) (μ : ℤ) (n : ℕ) : evZ S μ (C n) = n := eval₂Hom_C _ _ _

/-- The sign. -/
def sgn (s : Bool) : ℤ := bif s then -1 else 1

/-- The result represents the polynomial. -/
def Is (S : Sh) (μ : ℤ) (r : PR) (h : Hm) : Prop :=
  ∃ s n, r = PR.mk s n h.d (h.g 0) (h.g 1) (h.g 2) (h.g 3) (h.g 4) ∧ sgn s * (n : ℤ) = evZ S μ h.P

theorem upk_eq (s x : ℕ) : ∀ k, ((upk s k x : ℕ) : ℤ) = x * (1 + 2 ^ s) ^ k := by
  intro k
  induction k with
  | zero => simp [upk]
  | succ k ih =>
    have h0 : upk s (k + 1) x = force (upk s k x) fun y => Nat.add y (Nat.shiftLeft y s) := rfl
    have h : upk s (k + 1) x = upk s k x + upk s k x * 2 ^ s := by rw [h0, force_eq]; exact congrArg _ (Nat.shiftLeft_eq _ _)
    rw [h]; push_cast; rw [ih]; ring

theorem upA_eq (S : Sh) (μ : ℤ) (f e : Fin 5 → ℕ) (x : ℕ) (P : F) (h : (x : ℤ) = evZ S μ P) :
    ((upA S (f 0) (f 1) (f 2) (f 3) (f 4) (e 0) (e 1) (e 2) (e 3) (e 4) x : ℕ) : ℤ) = evZ S μ (upP f e P) := by
  have h1 : ∀ i : Fin 5, evZ S μ (1 + X i.castSucc) = 1 + 2 ^ S.f i := fun i => by rw [map_add, map_one, evZ_X, ptZ_cast]
  simp only [upP, upA, upk_eq, map_mul, map_pow, h1, ← h, Fin.prod_univ_five]
  simp only [Sh.f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.sub_eq]
  ring

theorem mkf_eq (s : Bool) (n d e0 e1 e2 e3 e4 : ℕ) : mkf s n d e0 e1 e2 e3 e4 = PR.mk s n d e0 e1 e2 e3 e4 := by
  simp only [mkf, force_eq]

theorem mx_eq (a b : ℕ) : mx a b = max a b := by change a + (b - a) = _; omega

theorem addN_eq (s s' : Bool) (n n' : ℕ) (k : Bool → ℕ → PR) : ∃ t m, addN s s' n n' k = k t m ∧ sgn t * (m : ℤ) = sgn s * n + sgn s' * n' := by
  cases s <;> cases s'
  · exact ⟨false, n + n', rfl, by simp [sgn]⟩
  · rcases hb : Nat.ble n' n with _ | _
    · have h1 : ¬ n' ≤ n := fun h => by rw [Nat.ble_eq_true_of_le h] at hb; exact absurd hb (by decide)
      exact ⟨true, n' - n, by simp only [addN, hb]; rfl, by simp [sgn]; omega⟩
    · have h1 := Nat.le_of_ble_eq_true hb
      exact ⟨false, n - n', by simp only [addN, hb]; rfl, by simp [sgn]; omega⟩
  · rcases hb : Nat.ble n' n with _ | _
    · have h1 : ¬ n' ≤ n := fun h => by rw [Nat.ble_eq_true_of_le h] at hb; exact absurd hb (by decide)
      exact ⟨false, n' - n, by simp only [addN, hb]; rfl, by simp [sgn]; omega⟩
    · have h1 := Nat.le_of_ble_eq_true hb
      exact ⟨true, n - n', by simp only [addN, hb]; rfl, by simp [sgn]; omega⟩
  · exact ⟨true, n + n', rfl, by simp [sgn]; ring⟩

theorem sgn_not (s : Bool) : sgn (Bool.rec true false s) = - sgn s := by cases s <;> rfl

theorem sgn_mul (s s' : Bool) : sgn (Bool.rec s' (Bool.rec true false s') s) = sgn s * sgn s' := by cases s <;> cases s' <;> rfl

theorem is_add {S : Sh} {μ : ℤ} {x y : PR} {h h' : Hm} (hx : Is S μ x h) (hy : Is S μ y h') (neg : Bool) {m : F} (hm : evZ S μ m = sgn neg) :
    Is S μ (addR S neg x y) (addH m h h') := by
  obtain ⟨s, n, rfl, hn⟩ := hx
  obtain ⟨s', n', rfl, hn'⟩ := hy
  let f : Fin 5 → ℕ := fun i => max (h.g i) (h'.g i)
  -- the absolute values
  have up : ∀ (e : Fin 5 → ℕ) (x : ℕ) , ((upA S (f 0) (f 1) (f 2) (f 3) (f 4) (e 0) (e 1) (e 2) (e 3) (e 4) x : ℕ) : ℤ) = evZ S μ (upP f e (C x)) :=
    fun e x => upA_eq S μ f e x (C x) (evZ_C _ _ _).symm
  have pull : ∀ (e : Fin 5 → ℕ) (P Q : F), evZ S μ (upP f e (P * Q)) = evZ S μ P * evZ S μ (upP f e Q) := fun e P Q => by simp only [upP, map_mul]; ring
  obtain ⟨t, k, e1, e2⟩ := addN_eq s (Bool.rec s' (Bool.rec true false s') neg)
    (upA S (f 0) (f 1) (f 2) (f 3) (f 4) (h.g 0) (h.g 1) (h.g 2) (h.g 3) (h.g 4) (n * (h'.d / Nat.gcd h.d h'.d)))
    (upA S (f 0) (f 1) (f 2) (f 3) (f 4) (h'.g 0) (h'.g 1) (h'.g 2) (h'.g 3) (h'.g 4) (n' * (h.d / Nat.gcd h.d h'.d)))
    fun s n => mkf s n (h.d * (h'.d / Nat.gcd h.d h'.d)) (f 0) (f 1) (f 2) (f 3) (f 4)
  refine ⟨t, k, ?_, ?_⟩
  · rw [mkf_eq] at e1
    refine Eq.trans ?_ e1
    simp only [addR, force_eq, mx_eq]
    rfl
  · rw [e2, sgn_mul, up, up]
    have e3 : evZ S μ (addH m h h').P = evZ S μ (upP f h.g (h.P * C (h'.d / Nat.gcd h.d h'.d))) + evZ S μ m * evZ S μ (upP f h'.g (h'.P * C (h.d / Nat.gcd h.d h'.d))) := by
      rw [← map_mul, ← map_add]; rfl
    rw [e3, pull, pull, hm, ← hn, ← hn', C_mul, C_mul, pull, pull, evZ_C, evZ_C]
    ring

theorem is_mul {S : Sh} {μ : ℤ} {x y : PR} {h h' : Hm} (hx : Is S μ x h) (hy : Is S μ y h') :
    Is S μ (mulR x y) ⟨h.P * h'.P, h.d * h'.d, fun i => h.g i + h'.g i⟩ := by
  obtain ⟨s, n, rfl, hn⟩ := hx
  obtain ⟨s', n', rfl, hn'⟩ := hy
  refine ⟨Bool.rec s' (Bool.rec true false s') s, n * n', ?_, ?_⟩
  · simp only [mulR, mkf_eq]; rfl
  · rw [sgn_mul, map_mul, ← hn, ← hn']; push_cast; ring

/-- `-1`, or `1` for the evaluation without signs. -/
def mu (ab : Bool) : ℤ := bif ab then 1 else -1

theorem mu_eq (ab : Bool) : mu ab = sgn (Bool.rec true false ab) := by cases ab <;> rfl

theorem is_var (S : Sh) (μ : ℤ) (i : ℕ) : Is S μ (evV S i) (hom (.v i)) := by
  by_cases h : i < 5
  · have e : hom (.v i) = ⟨X (Fin.castSucc ⟨i, h⟩), 1, Pi.single ⟨i, h⟩ 1⟩ := by rw [hom, dite_eq_left h]
    rw [e]
    refine ⟨false, 2 ^ S.f ⟨i, h⟩, ?_, ?_⟩
    · interval_cases i <;> · simp only [evV, mkf_eq]; rfl
    · rw [evZ_X, ptZ_cast]; simp [sgn]
  · have e : hom (.v i) = ⟨0, 0, 0⟩ := by rw [hom, dite_eq_right h]
    rw [e]
    refine ⟨false, 0, ?_, by simp⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 5 := ⟨i - 5, by omega⟩
    rfl

/-- The evaluation gives a value of `hom e`. -/
theorem is_ev (S : Sh) (ab : Bool) : ∀ e : Ex, Is S (mu ab) (ev S ab e) (hom e)
  | .c (.ofNat n) d => ⟨false, n, rfl, by simp [hom, sgn]⟩
  | .c (.negSucc n) d => ⟨Bool.rec true false ab, n + 1, rfl, by rw [hom, map_mul, evZ_X, evZ_C, ptZ_five, mu_eq]⟩
  | .v i => is_var S _ i
  | .add a b => is_add (is_ev S ab a) (is_ev S ab b) false (by simp [sgn])
  | .sub a b => is_add (is_ev S ab a) (is_ev S ab b) (m := X 5) (Bool.rec (motive := fun _ => Bool) true false ab) (by rw [evZ_X, ptZ_five, mu_eq])
  | .mul a b => by
    have h : ev S ab (.mul a b) = Bool.rec (mulR (ev S ab a) (ev S ab b)) pz (or (isZ a) (isZ b)) := rfl
    rw [h]
    rcases hb : or (isZ a) (isZ b) with _ | _
    · rw [hom, hb, ite_eq_right Bool.false_ne_true]
      exact is_mul (is_ev S ab a) (is_ev S ab b)
    · rw [hom, hb, ite_eq_left rfl]
      exact ⟨false, 0, rfl, by simp⟩

/-! ## The degrees -/

theorem deg_J (i j : Fin 5) (n : ℕ) : degreeOf j.castSucc ((1 + X i.castSucc : F) ^ n) ≤ if j = i then n else 0 := by
  refine (degreeOf_pow_le _ _ _).trans ?_
  have h : degreeOf j.castSucc (1 + X i.castSucc : F) ≤ if j = i then 1 else 0 := by
    refine (degreeOf_add_le _ _ _).trans ?_
    rw [show (1 : F) = C 1 from rfl, degreeOf_C, degreeOf_X]
    simp [Fin.castSucc_inj]
  split_ifs at h ⊢ with h1
  · exact (Nat.mul_le_mul_left n h).trans (by omega)
  · rw [Nat.le_zero.1 h]; simp

theorem deg_upP {f e : Fin 5 → ℕ} (hf : ∀ i, e i ≤ f i) {P : F} (hP : ∀ i : Fin 5, degreeOf i.castSucc P ≤ e i) (j : Fin 5) :
    degreeOf j.castSucc (upP f e P) ≤ f j := by
  refine (degreeOf_mul_le _ _ _).trans ?_
  have h1 := (degreeOf_prod_le j.castSucc univ fun i : Fin 5 => (1 + X i.castSucc : F) ^ (f i - e i)).trans (sum_le_sum fun i _ => deg_J i j (f i - e i))
  rw [sum_ite_eq univ j, ite_eq_left (mem_univ j)] at h1
  have := hP j; have := hf j
  omega

theorem deg_mul_C {P : F} {n k : ℕ} {i : Fin 6} (h : degreeOf i P ≤ k) : degreeOf i (P * C n) ≤ k := by
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_C]; simpa using h

theorem deg_addH {m : F} (hm : ∀ i : Fin 5, degreeOf i.castSucc m = 0) {x y : Hm} (hx : ∀ i : Fin 5, degreeOf i.castSucc x.P ≤ x.g i)
    (hy : ∀ i : Fin 5, degreeOf i.castSucc y.P ≤ y.g i) (i : Fin 5) : degreeOf i.castSucc (addH m x y).P ≤ (addH m x y).g i := by
  refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
  · exact deg_upP (fun i => le_max_left _ _) (fun i => deg_mul_C (hx i)) i
  · refine (degreeOf_mul_le _ _ _).trans ?_
    rw [hm, zero_add]
    exact deg_upP (fun i => le_max_right _ _) (fun i => deg_mul_C (hy i)) i

theorem deg_X5 (i : Fin 5) : degreeOf i.castSucc (X 5 : F) = 0 := by
  rw [degreeOf_X]
  refine ite_eq_right fun h => ?_
  have := congrArg Fin.val h
  simp at this
  omega

theorem deg_hom : ∀ (e : Ex) (i : Fin 5), degreeOf i.castSucc (hom e).P ≤ (hom e).g i
  | .c (.ofNat n) d, i => by rw [hom, degreeOf_C]; exact Nat.zero_le _
  | .c (.negSucc n) d, i => by rw [hom]; exact deg_mul_C (by rw [deg_X5]; exact Nat.zero_le _)
  | .v j, i => by
    rw [hom]
    split_ifs with h
    · change degreeOf i.castSucc (X (Fin.castSucc ⟨j, h⟩) : F) ≤ (Pi.single (⟨j, h⟩ : Fin 5) 1 : Fin 5 → ℕ) i
      rw [degreeOf_X]
      by_cases h1 : i = ⟨j, h⟩
      · subst h1; simp
      · rw [ite_eq_right fun h2 => h1 (Fin.castSucc_injective _ h2)]; exact Nat.zero_le _
    · simp
  | .add a b, i => deg_addH (fun i => by rw [show (1 : F) = C 1 from rfl, degreeOf_C]) (deg_hom a) (deg_hom b) i
  | .sub a b, i => deg_addH deg_X5 (deg_hom a) (deg_hom b) i
  | .mul a b, i => by
    rw [hom]
    split_ifs
    · simp
    · exact (degreeOf_mul_le _ _ _).trans (add_le_add (deg_hom a i) (deg_hom b i))

/-! ## The real value -/

/-- The point `(v / (1 - v), -1)`. -/
noncomputable def ptR (y : Fin 5 → ℝ) : Fin 6 → ℝ := ![y 0, y 1, y 2, y 3, y 4, -1]

theorem ptR_cast (y : Fin 5 → ℝ) (i : Fin 5) : ptR y i.castSucc = y i := by fin_cases i <;> rfl

/-- The value at a real point. -/
noncomputable def evR (y : Fin 5 → ℝ) : F →+* ℝ := eval₂Hom (Nat.castRingHom ℝ) (ptR y)

theorem evR_X (y : Fin 5 → ℝ) (i : Fin 6) : evR y (X i) = ptR y i := eval₂Hom_X' _ _ _

theorem evR_C (y : Fin 5 → ℝ) (n : ℕ) : evR y (C n) = n := eval₂Hom_C _ _ _

/-- `Π (1 - v i) ^ g i` -/
def wR (v : ℕ → ℝ) (g : Fin 5 → ℕ) : ℝ := ∏ i : Fin 5, (1 - v i) ^ g i

/-- `v / (1 - v)` -/
noncomputable def yR (v : ℕ → ℝ) : Fin 5 → ℝ := fun i => v i / (1 - v i)

theorem evR_upP {v : ℕ → ℝ} (hv : ∀ i : Fin 5, v i < 1) {f e : Fin 5 → ℕ} (hf : ∀ i, e i ≤ f i) (P : F) : evR (yR v) (upP f e P) * wR v f = evR (yR v) P * wR v e := by
  have h1 : ∀ i : Fin 5, evR (yR v) ((1 + X i.castSucc) ^ (f i - e i)) * (1 - v i) ^ f i = (1 - v i) ^ e i := fun i => by
    have h2 : 1 - v i ≠ 0 := (sub_pos.2 (hv i)).ne'
    rw [map_pow, map_add, map_one, evR_X, ptR_cast, yR]
    have h3 : 1 + v i / (1 - v i) = (1 - v i)⁻¹ := by field_simp; ring
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hf i)
    rw [h3, hk, Nat.add_sub_cancel_left, pow_add, inv_pow]
    field_simp
  rw [upP, map_mul, map_prod, mul_assoc, wR, ← prod_mul_distrib, prod_congr rfl fun i _ => h1 i]
  rfl

theorem isZ_re {e : Ex} (h : isZ e = true) (v : ℕ → ℝ) : e.re v = 0 := by
  cases e with
  | c n d =>
    cases n with
    | ofNat n =>
      have : n = 0 := Nat.eq_of_beq_eq_true h
      subst this; simp [Ex.re]
    | negSucc n => exact absurd h Bool.false_ne_true
  | _ => exact absurd h Bool.false_ne_true

theorem re_addH {v : ℕ → ℝ} (hv : ∀ i : Fin 5, v i < 1) {m : F} {x y : Hm} {r r' : ℝ} (hx : x.d ≠ 0 → evR (yR v) x.P * wR v x.g = x.d * r)
    (hy : y.d ≠ 0 → evR (yR v) y.P * wR v y.g = y.d * r') (hd : (addH m x y).d ≠ 0) :
    evR (yR v) (addH m x y).P * wR v (addH m x y).g = (addH m x y).d * (r + evR (yR v) m * r') := by
  have h1 : x.d ≠ 0 := fun h => hd (by simp [addH, h])
  have h2 : y.d ≠ 0 := fun h => hd (by simp [addH, h])
  have e1 := evR_upP hv (e := x.g) (f := fun i => max (x.g i) (y.g i)) (fun i => le_max_left _ _) (x.P * C (y.d / Nat.gcd x.d y.d))
  have e2 := evR_upP hv (e := y.g) (f := fun i => max (x.g i) (y.g i)) (fun i => le_max_right _ _) (y.P * C (x.d / Nat.gcd x.d y.d))
  have e3 : x.d * (y.d / Nat.gcd x.d y.d) = y.d * (x.d / Nat.gcd x.d y.d) := by
    rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _), ← Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _), mul_comm]
  have e3' : (x.d : ℝ) * (y.d / Nat.gcd x.d y.d : ℕ) = y.d * (x.d / Nat.gcd x.d y.d : ℕ) := by exact_mod_cast e3
  rw [map_mul, evR_C] at e1 e2
  have k1 := hx h1
  have k2 := hy h2
  simp only [addH, map_add, map_mul (evR (yR v)) m, add_mul, mul_assoc, e1, e2]
  push_cast
  linear_combination ((y.d / Nat.gcd x.d y.d : ℕ) : ℝ) * k1 + evR (yR v) m * ((x.d / Nat.gcd x.d y.d : ℕ) : ℝ) * k2 - evR (yR v) m * r' * e3'

theorem wR_zero (v : ℕ → ℝ) : wR v 0 = 1 := by simp [wR]

/-- The value of an expression in terms of `hom e`. -/
theorem re_hom {v : ℕ → ℝ} (hv : ∀ i : Fin 5, v i < 1) : ∀ e : Ex, (hom e).d ≠ 0 → evR (yR v) (hom e).P * wR v (hom e).g = (hom e).d * e.re v
  | .c (.ofNat n) d, h => by
    simp only [hom] at h ⊢
    have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h
    rw [evR_C, wR_zero, Ex.re]; field_simp; simp
  | .c (.negSucc n) d, h => by
    simp only [hom] at h ⊢
    have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h
    rw [map_mul, evR_C, evR_X, wR_zero, Ex.re, Int.negSucc_eq]
    have e : ptR (yR v) 5 = -1 := rfl
    rw [e]; push_cast; field_simp
  | .v i, h => by
    by_cases hi : i < 5
    · have e : hom (.v i) = ⟨X (Fin.castSucc ⟨i, hi⟩), 1, Pi.single ⟨i, hi⟩ 1⟩ := by rw [hom, dite_eq_left hi]
      have h2 : 1 - v i ≠ 0 := (sub_pos.2 (hv ⟨i, hi⟩)).ne'
      rw [e, evR_X, ptR_cast, yR, Ex.re]
      have : wR v (Pi.single ⟨i, hi⟩ 1) = 1 - v i := by
        rw [wR, prod_eq_single_of_mem ⟨i, hi⟩ (mem_univ _) fun j _ hj => by rw [Pi.single_eq_of_ne hj, pow_zero], Pi.single_eq_same, pow_one]
      rw [this]; simp only [Nat.cast_one]; field_simp
    · exact absurd (by rw [hom, dite_eq_right hi]) h
  | .add a b, h => by
    have := re_addH hv (re_hom hv a) (re_hom hv b) h
    rw [map_one, one_mul] at this
    exact this
  | .sub a b, h => by
    have := re_addH hv (re_hom hv a) (re_hom hv b) h
    rw [evR_X, show ptR (yR v) 5 = -1 from rfl, neg_one_mul, ← sub_eq_add_neg] at this
    exact this
  | .mul a b, h => by
    rw [hom] at h ⊢
    rcases hb : or (isZ a) (isZ b) with _ | _
    · rw [hb, ite_eq_right Bool.false_ne_true] at h
      rw [ite_eq_right Bool.false_ne_true]
      have h1 := re_hom hv a fun h0 => h (by simp [h0])
      have h2 := re_hom hv b fun h0 => h (by simp [h0])
      have e : wR v (fun i => (hom a).g i + (hom b).g i) = wR v (hom a).g * wR v (hom b).g := by
        simp only [wR, pow_add, prod_mul_distrib]
      rw [Ex.re, map_mul, e]; push_cast
      linear_combination evR (yR v) (hom b).P * wR v (hom b).g * h1 + (hom a).d * a.re v * h2
    · rw [ite_eq_left rfl]
      have : a.re v * b.re v = 0 := by
        rcases Bool.or_eq_true_iff.1 hb with h1 | h1
        · rw [isZ_re h1, zero_mul]
        · rw [isZ_re h1, mul_zero]
      rw [Ex.re, this]; simp

end PowersFive.Low.Corner
