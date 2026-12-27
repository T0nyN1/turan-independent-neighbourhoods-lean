import Mathlib

/-!
# Nonnegative polynomials on the unit cube, checked by the kernel

A polynomial in one variable is a list of coefficients, a polynomial in three variables a nested list. `D` is a polynomial over `ℤ`
with a power of ten as denominator. If all coefficients of the homogeneous form `∑ cᵢⱼ xⁱ (1 - x)ʲ` are nonnegative (Bernstein), the
polynomial is nonnegative for `0 ≤ x ≤ 1`.
-/

namespace Powers.Band

section Generic

variable {R : Type}

def addL (f : R → R → R) : List R → List R → List R
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => f a b :: addL f l m

def mulL (f g : R → R → R) (z : R) : List R → List R → List R
  | [], _ => []
  | a :: l, m => match l with
    | [] => m.map (g a)
    | b :: l' => addL f (m.map (g a)) (z :: mulL f g z (b :: l') m)

/-- `(x + y) ^ n` -/
def binom : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => addL Nat.add (binom n ++ [0]) (0 :: binom n)

/-- The coefficients of `x ^ i y ^ (n - i)`, for `x + y = 1`. -/
def conv (f : R → R → R) (s : ℕ → R → R) (z : R) : List R → List R
  | [] => []
  | a :: l => addL f ((binom l.length).map fun n => s n a) (z :: conv f s z l)

/-- `∑ aᵢ x ^ i` -/
def evL (φ : R → ℝ) (x : ℝ) : List R → ℝ
  | [] => 0
  | a :: l => φ a + x * evL φ x l

/-- `∑ aᵢ x ^ i y ^ (n - i)` for a list of length `n + 1` -/
def hv (φ : R → ℝ) (x y : ℝ) : List R → ℝ
  | [] => 0
  | a :: l => φ a * y ^ l.length + x * hv φ x y l

variable {φ : R → ℝ} {f g : R → R → R} {s : ℕ → R → R} {z : R} {x y : ℝ}

theorem evL_addL (hf : ∀ a b, φ (f a b) = φ a + φ b) : ∀ l m : List R, evL φ x (addL f l m) = evL φ x l + evL φ x m
  | [], m => by simp [addL, evL]
  | a :: l, [] => by simp [addL, evL]
  | a :: l, b :: m => by simp only [addL, evL, hf, evL_addL hf l m]; ring

theorem evL_map {h : R → R} {c : ℝ} (hh : ∀ a, φ (h a) = c * φ a) : ∀ l : List R, evL φ x (l.map h) = c * evL φ x l
  | [] => by simp [evL]
  | a :: l => by simp only [List.map_cons, evL, hh, evL_map hh l]; ring

theorem evL_mulL (hf : ∀ a b, φ (f a b) = φ a + φ b) (hg : ∀ a b, φ (g a b) = φ a * φ b) (hz : φ z = 0) :
    ∀ l m : List R, evL φ x (mulL f g z l m) = evL φ x l * evL φ x m
  | [], m => by simp [mulL, evL]
  | [a], m => by simp only [mulL, evL, evL_map (hg a)]; ring
  | a :: b :: l, m => by
    have ih := evL_mulL hf hg hz (b :: l) m
    rw [mulL, evL_addL hf, evL_map (hg a), evL, hz, ih]
    simp only [evL]; ring

theorem length_addL : ∀ l m : List R, (addL f l m).length = max l.length m.length
  | [], m => by simp [addL]
  | a :: l, [] => by simp [addL]
  | a :: l, b :: m => by simp only [addL, List.length_cons, length_addL l m]; omega

theorem length_binom : ∀ n, (binom n).length = n + 1
  | 0 => rfl
  | n + 1 => by simp [binom, length_addL, length_binom n]

theorem length_conv : ∀ l : List R, (conv f s z l).length = l.length
  | [] => rfl
  | a :: l => by simp [conv, length_addL, length_binom, length_conv l]

theorem hv_addL (hf : ∀ a b, φ (f a b) = φ a + φ b) : ∀ l m : List R, l.length = m.length → hv φ x y (addL f l m) = hv φ x y l + hv φ x y m
  | [], m, h => by
    have : m = [] := List.length_eq_zero_iff.1 h.symm
    subst this; simp [addL, hv]
  | a :: l, [], h => by simp at h
  | a :: l, b :: m, h => by
    have h' : l.length = m.length := by simpa using h
    simp only [addL, hv, hf, hv_addL hf l m h', length_addL, h', max_self]; ring

theorem hv_append_zero (hz : φ z = 0) : ∀ l : List R, hv φ x y (l ++ [z]) = y * hv φ x y l
  | [] => by simp [hv, hz]
  | a :: l => by
    simp only [List.cons_append, hv, hv_append_zero hz l, List.length_append, List.length_cons, List.length_nil]
    ring

theorem hv_binom : ∀ n, hv (fun n : ℕ => (n : ℝ)) x y (binom n) = (x + y) ^ n
  | 0 => by simp [binom, hv]
  | n + 1 => by
    rw [binom, hv_addL (fun a b => by push_cast [Nat.add_eq]; ring) _ _ (by simp), hv_append_zero (by simp), hv, hv_binom n]
    push_cast; ring

theorem hv_map (hs : ∀ n a, φ (s n a) = n * φ a) (a : R) : ∀ l : List ℕ,
    hv φ x y (l.map fun n => s n a) = hv (fun n : ℕ => (n : ℝ)) x y l * φ a
  | [] => by simp [hv]
  | n :: l => by simp only [List.map_cons, hv, hs, hv_map hs a l, List.length_map]; ring

theorem hv_conv (hf : ∀ a b, φ (f a b) = φ a + φ b) (hs : ∀ n a, φ (s n a) = n * φ a) (hz : φ z = 0) (hxy : x + y = 1) :
    ∀ l : List R, hv φ x y (conv f s z l) = evL φ x l
  | [] => rfl
  | a :: l => by
    rw [conv, hv_addL hf _ _ (by simp [length_binom, length_conv]), hv_map hs, hv_binom, hxy, hv, hz, hv_conv hf hs hz hxy l, evL]
    ring

theorem hv_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) : ∀ l : List R, (∀ a ∈ l, 0 ≤ φ a) → 0 ≤ hv φ x y l
  | [], _ => le_rfl
  | a :: l, h => add_nonneg (mul_nonneg (h a (by simp)) (by positivity)) (mul_nonneg hx (hv_nonneg hx hy l fun b hb => h b (by simp [hb])))

theorem evL_nonneg (hf : ∀ a b, φ (f a b) = φ a + φ b) (hs : ∀ n a, φ (s n a) = n * φ a) (hz : φ z = 0) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    {l : List R} (h : ∀ a ∈ conv f s z l, 0 ≤ φ a) : 0 ≤ evL φ x l := by
  rw [← hv_conv (y := 1 - x) hf hs hz (by ring) l]
  exact hv_nonneg hx (by linarith) _ h

end Generic

/-! ## Three variables -/

abbrev P1 := List ℤ
abbrev P2 := List P1
abbrev P3 := List P2

def add1 : P1 → P1 → P1 := addL Int.add
def add2 : P2 → P2 → P2 := addL add1
def add3 : P3 → P3 → P3 := addL add2
def mul1 : P1 → P1 → P1 := mulL Int.add Int.mul 0
def mul2 : P2 → P2 → P2 := mulL add1 mul1 []
def mul3 : P3 → P3 → P3 := mulL add2 mul2 []
def s0 (n : ℕ) (a : ℤ) : ℤ := Int.mul (Int.ofNat n) a
def s1 (n : ℕ) : P1 → P1 := List.map (s0 n)
def s2 (n : ℕ) : P2 → P2 := List.map (s1 n)
def s3 (n : ℕ) : P3 → P3 := List.map (s2 n)
def neg3 : P3 → P3 := List.map (List.map (List.map Int.neg))

def pos0 : ℤ → Bool
  | .ofNat _ => true
  | .negSucc _ => false
def pos1 (l : P1) : Bool := (conv Int.add s0 0 l).all pos0
def pos2 (l : P2) : Bool := (conv add1 s1 [] l).all pos1
def pos3 (l : P3) : Bool := (conv add2 s2 [] l).all pos2

noncomputable def ev0 (a : ℤ) : ℝ := a
noncomputable def ev1 (z : ℝ) : P1 → ℝ := evL ev0 z
noncomputable def ev2 (y z : ℝ) : P2 → ℝ := evL (ev1 z) y
noncomputable def ev3 (x y z : ℝ) : P3 → ℝ := evL (ev2 y z) x

variable {x y z : ℝ}

theorem ev0_add (a b : ℤ) : ev0 (Int.add a b) = ev0 a + ev0 b := Int.cast_add a b
theorem ev0_mul (a b : ℤ) : ev0 (Int.mul a b) = ev0 a * ev0 b := Int.cast_mul a b
theorem ev0_zero : ev0 0 = 0 := Int.cast_zero
theorem ev0_s (n : ℕ) (a : ℤ) : ev0 (s0 n a) = n * ev0 a := by
  unfold s0; rw [ev0_mul]; simp [ev0]
theorem ev1_add (a b : P1) : ev1 z (add1 a b) = ev1 z a + ev1 z b := evL_addL ev0_add a b
theorem ev1_mul (a b : P1) : ev1 z (mul1 a b) = ev1 z a * ev1 z b := evL_mulL ev0_add ev0_mul ev0_zero a b
theorem ev1_s (n : ℕ) (a : P1) : ev1 z (s1 n a) = n * ev1 z a := evL_map (ev0_s n) a
theorem ev2_add (a b : P2) : ev2 y z (add2 a b) = ev2 y z a + ev2 y z b := evL_addL ev1_add a b
theorem ev2_mul (a b : P2) : ev2 y z (mul2 a b) = ev2 y z a * ev2 y z b := evL_mulL ev1_add ev1_mul rfl a b
theorem ev2_s (n : ℕ) (a : P2) : ev2 y z (s2 n a) = n * ev2 y z a := evL_map (ev1_s n) a
theorem ev3_add (a b : P3) : ev3 x y z (add3 a b) = ev3 x y z a + ev3 x y z b := evL_addL ev2_add a b
theorem ev3_mul (a b : P3) : ev3 x y z (mul3 a b) = ev3 x y z a * ev3 x y z b := evL_mulL ev2_add ev2_mul rfl a b
theorem ev3_s (n : ℕ) (a : P3) : ev3 x y z (s3 n a) = n * ev3 x y z a := evL_map (ev2_s n) a
theorem ev3_neg (a : P3) : ev3 x y z (neg3 a) = -ev3 x y z a := by
  have h0 : ∀ a : ℤ, ev0 (Int.neg a) = -1 * ev0 a := fun a => by
    have : ev0 (Int.neg a) = -ev0 a := Int.cast_neg a
    rw [this]; ring
  have := evL_map (φ := ev2 y z) (x := x) (c := -1) (fun a => evL_map (φ := ev1 z) (x := y) (fun a => evL_map (φ := ev0) (x := z) h0 a) a) a
  rw [show ev3 x y z (neg3 a) = -1 * ev3 x y z a from this]; ring

theorem pos0_sound {a : ℤ} (h : pos0 a = true) : 0 ≤ ev0 a := by
  cases a with
  | ofNat n => simp [ev0]
  | negSucc n => simp [pos0] at h
theorem pos1_sound (h0 : 0 ≤ z) (h1 : z ≤ 1) {l : P1} (h : pos1 l = true) : 0 ≤ ev1 z l :=
  evL_nonneg ev0_add ev0_s ev0_zero h0 h1 fun a ha => pos0_sound (List.all_eq_true.1 h a ha)
theorem pos2_sound (h0 : 0 ≤ z) (h1 : z ≤ 1) (h2 : 0 ≤ y) (h3 : y ≤ 1) {l : P2} (h : pos2 l = true) : 0 ≤ ev2 y z l :=
  evL_nonneg ev1_add ev1_s rfl h2 h3 fun a ha => pos1_sound h0 h1 (List.all_eq_true.1 h a ha)
theorem pos3_sound (h0 : 0 ≤ z) (h1 : z ≤ 1) (h2 : 0 ≤ y) (h3 : y ≤ 1) (h4 : 0 ≤ x) (h5 : x ≤ 1) {l : P3} (h : pos3 l = true) :
    0 ≤ ev3 x y z l :=
  evL_nonneg ev2_add ev2_s rfl h4 h5 fun a ha => pos2_sound h0 h1 h2 h3 (List.all_eq_true.1 h a ha)

/-! ## Denominators -/

/-- The polynomial `c / 10 ^ k`. -/
structure D where
  k : ℕ
  c : P3

def D.add (p q : D) : D :=
  if Nat.beq p.k q.k then ⟨p.k, add3 p.c q.c⟩
  else if Nat.ble p.k q.k then ⟨q.k, add3 (s3 (10 ^ (q.k - p.k)) p.c) q.c⟩
  else ⟨p.k, add3 p.c (s3 (10 ^ (p.k - q.k)) q.c)⟩
def D.neg (p : D) : D := ⟨p.k, neg3 p.c⟩
def D.sub (p q : D) : D := D.add p (D.neg q)
def D.mul (p q : D) : D := ⟨p.k + q.k, mul3 p.c q.c⟩

instance : Add D := ⟨D.add⟩
instance : Sub D := ⟨D.sub⟩
instance : Mul D := ⟨D.mul⟩

/-- The constant `n / 10 ^ k`. -/
def cst (n k : ℕ) : D := ⟨k, [[[Int.ofNat n]]]⟩

/-- `m / 10 ^ k` at `0` and `n / 10 ^ k` at `1`, linear in the first, second or third variable -/
def linX (k m n : ℕ) : D := ⟨k, [[[Int.ofNat m]], [[Int.sub (Int.ofNat n) (Int.ofNat m)]]]⟩
def linY (k m n : ℕ) : D := ⟨k, [[[Int.ofNat m], [Int.sub (Int.ofNat n) (Int.ofNat m)]]]⟩
def linZ (k m n : ℕ) : D := ⟨k, [[[Int.ofNat m, Int.sub (Int.ofNat n) (Int.ofNat m)]]]⟩

noncomputable def val (x y z : ℝ) (p : D) : ℝ := ev3 x y z p.c / 10 ^ p.k

theorem val_add (p q : D) : val x y z (p + q) = val x y z p + val x y z q := by
  change val x y z (D.add p q) = _
  unfold D.add
  split_ifs with h1 h2
  · have h : p.k = q.k := Nat.eq_of_beq_eq_true h1
    simp only [val, ev3_add, h]; ring
  · have h : p.k ≤ q.k := Nat.le_of_ble_eq_true h2
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    have h3 : q.k - p.k = d := by omega
    simp only [val, ev3_add, ev3_s, h3]
    rw [hd, pow_add]; push_cast; field_simp
  · have h : q.k ≤ p.k := by
      by_contra h3
      exact h2 (by rw [Nat.ble_eq]; omega)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    have h3 : p.k - q.k = d := by omega
    simp only [val, ev3_add, ev3_s, h3]
    rw [hd, pow_add]; push_cast; field_simp

theorem val_sub (p q : D) : val x y z (p - q) = val x y z p - val x y z q := by
  change val x y z (p + D.neg q) = _
  rw [val_add]
  have : val x y z (D.neg q) = -val x y z q := by simp only [val, D.neg, ev3_neg]; ring
  rw [this]; ring

theorem val_mul (p q : D) : val x y z (p * q) = val x y z p * val x y z q := by
  change val x y z (D.mul p q) = _
  simp only [val, D.mul, ev3_mul, pow_add]
  field_simp

theorem val_cst (n k : ℕ) : val x y z (cst n k) = n / 10 ^ k := by
  simp [val, cst, ev3, ev2, ev1, ev0, evL]

theorem val_linX (k m n : ℕ) : val x y z (linX k m n) = (m + x * ((n : ℝ) - m)) / 10 ^ k := by
  have h : ev0 (Int.sub (Int.ofNat n) (Int.ofNat m)) = (n : ℝ) - m := by
    change (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) = _; push_cast; ring
  simp only [val, linX, ev3, ev2, ev1, evL, h]; simp [ev0]
theorem val_linY (k m n : ℕ) : val x y z (linY k m n) = (m + y * ((n : ℝ) - m)) / 10 ^ k := by
  have h : ev0 (Int.sub (Int.ofNat n) (Int.ofNat m)) = (n : ℝ) - m := by
    change (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) = _; push_cast; ring
  simp only [val, linY, ev3, ev2, ev1, evL, h]; simp [ev0]
theorem val_linZ (k m n : ℕ) : val x y z (linZ k m n) = (m + z * ((n : ℝ) - m)) / 10 ^ k := by
  have h : ev0 (Int.sub (Int.ofNat n) (Int.ofNat m)) = (n : ℝ) - m := by
    change (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) = _; push_cast; ring
  simp only [val, linZ, ev3, ev2, ev1, evL, h]; simp [ev0]

/-- All Bernstein coefficients are nonnegative. -/
def D.pos (p : D) : Bool := pos3 p.c

theorem D.pos_sound {p : D} (h : p.pos = true) (h0 : 0 ≤ x) (h1 : x ≤ 1) (h2 : 0 ≤ y) (h3 : y ≤ 1) (h4 : 0 ≤ z) (h5 : z ≤ 1) :
    0 ≤ val x y z p := div_nonneg (pos3_sound h4 h5 h2 h3 h0 h1 h) (by positivity)

end Powers.Band
