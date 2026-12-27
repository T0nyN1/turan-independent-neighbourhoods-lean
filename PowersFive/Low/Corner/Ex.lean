import PowersFive.Low.Kron

/-!
# Polynomial inequalities on `[0, 1] ^ 5` by one kernel computation

`Ex` are expressions with rational constants in the variables `v 0, …, v 4`, and `Ex.re e v` is the value at a real point.

**The test.** In the variables `y i = v i / (1 - v i)` an expression `e` is `P / (d Π (1 + y i) ^ g i)` with a polynomial `P` with integer coefficients. `ev` computes the
number `P (2 ^ s 0, …, 2 ^ s 4)`, the denominator `d` and the degrees `g`; with `ab = true` it computes a bound for the sum of the absolute values of the coefficients. If
the coefficients are smaller than `2 ^ (w - 1)` and the strides `s` belong to a box that contains all degrees, then the coefficients are the digits of the number in
base `2 ^ w`; so one bit test shows that all of them are nonnegative. In other words, all Bernstein coefficients of `e` are nonnegative.

**What a consumer uses:** `chkL D l = true` (by `decide +kernel`) and `re_nonneg`: then `0 ≤ e.re v` for all `e ∈ l` and all `v` in the box.
-/

namespace PowersFive.Low.Corner

/-! ## Expressions and the kernel evaluation -/

/-- Expressions; `c n d` is the constant `n / d`. -/
inductive Ex | c (n : ℤ) (d : ℕ) | v (i : ℕ) | add (a b : Ex) | sub (a b : Ex) | mul (a b : Ex)

instance : Add Ex := ⟨Ex.add⟩
instance : Sub Ex := ⟨Ex.sub⟩
instance : Mul Ex := ⟨Ex.mul⟩

/-- The value at a real point. -/
noncomputable def Ex.re (v : ℕ → ℝ) : Ex → ℝ
  | .c n d => n / d
  | .v i => v i
  | .add a b => a.re v + b.re v
  | .sub a b => a.re v - b.re v
  | .mul a b => a.re v * b.re v

/-- The result: sign, absolute value, denominator, degrees. -/
inductive PR | mk (s : Bool) (n d e0 e1 e2 e3 e4 : ℕ)

/-- `k x`, but the kernel evaluates `x` first. -/
noncomputable def force {α : Type} (x : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k (nat_lit 0)) (fun n _ => k (Nat.succ n)) x

theorem force_eq {α : Type} (x : ℕ) (k : ℕ → α) : force x k = k x := by cases x <;> rfl

/-- Five shifts, in bits. -/
structure Sh where
  (s0 s1 s2 s3 s4 : ℕ)

/-- `x (1 + 2 ^ s) ^ k` -/
noncomputable def upk (s k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => force y fun y => Nat.add y (Nat.shiftLeft y s)) k

/-- Increase the degrees from `e` to `f`. -/
noncomputable def upA (S : Sh) (f0 f1 f2 f3 f4 e0 e1 e2 e3 e4 x : ℕ) : ℕ :=
  upk S.s4 (Nat.sub f4 e4) (upk S.s3 (Nat.sub f3 e3) (upk S.s2 (Nat.sub f2 e2) (upk S.s1 (Nat.sub f1 e1) (upk S.s0 (Nat.sub f0 e0) x))))

/-- The maximum. -/
def mx (a b : ℕ) : ℕ := Nat.add a (Nat.sub b a)

/-- The sum of two numbers with signs. -/
noncomputable def addN (s s' : Bool) (n n' : ℕ) (k : Bool → ℕ → PR) : PR :=
  Bool.rec (Bool.rec (k false (Nat.add n n')) (Bool.rec (k true (Nat.sub n' n)) (k false (Nat.sub n n')) (Nat.ble n' n)) s')
    (Bool.rec (Bool.rec (k false (Nat.sub n' n)) (k true (Nat.sub n n')) (Nat.ble n' n)) (k true (Nat.add n n')) s') s

/-- `PR.mk` with evaluated arguments. -/
noncomputable def mkf (s : Bool) (n d e0 e1 e2 e3 e4 : ℕ) : PR :=
  force n fun n => force d fun d => force e0 fun e0 => force e1 fun e1 => force e2 fun e2 => force e3 fun e3 => force e4 fun e4 => PR.mk s n d e0 e1 e2 e3 e4

/-- `x + y`, or `x - y` for `neg = true` -/
noncomputable def addR (S : Sh) (neg : Bool) (x y : PR) : PR :=
  PR.rec (fun s n d e0 e1 e2 e3 e4 => PR.rec (fun s' n' d' f0 f1 f2 f3 f4 =>
    force (Nat.gcd d d') fun g => force (Nat.div d' g) fun ka => force (Nat.div d g) fun kb =>
    force (mx e0 f0) fun m0 => force (mx e1 f1) fun m1 => force (mx e2 f2) fun m2 => force (mx e3 f3) fun m3 => force (mx e4 f4) fun m4 =>
    force (upA S m0 m1 m2 m3 m4 e0 e1 e2 e3 e4 (Nat.mul n ka)) fun na =>
    force (upA S m0 m1 m2 m3 m4 f0 f1 f2 f3 f4 (Nat.mul n' kb)) fun nb =>
    addN s (Bool.rec s' (Bool.rec true false s') neg) na nb fun s n => mkf s n (Nat.mul d ka) m0 m1 m2 m3 m4) y) x

/-- `x y` -/
noncomputable def mulR (x y : PR) : PR :=
  PR.rec (fun s n d e0 e1 e2 e3 e4 => PR.rec (fun s' n' d' f0 f1 f2 f3 f4 =>
    mkf (Bool.rec s' (Bool.rec true false s') s) (Nat.mul n n') (Nat.mul d d') (Nat.add e0 f0) (Nat.add e1 f1) (Nat.add e2 f2) (Nat.add e3 f3) (Nat.add e4 f4)) y) x

/-- Is this the constant `0`? -/
noncomputable def isZ (e : Ex) : Bool :=
  Ex.rec (motive := fun _ => Bool) (fun n _ => Int.rec (fun n => Nat.beq n 0) (fun _ => false) n) (fun _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false)
    (fun _ _ _ _ => false) e

/-- Zero with a correct denominator, and the value for a variable that is not allowed. -/
def pz : PR := PR.mk false 0 1 0 0 0 0 0
def pb : PR := PR.mk false 0 0 0 0 0 0 0

/-- A variable. -/
noncomputable def evV (S : Sh) (i : ℕ) : PR :=
  Nat.rec (motive := fun _ => PR) (mkf false (Nat.pow 2 S.s0) 1 1 0 0 0 0) (fun i _ => Nat.rec (motive := fun _ => PR) (mkf false (Nat.pow 2 S.s1) 1 0 1 0 0 0)
    (fun i _ => Nat.rec (motive := fun _ => PR) (mkf false (Nat.pow 2 S.s2) 1 0 0 1 0 0) (fun i _ => Nat.rec (motive := fun _ => PR)
      (mkf false (Nat.pow 2 S.s3) 1 0 0 0 1 0) (fun i _ => Nat.rec (motive := fun _ => PR) (mkf false (Nat.pow 2 S.s4) 1 0 0 0 0 1) (fun _ _ => pb) i) i) i) i) i

/-- The evaluation of an expression; without signs for `ab = true`. -/
noncomputable def ev (S : Sh) (ab : Bool) (e : Ex) : PR :=
  Ex.rec (motive := fun _ => PR)
    (fun n d => Int.rec (motive := fun _ => PR) (fun n => PR.mk false n d 0 0 0 0 0) (fun n => PR.mk (Bool.rec true false ab) (Nat.succ n) d 0 0 0 0 0) n)
    (fun i => evV S i) (fun _ _ x y => addR S false x y) (fun _ _ x y => addR S (Bool.rec true false ab) x y)
    (fun a b x y => Bool.rec (mulR x y) pz (or (isZ a) (isZ b))) e

/-- A box of degrees, and the number of bits for a digit. -/
structure Box where
  (w d0 d1 d2 d3 d4 : ℕ)

/-- The strides of a box. -/
def Box.sh (D : Box) : Sh :=
  ⟨D.w, D.w * (D.d0 + 1), D.w * ((D.d0 + 1) * (D.d1 + 1)), D.w * ((D.d0 + 1) * ((D.d1 + 1) * (D.d2 + 1))), D.w * ((D.d0 + 1) * ((D.d1 + 1) * ((D.d2 + 1) * (D.d3 + 1))))⟩

/-- The number of digits. -/
def Box.size (D : Box) : ℕ := (D.d0 + 1) * ((D.d1 + 1) * ((D.d2 + 1) * ((D.d3 + 1) * (D.d4 + 1))))

/-- The top bits of `n` digits. -/
def top (w n : ℕ) : ℕ := Nat.mul (Nat.pow 2 (Nat.pred w)) (Nat.div (Nat.pred (Nat.pow 2 (Nat.mul w n))) (Nat.pred (Nat.pow 2 w)))

/-- The final test: the degrees are in the box, the denominator is positive, the number is nonnegative and no top bit is set. -/
noncomputable def fin (D : Box) (S : Sh) (H N : ℕ) (x : PR) : Bool :=
  PR.rec (fun s n d e0 e1 e2 e3 e4 => and (and (and (and (Nat.ble 1 d) (Nat.ble e0 D.d0)) (Nat.ble e1 D.d1)) (and (Nat.ble e2 D.d2) (and (Nat.ble e3 D.d3) (Nat.ble e4 D.d4))))
    (and (Bool.rec true (Nat.beq n 0) s)
      (force (upA S D.d0 D.d1 D.d2 D.d3 D.d4 e0 e1 e2 e3 e4 n) fun n => and (Nat.ble (Nat.succ n) N) (Nat.beq (Nat.land n H) 0)))) x

/-- The sum of the absolute values of the coefficients is smaller than `2 ^ (w - 1)`. -/
noncomputable def nrm (D : Box) (x : PR) : Bool :=
  PR.rec (fun _ n _ e0 e1 e2 e3 e4 => Nat.ble (Nat.succ (upA ⟨0, 0, 0, 0, 0⟩ D.d0 D.d1 D.d2 D.d3 D.d4 e0 e1 e2 e3 e4 n)) (Nat.pow 2 (Nat.pred D.w))) x

/-- `f a` for all `a ∈ l`. -/
noncomputable def allB {α : Type} (l : List α) (f : α → Bool) : Bool := List.rec (motive := fun _ => Bool) true (fun a _ r => Bool.rec false r (f a)) l

/-- The test for a list of expressions. -/
noncomputable def chkL (D : Box) (l : List Ex) : Bool :=
  Sh.rec (motive := fun _ => Bool) (fun a b c d e => force a fun a => force b fun b => force c fun c => force d fun d => force e fun e => force (top D.w D.size) fun H =>
    force (Nat.pow 2 (Nat.mul D.w D.size)) fun N => and (Nat.ble 1 D.w) (allB l fun x => and (nrm D (ev ⟨0, 0, 0, 0, 0⟩ true x)) (fin D ⟨a, b, c, d, e⟩ H N (ev ⟨a, b, c, d, e⟩ false x)))) D.sh

end PowersFive.Low.Corner
