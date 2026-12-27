/-!
# The checker for the certificate of Lemma 3.12 (no Mathlib)

Natural numbers only. `D = 1000` is the denominator of the slope, `R = 10^7` the denominator of the multipliers, and
`Om = 10^8` is added to the multipliers `ω` to make them nonnegative.
-/

namespace Turan5.Small

/-- Four natural numbers. -/
structure V4 where
  (a b c d : Nat)

/-- Tables of the values of a function of `n` atoms. -/
def Ten : Nat → Type
  | 0 => Nat
  | n + 1 => Ten n × Ten n × Ten n × Ten n

/-- `a x + b y + c z + d w`, entry by entry. -/
def comb : (n : Nat) → V4 → Ten n → Ten n → Ten n → Ten n → Ten n
  | 0, v, x, y, z, w =>
    Nat.add (Nat.add (Nat.mul v.a x) (Nat.mul v.b y)) (Nat.add (Nat.mul v.c z) (Nat.mul v.d w))
  | n + 1, v, x, y, z, w =>
    (comb n v x.1 y.1 z.1 w.1, comb n v x.2.1 y.2.1 z.2.1 w.2.1,
      comb n v x.2.2.1 y.2.2.1 z.2.2.1 w.2.2.1, comb n v x.2.2.2 y.2.2.2 z.2.2.2 w.2.2.2)

/-- All values of the `n`-linear form with the table `t` at vectors of the list `vs` are smaller than `B`. -/
def chk (vs : List V4) (B : Nat) : (n : Nat) → Ten n → Bool
  | 0, t => Nat.blt t B
  | n + 1, t => vs.all fun v => chk vs B n (comb n v t.1 t.2.1 t.2.2.1 t.2.2.2)

/-- The table of a function that depends only on the numbers `c0, …, c3` of entries in the four atoms. -/
def tabC (val : Nat → Nat → Nat → Nat → Nat) : (n : Nat) → Nat → Nat → Nat → Nat → Ten n
  | 0, c0, c1, c2, c3 => val c0 c1 c2 c3
  | n + 1, c0, c1, c2, c3 =>
    (tabC val n (Nat.succ c0) c1 c2 c3, tabC val n c0 (Nat.succ c1) c2 c3,
      tabC val n c0 c1 (Nat.succ c2) c3, tabC val n c0 c1 c2 (Nat.succ c3))

/-- Field `i` (32 bits) of `x`. The multiplier of a quadruple with `c1, c2, c3` entries in the atoms `1, 2, 3` is in the
field `c1 + 5 c2 + 25 c3`. -/
def fld (x i : Nat) : Nat := Nat.mod (Nat.shiftRight x (Nat.mul 32 i)) 4294967296

/-- A simplex with its multipliers: slope `k / 1000`, vertices `vs` with the common denominator `s`,
`w = R ω + Om`, and the packed multipliers `x1`, `x2` of the two rows. -/
structure Leaf where
  (k s : Nat) (vs : List V4) (w : V4) (x1 x2 : Nat)

/-- `405 D R` times the dual coefficient, plus `200 D Om`. -/
def Leaf.val (L : Leaf) (c0 c1 c2 c3 : Nat) : Nat :=
  let q := Nat.add c1 (Nat.add (Nat.mul 5 c2) (Nat.mul 25 c3))
  let om := Nat.add (Nat.add (Nat.mul c0 L.w.a) (Nat.mul c1 L.w.b)) (Nat.add (Nat.mul c2 L.w.c) (Nat.mul c3 L.w.d))
  let a0 := Nat.mul c0 (fld L.x1 q)
  let a1 := Nat.mul c1 (fld L.x1 (Nat.sub q 1))
  let a2 := Nat.mul c2 (fld L.x1 (Nat.sub q 5))
  let a3 := Nat.mul c3 (fld L.x1 (Nat.sub q 25))
  let b0 := Nat.mul c0 (fld L.x2 q)
  let b1 := Nat.mul c1 (fld L.x2 (Nat.sub q 1))
  let b2 := Nat.mul c2 (fld L.x2 (Nat.sub q 5))
  let b3 := Nat.mul c3 (fld L.x2 (Nat.sub q 25))
  Nat.add
    (Nat.add (Nat.mul 40000 om)
      (Nat.mul 81 (Nat.add (Nat.mul 1000 (Nat.add (Nat.add a0 a1) b3)) (Nat.mul L.k b1))))
    (Nat.mul (cond (and (Nat.blt 0 (Nat.add c2 c3)) (Nat.blt 0 (Nat.add c0 c2))) 81 0)
      (Nat.sub 550000000000
        (Nat.add (Nat.mul 1000 (Nat.add (Nat.add om (Nat.add (Nat.add a0 a1) (Nat.add a2 a3))) (Nat.add b2 b3)))
          (Nat.mul L.k (Nat.add b0 b1)))))

/-- The multipliers `ω` have absolute value at most `10`. -/
def Leaf.small (L : Leaf) : Bool :=
  and (and (Nat.ble L.w.a 200000000) (Nat.ble L.w.b 200000000)) (and (Nat.ble L.w.c 200000000) (Nat.ble L.w.d 200000000))

/-- The test for a simplex: the vertices are normalised, and the form is at most `40 / 81 - 1 / 2000` at all quintuples
of vertices. Here `21997975000000 = 405 D R (40 / 81 - 1 / 2000) + 200 D Om`. -/
def Leaf.check (L : Leaf) : Bool :=
  and (and (Nat.blt 0 L.s) L.small)
    (and (L.vs.all fun v => Nat.beq (Nat.add (Nat.add v.a v.b) (Nat.add v.c v.d)) L.s)
      (chk L.vs (Nat.mul 21997975000000 (Nat.pow L.s 5)) 5 (tabC L.val 5 0 0 0 0)))

end Turan5.Small
