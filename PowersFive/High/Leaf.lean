import PowersFive.Dual
import Powers.Band.Check

/-!
# The checker for one box of part High: computation

A box is `[A₀, A₁) × [z₀, z₁) × [v₀, v₁)` for `10⁶ a`, `1024 ze` and `1024 v`, where `th = 1 + v (1000 - k) / k` and `kap = k / 1000`. The coordinate `x` of an interval `[x₀, x₁)`
is replaced by `t = (x - x₀) / (x₁ - x) ≥ 0`. A linear function of `x` with the values `f₀, f₁` at the end points is then `(f₀ + f₁ t) / (1 + t)`, so the coefficients `f₀, f₁`
stand for it, and a polynomial with nonnegative coefficients is nonnegative on the box (these are the Bernstein coefficients, times binomial coefficients).

A polynomial in the first variable is packed into one natural number: the value at `2 ^ 512`, modulo `2 ^ 5632`, so there is room for 11 signed coefficients. A polynomial in the
other two variables with such coefficients is a table (`T2`). The certificate is linear in the position of `p` between `P₀` and `P₁`, so all is computed at the two ends.
-/

namespace PowersFive.High

open Powers.Band (addL mulL)

/-! ## Packed numbers -/

/-- `2 ^ (512 * 11)` -/
def Wm : ℕ := 2 ^ 5632
/-- `Σ_{i < 11} 2 ^ (512 i)` -/
def H1 : ℕ := (2 ^ 5632 - 1) / (2 ^ 512 - 1)
def H : ℕ := 2 ^ 511 * H1

def ml (a b : ℕ) : ℕ := Nat.mod (Nat.mul a b) Wm
def ng (a : ℕ) : ℕ := Nat.sub Wm (Nat.mod a Wm)
def sb (a b : ℕ) : ℕ := Nat.add a (ng b)
/-- all coefficients replaced by their positive parts -/
def ps (a : ℕ) : ℕ :=
  Nat.land (Nat.mod (Nat.add a H) Wm) (Nat.mul (Nat.land (Nat.shiftRight (Nat.mod (Nat.add a H) Wm) 511) H1) (2 ^ 511 - 1))
def mx (a b : ℕ) : ℕ := Nat.add b (ps (sb a b))
/-- no coefficient is negative -/
def nn (a : ℕ) : Bool := Nat.beq (Nat.land (Nat.mod (Nat.add a H) Wm) H) H
/-- `x + y t` -/
def ln (x y : ℕ) : ℕ := Nat.add x (Nat.mul y (2 ^ 512))
def iz : ℤ → ℕ
  | .ofNat n => n
  | .negSucc n => Nat.sub Wm (n + 1)

/-- `(1 + t) ^ n` -/
def b1 : ℕ := (1 + 2 ^ 512) ^ 1
def b4 : ℕ := (1 + 2 ^ 512) ^ 4
def b5 : ℕ := (1 + 2 ^ 512) ^ 5
def b8 : ℕ := (1 + 2 ^ 512) ^ 8
def b10 : ℕ := (1 + 2 ^ 512) ^ 10

/-! ## Tables -/

abbrev T2 := List (List ℕ)

def aT : T2 → T2 → T2 := addL (addL Nat.add)
def mT : T2 → T2 → T2 := mulL (addL Nat.add) (mulL Nat.add ml 0) []
def sT (c : ℕ) (l : T2) : T2 := l.map (List.map (ml c))
def nT (l : T2) : T2 := l.map (List.map ng)
def nnT (l : T2) : Bool := l.all fun q => q.all nn
def sm (c : ℕ) (l : T2) : T2 := l.map (List.map (Nat.mul c))

/-- A table with two rows and two columns. -/
structure T4 where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def T4.t (x : T4) : T2 := [[x.a, x.b], [x.c, x.d]]
def T4.mx (x y : T4) : T4 := ⟨High.mx x.a y.a, High.mx x.b y.b, High.mx x.c y.c, High.mx x.d y.d⟩

/-! ## Data -/

/-- The constants of a part, in units of `10⁻⁵`. -/
structure Con where
  wJ : ℕ
  mu0 : ℕ
  mu1 : ℕ
  nu : ℕ
  Lam : List (List ℤ)

/-- One end of the interval for `p`: `100 p`, and the numbers `r₁, m₁, m₂, T`, linear in `a`, in units of `10⁻⁶`, packed. -/
structure End where
  P : ℕ
  r1 : ℕ
  m1 : ℕ
  m2 : ℕ
  T : ℕ

/-- The 35 types of 4-tuples. -/
def tab : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 0, 0, 4), (0, 0, 1, 3), (0, 0, 2, 2), (0, 0, 3, 1), (0, 0, 4, 0), (0, 1, 0, 3), (0, 1, 1, 2), (0, 1, 2, 1), (0, 1, 3, 0), (0, 2, 0, 2), (0, 2, 1, 1),
    (0, 2, 2, 0), (0, 3, 0, 1), (0, 3, 1, 0), (0, 4, 0, 0), (1, 0, 0, 3), (1, 0, 1, 2), (1, 0, 2, 1), (1, 0, 3, 0), (1, 1, 0, 2), (1, 1, 1, 1), (1, 1, 2, 0),
    (1, 2, 0, 1), (1, 2, 1, 0), (1, 3, 0, 0), (2, 0, 0, 2), (2, 0, 1, 1), (2, 0, 2, 0), (2, 1, 0, 1), (2, 1, 1, 0), (2, 2, 0, 0), (3, 0, 0, 1), (3, 0, 1, 0),
    (3, 1, 0, 0), (4, 0, 0, 0)]

/-! ## The bound for one type -/

/-- What is common to all types: `k`, `1000 - k`, `2 k q`, the numbers for `a` and `1 - a`, and the three tables in the last two variables. -/
structure Geo where
  k : ℕ
  q : ℕ
  D : ℕ
  a : ℕ
  b : ℕ
  q0 : ℕ
  q1 : T4
  q2 : T4

/-- A candidate for the multipliers: `2 k q (x - x')` and `2 k q y / 1000`, up to a factor `2`. Nothing about it has to be proved. -/
def cand (k q : ℕ) (g0 g1 g2 g3 : ℕ) (c : ℕ) : ℕ × ℕ :=
  match c with
  | 0 => (0, 0)
  | 1 => (0, ml (1000 * q) g0)
  | 2 => (0, ml (1000 * q) g1)
  | 3 => (0, ml (k * q) g2)
  | 4 => (0, ml (k * q) g3)
  | 5 => (ml (1000 * k * q) g0, 0)
  | 6 => (ml (1000 * k * q) g1, 0)
  | 7 => (ml (1000 * k * q) g2, 0)
  | 8 => (ml (1000 * k * q) g3, 0)
  | 9 => (sb (ml (1000 * k * q) g2) (ml (1000000 * k) (sb g2 g0)), ml (1000 * k) (sb g2 g0))
  | 10 => (sb (ml (1000 * k * q) g3) (ml (1000000 * k) (sb g3 g0)), ml (1000 * k) (sb g3 g0))
  | 11 => (sb (ml (1000 * k * q) g2) (ml (1000000 * k) (sb g2 g1)), ml (1000 * k) (sb g2 g1))
  | _ => (sb (ml (1000 * k * q) g3) (ml (1000000 * k) (sb g3 g1)), ml (1000 * k) (sb g3 g1))

/-- The smallest `z` for given `x - x'` and `y`. -/
def zed (free : Bool) (D s g xs y : ℕ) : ℕ := if free then ps (sb (ml D g) (Nat.add xs (ml s y))) else 0

def tab4 (G : Geo) (A C E : ℕ) : T4 :=
  ⟨Nat.add (ml A G.q0) (Nat.add (ml C G.q1.a) (ml E G.q2.a)), Nat.add (ml A G.q0) (Nat.add (ml C G.q1.b) (ml E G.q2.a)),
    Nat.add (ml A G.q0) (Nat.add (ml C G.q1.c) (ml E G.q2.c)), Nat.add (ml A G.q0) (Nat.add (ml C G.q1.d) (ml E G.q2.c))⟩

/-- The bound from given multipliers. `kl`, `hi`, `lo` belong to the piece. -/
def bnd (G : Geo) (cb hi lo xs y z0 z1 z2 z3 : ℕ) : T4 :=
  tab4 G (Nat.add (Nat.add cb (sb (ml (ps xs) hi) (ml (ps (ng xs)) lo))) (Nat.add (ml (Nat.add (ml G.k y) z0) G.a) (ml z3 G.b)))
    (ml (sb z1 (Nat.add z0 (ml G.k y))) G.b) (ml (sb (Nat.add (ml 1000 y) z2) z3) G.b)

/-- The bound for one type on one piece; `c` is the code of the candidates. -/
def piece2 (G : Geo) (fA fN : Bool) (cb hi lo g0 g1 g2 g3 xs y : ℕ) : T4 :=
  bnd G cb hi lo xs y (zed (!fA && !fN) G.D G.k g0 xs y) (zed (!fA) G.D G.k g1 xs y) (zed (!fN) G.D 1000 g2 xs y) (zed true G.D 1000 g3 xs y)

def piece (G : Geo) (fA fN : Bool) (cb hi lo g0 g1 g2 g3 c : ℕ) : T4 :=
  piece2 G fA fN cb hi lo g0 g1 g2 g3 (Nat.add (cand G.k G.q g0 g1 g2 g3 (c / 16)).1 (cand G.k G.q g0 g1 g2 g3 (c % 16)).1)
    (ps (Nat.add (cand G.k G.q g0 g1 g2 g3 (c / 16)).2 (cand G.k G.q g0 g1 g2 g3 (c % 16)).2))

/-- What is common to all types on one piece: slope, `10 ^ 35 p rh`, intercept, ends. -/
structure Pre where
  al : ℕ
  rh : ℕ
  be : ℕ
  hi : ℕ
  lo : ℕ

/-- `w`, `w'`: the numbers for the weighted edges, `g`: the gain, `co`: the coefficient of the power. -/
def onPiece (C : Con) (G : Geo) (fA fN : Bool) (gb g co w w' l0 l1 l2 l3 c : ℕ) (R : Pre) : T4 :=
  piece G fA fN (Nat.add (ml co R.be) gb) R.hi R.lo (Nat.add (Nat.add (ml co R.al) l0) (sb (ml C.mu0 R.rh) w)) (Nat.add (Nat.add (ml co R.al) l1) (sb (ml C.mu1 R.rh) w))
    (sb (Nat.add (ml co R.al) l2) (Nat.add w' g)) (sb (Nat.add (ml co R.al) l3) (Nat.add w' g)) c

def lam (L : List ℤ) (i : ℕ) : ℕ := ml (ml (iz (L.getD i 0)) (10 ^ 30)) b5

def typ (E : Bool) (C : Con) (G : Geo) (R0 R1 R2 : Pre) (w w' : List ℕ) (gb : ℕ) (L : List ℤ) (τ : ℕ × ℕ × ℕ × ℕ) (c : ℕ) : T4 :=
  let fA := Nat.beq (τ.2.2.1 + τ.2.2.2) 0
  let fN := Nat.beq (τ.2.1 + τ.2.2.2) 0
  let co := C.wJ + C.mu0 * τ.1 + C.mu1 * τ.2.1
  let f := onPiece C G fA fN (if E && fA then gb else 0) (if E && fA then ml (10 ^ 33) b5 else 0) co (w.getD (τ.1 + τ.2.1) 0) (w'.getD (τ.1 + τ.2.1) 0) (lam L 0) (lam L 1) (lam L 2) (lam L 3)
  T4.mx (T4.mx (f (c % 256) R0) (f (c / 256 % 256) R1)) (f (c / 65536 % 256) R2)

/-! ## The final inequality -/

/-- `Σ_τ mult τ u^τ M τ` -/
def horner (u0 u1 u2 u3 : T2) (M : ℕ → T2) : T2 :=
  let c2 (x0 x1 : T2) := aT (mT x0 u0) (mT x1 u1)
  let c3 (x0 x1 x2 : T2) := aT (mT x0 u0) (aT (mT x1 u1) (mT x2 u2))
  let c4 (x0 x1 x2 x3 : T2) := aT (aT (mT x0 u0) (mT x1 u1)) (aT (mT x2 u2) (mT x3 u3))
  let q0003 := c4 (sm 4 (M 15)) (sm 4 (M 5)) (sm 4 (M 1)) (M 0)
  let q0012 := c3 (sm 12 (M 16)) (sm 12 (M 6)) (sm 6 (M 2))
  let q0021 := c3 (sm 12 (M 17)) (sm 12 (M 7)) (sm 4 (M 3))
  let q0030 := c3 (sm 4 (M 18)) (sm 4 (M 8)) (M 4)
  let q0102 := c2 (sm 12 (M 19)) (sm 6 (M 9))
  let q0111 := c2 (sm 24 (M 20)) (sm 12 (M 10))
  let q0120 := c2 (sm 12 (M 21)) (sm 6 (M 11))
  let q0201 := c2 (sm 12 (M 22)) (sm 4 (M 12))
  let q0210 := c2 (sm 12 (M 23)) (sm 4 (M 13))
  let q0300 := c2 (sm 4 (M 24)) (M 14)
  let q1002 := mT (sm 6 (M 25)) u0
  let q1011 := mT (sm 12 (M 26)) u0
  let q1020 := mT (sm 6 (M 27)) u0
  let q1101 := mT (sm 12 (M 28)) u0
  let q1110 := mT (sm 12 (M 29)) u0
  let q1200 := mT (sm 6 (M 30)) u0
  let q2001 := mT (sm 4 (M 31)) u0
  let q2010 := mT (sm 4 (M 32)) u0
  let q2100 := mT (sm 4 (M 33)) u0
  let q3000 := mT (M 34) u0
  let q0002 := c4 q1002 q0102 q0012 q0003
  let q0011 := c3 q1011 q0111 q0021
  let q0020 := c3 q1020 q0120 q0030
  let q0101 := c2 q1101 q0201
  let q0110 := c2 q1110 q0210
  let q0200 := c2 q1200 q0300
  let q1001 := mT q2001 u0
  let q1010 := mT q2010 u0
  let q1100 := mT q2100 u0
  let q2000 := mT q3000 u0
  let q0001 := c4 q1001 q0101 q0011 q0002
  let q0010 := c3 q1010 q0110 q0020
  let q0100 := c2 q1100 q0200
  let q1000 := mT q2000 u0
  c4 q1000 q0100 q0010 q0001

def bb : T2 := [[1, 5, 10, 10, 5, 1], [5, 25, 50, 50, 25, 5], [10, 50, 100, 100, 50, 10], [10, 50, 100, 100, 50, 10], [5, 25, 50, 50, 25, 5], [1, 5, 10, 10, 5, 1]]
def bb4 : T2 := [[1, 4, 6, 4, 1], [4, 16, 24, 16, 4], [6, 24, 36, 24, 6], [4, 16, 24, 16, 4], [1, 4, 6, 4, 1]]

def half : ℕ := ln 500000 500000
def one : ℕ := ln 1000000 1000000
/-- `S = 2 k q k ^ 5 2 ^ 100` -/
def scal (G : Geo) : ℕ := G.D * G.k ^ 5 * 2 ^ 100

/-- `(2 b) ^ t a ^ (4 - t)` -/
def wts (a b : ℕ) : List ℕ :=
  let tb := ml 2 b
  [ml (ml a a) (ml a a), ml tb (ml a (ml a a)), ml (ml tb tb) (ml a a), ml (ml tb tb) (ml tb a), ml (ml tb tb) (ml tb tb)]

def Ms (E : Bool) (C : Con) (G : Geo) (R : End) (rh1 rh2 c n : ℕ) : T2 :=
  (typ E C G ⟨ml (10 ^ 24) (ml R.r1 b4), ml (10 ^ 22 * R.P) (ml rh1 b4), 0, G.b, 0⟩
    ⟨ml (10 ^ 24) (ml R.m1 b4), ml (10 ^ 22 * R.P) (ml rh2 b4), ml (10 ^ 24 * G.D) (ml (ml (sb R.r1 R.m1) G.b) b4), half, G.b⟩
    ⟨ml (10 ^ 24) (ml R.m2 b4), ml (10 ^ 22 * R.P) (ml one b4), ml (10 ^ 24 * G.D) (ml (ml (sb one R.m2) G.a) b4), G.a, half⟩
    ((wts G.a G.b).map fun x => ml C.nu (ml x (ml 2 G.b))) ((wts G.a G.b).map fun x => ml C.nu (ml x G.a)) (ml (10 ^ 33 * G.D) (ml G.b b5))
    (C.Lam.getD n []) (tab.getD n (0, 0, 0, 0)) (c / 2 ^ (24 * n) % 2 ^ 24)).t

def u1 (G : Geo) : T2 := sT G.b G.q1.t
def u2 (G : Geo) : T2 := sT G.b G.q2.t
def u0 (G : Geo) : T2 := aT [[ml G.a G.q0, ml G.a G.q0], [ml G.a G.q0, ml G.a G.q0]] (nT (u1 G))
def u3 (G : Geo) : T2 := aT [[ml G.b G.q0, ml G.b G.q0], [ml G.b G.q0, ml G.b G.q0]] (nT (u2 G))

/-- The bound for the weighted edges. -/
def edg (C : Con) (G : Geo) : T2 :=
  sT (ml (40 * 243 * C.nu * scal G) (ml (ml (ml (ml G.a G.b) (ml G.a G.b)) (ml (ml G.a G.b) (ml G.a G.b))) (ml G.a G.b))) bb

/-- The left side for type S, with the margin. -/
def lfS (C : Con) (G : Geo) (R : End) : T2 :=
  aT (sT (ml (ml R.T (81 * 10 ^ 46 * G.D * G.k ^ 4 * 2 ^ 80)) b8) (mT (aT (let x := ml b1 (C.wJ * 100000000 * G.q0); [[x, x], [x, x]])
    (aT (sT ((400 + R.P) * C.mu0) (u0 G)) (sT ((400 + R.P) * C.mu1) (u1 G)))) bb4)) (nT (sT (ml (81 * 10 ^ 60 * scal G) b10) bb))

/-- The left side for type E. -/
def lfE (C : Con) (G : Geo) (R : End) : T2 :=
  let aa := ml G.a G.a
  let ab := ml G.b G.b
  sT (ml (81 * 10 ^ 24 * C.wJ * scal G) (ml (Nat.add (ml 4000000 (ml (ml (ml (ml G.a G.b) (Nat.add aa ab)) G.a) b1)) (ml (ml (ml aa (Nat.add aa (ml 6 ab))) G.b) R.r1)) b4)) bb

/-- The final inequality at one end. -/
def fin (E : Bool) (C : Con) (G : Geo) (R : End) (rh1 rh2 c : ℕ) : Bool :=
  nnT (aT (if E then lfE C G R else lfS C G R) (nT (aT (edg C G) (sm 81 (horner (u0 G) (u1 G) (u2 G) (u3 G) (Ms E C G R rh1 rh2 c))))))

end PowersFive.High
