import PowersFive.Low.Corner.Sound
import PowersFive.Low.EForm

/-!
# The conditions for a corner region, as expressions

A region is given by its base quantities (`q, a, b, ze, th`, the bounds `A`, `B` for the powers, the target `T`) and by the multipliers, everything as expressions in five
box variables. `con0`, `conT`, `conE` are the side conditions, `main` is the final inequality minus `wt`. The formulas are those of `conds` in `gen5/low_corner.py`; the
multipliers are arbitrary, nothing is assumed about their form.
-/

namespace PowersFive.Low.Corner

open PowersFive.Dual

/-! ## Building expressions -/

/-- `n / d` -/
def c (n d : ℕ) : Ex := .c (.ofNat n) d

/-- `- n / d` for `n > 0` -/
def m (n d : ℕ) : Ex := .c (.negSucc (Nat.pred n)) d

def z0 : Ex := c 0 1
def o1 : Ex := c 1 1

def sumE (l : List Ex) : Ex := l.foldr .add z0

noncomputable def pw (u : Ex) (n : ℕ) : Ex := Nat.rec o1 (fun _ r => .mul r u) n

/-- The data of a region. `ik = 1 / k`, `i1k = 1 / (1 - k)`; `vh / iro` is the point where the chord for the third piece starts, `cc` the constant in
`(vh / iro) ^ q ≤ g (1 - cc q)`; `ss` are the multipliers for the edge types. -/
structure Reg where
  (q a b ze th A B T vh cc iro k ik i1k wt : Ex)
  (mu nu xs ys VAs VBs ss : List Ex)

/-- A type of 4-tuples: index, entries, number of orders. -/
structure Ty where
  (i t0 t1 t2 t3 m : ℕ)

/-- A type of edges: index, entries, number of orders, indices of the four predecessors. -/
structure Ey where
  (i t0 t1 t2 t3 m j0 j1 j2 j3 : ℕ)

namespace Reg

variable (R : Reg)

/-! ## The position of `S` -/

def Z : Ex := R.ze * R.b
def u1 : Ex := R.th * R.Z
def X : Ex := R.a - R.u1
def u3 : Ex := R.b * (o1 - R.ze)
def psi : Ex := o1 - R.k * R.th
def h : Ex := R.k * R.X + R.Z

/-- The bounds for `s ^ q` in `N(S)`, and in `N(S)` outside of `A`. -/
def G : Ex := R.B * (o1 + R.q * R.ze * (R.th - o1))
def W : Ex := R.B * (o1 - R.q * R.ze)

/-- The vertices of the polytope for `(x, y)`: `(0, b)`, `(e, b)` with `ein = e + b`, `(a - r, r)`; and `vh` times the bound for `ein ^ q`. -/
def ein : Ex := o1 - R.b * (o1 - R.ze * R.psi) * R.ik
def e : Ex := R.ein - R.b
def vn : Ex := (o1 - R.cc * R.q) * (R.vh + R.q * (R.ein * R.iro - R.vh))
def r : Ex := R.ze * R.b * R.psi * R.i1k

/-! ## The multipliers -/

def mui (i : ℕ) : Ex := R.mu.getD i z0
def xi (i : ℕ) : Ex := R.xs.getD i z0
def yi (i : ℕ) : Ex := R.ys.getD i z0
def VA (i : ℕ) : Ex := R.VAs.getD i z0
def VB (i : ℕ) : Ex := R.VBs.getD i z0
def nui (i : ℕ) : Ex := R.nu.getD i z0

noncomputable def mon (t0 t1 t2 t3 : ℕ) : Ex := (pw R.X t0 * pw R.u1 t1) * (pw R.Z t2 * pw R.u3 t3)

/-- `1 + Σ mu i τ i` -/
def cof (t0 t1 t2 t3 : ℕ) : Ex := o1 + (R.mui 0 * c t0 1 + (R.mui 1 * c t1 1 + (R.mui 2 * c t2 1 + R.mui 3 * c t3 1)))

/-- The bound for `s ^ q` for a type of 4-tuples. -/
def cls (t1 t2 t3 : ℕ) : Ex :=
  bif Nat.beq (t2 + t3) 0 then (bif Nat.beq (t1 + t3) 0 then R.W else R.B) else (bif Nat.beq (t1 + t3) 0 then R.G else R.A)

/-- One term of `cf5`. -/
def side5 (t1 t2 t3 j : ℕ) (V mu sd : Ex) (n : ℕ) : Ex :=
  bif Nat.beq n 0 then z0 else c n 1 * (V + (o1 + R.q) * R.cls t1 t2 t3 * mu - R.xi j - R.yi j * sd)

/-- Five times the coefficient of an edge type. -/
noncomputable def cf5 (e : Ey) : Ex :=
  ((R.side5 e.t1 e.t2 e.t3 e.j0 (R.VA e.j0) (R.mui 0) R.k e.t0 + R.side5 (e.t1 - 1) e.t2 e.t3 e.j1 (R.VA e.j1) (R.mui 1) R.k e.t1) +
    (R.side5 e.t1 (e.t2 - 1) e.t3 e.j2 (R.VB e.j2) (R.mui 2) o1 e.t2 + R.side5 e.t1 e.t2 (e.t3 - 1) e.j3 (R.VB e.j3) (R.mui 3) o1 e.t3)) -
  c 5 1 * (R.nui 0 + R.nui 1 * (pw (c 3 1 * R.b) (e.t0 + e.t1) * pw (c 3 2 * R.a) (e.t2 + e.t3)))

/-- the type `(4, 0, 0, 1)` or `(2, 0, 0, 3)` -/
def edge (e : Ey) : Bool := and (Nat.beq (e.t1 + e.t2) 0) (or (Nat.beq e.t0 4) (Nat.beq e.t0 2))

/-- The multiplier of an edge type: equal to the coefficient for the two types of `edge`, from the list for the others. -/
noncomputable def sE (e : Ey) : Ex := bif edge e then c 1 5 * R.cf5 e else R.ss.getD e.i z0

/-! ## The final inequality -/

noncomputable def m4 (t : Ty) : Ex := (R.xi t.i * R.a + R.yi t.i * R.h) * c t.m 1 * R.mon t.t0 t.t1 t.t2 t.t3
noncomputable def m5 (e : Ey) : Ex := R.sE e * c e.m 1 * R.mon e.t0 e.t1 e.t2 e.t3
def mm : Ex := R.mui 0 * R.X + R.mui 1 * R.u1 + (R.mui 2 * R.Z + R.mui 3 * R.u3)
def om : Ex := c 9 2 * R.a * R.b

/-- The difference of the two sides, minus `wt`. -/
noncomputable def main (tl : List Ty) (el : List Ey) : Ex :=
  R.T * (o1 + (c 5 1 + R.q) * R.mm) - (sumE (tl.map R.m4) + sumE (el.map R.m5) + c 40 81 * (R.nui 0 + R.nui 1 * pw R.om 5)) - R.wt

/-! ## The side conditions -/

/-- The conditions for one type of 4-tuples: signs, and the linear bound `VA x + VB y` at the vertices. -/
noncomputable def conT (t : Ty) : List Ex :=
  R.xi t.i :: R.yi t.i ::
    (bif Nat.beq (t.t2 + t.t3) 0 then [R.VB t.i - R.cof t.t0 t.t1 t.t2 t.t3 * R.cls t.t1 t.t2 t.t3]
     else bif Nat.beq (t.t1 + t.t3) 0 then
      [R.VA t.i - R.cof t.t0 t.t1 t.t2 t.t3 * R.cls t.t1 t.t2 t.t3, R.VB t.i - R.cof t.t0 t.t1 t.t2 t.t3 * R.cls t.t1 t.t2 t.t3]
     else
      [R.VB t.i - R.cof t.t0 t.t1 t.t2 t.t3 * R.B, (R.VA t.i * R.e + R.VB t.i * R.b) * R.vh - R.cof t.t0 t.t1 t.t2 t.t3 * R.vn * R.ein,
        R.VA t.i * (R.a - R.r) + R.VB t.i * R.r - R.cof t.t0 t.t1 t.t2 t.t3 * R.A * R.a, R.VA t.i - R.VB t.i])

/-- The conditions for one edge type. -/
noncomputable def conE (e : Ey) : List Ex := [R.sE e, c 5 1 * R.sE e - R.cf5 e]

/-- The remaining conditions; `1000` is the bound for the multipliers `mu`. -/
def con0 : List Ex :=
  [R.mui 0, R.mui 1, R.mui 2, R.mui 3, c 1000 1 - R.mui 0, c 1000 1 - R.mui 1, c 1000 1 - R.mui 2, c 1000 1 - R.mui 3, R.nui 0, R.nui 1, R.e, R.r, R.b - R.r, R.X]

/-- All side conditions. -/
noncomputable def side (tl : List Ty) (el : List Ey) : List Ex := R.con0 ++ (tl.flatMap R.conT ++ el.flatMap R.conE)

end Reg

/-! ## The types -/

/-- The 35 types of 4-tuples. -/
def tyL : List Ty := [⟨0, 0, 0, 0, 4, 1⟩, ⟨1, 0, 0, 1, 3, 4⟩, ⟨2, 0, 0, 2, 2, 6⟩, ⟨3, 0, 0, 3, 1, 4⟩, ⟨4, 0, 0, 4, 0, 1⟩, ⟨5, 0, 1, 0, 3, 4⟩, ⟨6, 0, 1, 1, 2,
  12⟩, ⟨7, 0, 1, 2, 1, 12⟩, ⟨8, 0, 1, 3, 0, 4⟩, ⟨9, 0, 2, 0, 2, 6⟩, ⟨10, 0, 2, 1, 1, 12⟩, ⟨11, 0, 2, 2, 0, 6⟩, ⟨12, 0, 3, 0, 1, 4⟩, ⟨13, 0, 3, 1, 0, 4⟩, ⟨14,
  0, 4, 0, 0, 1⟩, ⟨15, 1, 0, 0, 3, 4⟩, ⟨16, 1, 0, 1, 2, 12⟩, ⟨17, 1, 0, 2, 1, 12⟩, ⟨18, 1, 0, 3, 0, 4⟩, ⟨19, 1, 1, 0, 2, 12⟩, ⟨20, 1, 1, 1, 1, 24⟩, ⟨21, 1, 1,
  2, 0, 12⟩, ⟨22, 1, 2, 0, 1, 12⟩, ⟨23, 1, 2, 1, 0, 12⟩, ⟨24, 1, 3, 0, 0, 4⟩, ⟨25, 2, 0, 0, 2, 6⟩, ⟨26, 2, 0, 1, 1, 12⟩, ⟨27, 2, 0, 2, 0, 6⟩, ⟨28, 2, 1, 0, 1,
  12⟩, ⟨29, 2, 1, 1, 0, 12⟩, ⟨30, 2, 2, 0, 0, 6⟩, ⟨31, 3, 0, 0, 1, 4⟩, ⟨32, 3, 0, 1, 0, 4⟩, ⟨33, 3, 1, 0, 0, 4⟩, ⟨34, 4, 0, 0, 0, 1⟩]

/-- The 45 types of edges. -/
def eyL : List Ey := [⟨0, 0, 0, 0, 5, 1, 0, 0, 0, 0⟩, ⟨1, 0, 0, 1, 4, 5, 0, 0, 0, 1⟩, ⟨2, 0, 0, 2, 3, 10, 0, 0, 1, 2⟩, ⟨3, 0, 0, 3, 2, 10, 0, 0, 2, 3⟩, ⟨4, 0,
  0, 4, 1, 5, 0, 0, 3, 4⟩, ⟨5, 0, 1, 0, 4, 5, 0, 0, 0, 5⟩, ⟨6, 0, 1, 1, 3, 20, 0, 1, 5, 6⟩, ⟨7, 0, 1, 2, 2, 30, 0, 2, 6, 7⟩, ⟨8, 0, 1, 3, 1, 20, 0, 3, 7, 8⟩,
  ⟨9, 0, 1, 4, 0, 5, 0, 4, 8, 0⟩, ⟨10, 0, 2, 0, 3, 10, 0, 5, 0, 9⟩, ⟨11, 0, 2, 1, 2, 30, 0, 6, 9, 10⟩, ⟨12, 0, 2, 2, 1, 30, 0, 7, 10, 11⟩, ⟨13, 0, 2, 3, 0,
  10, 0, 8, 11, 0⟩, ⟨14, 0, 3, 0, 2, 10, 0, 9, 0, 12⟩, ⟨15, 0, 3, 1, 1, 20, 0, 10, 12, 13⟩, ⟨16, 0, 3, 2, 0, 10, 0, 11, 13, 0⟩, ⟨17, 0, 4, 0, 1, 5, 0, 12, 0,
  14⟩, ⟨18, 0, 4, 1, 0, 5, 0, 13, 14, 0⟩, ⟨19, 1, 0, 0, 4, 5, 0, 0, 0, 15⟩, ⟨20, 1, 0, 1, 3, 20, 1, 0, 15, 16⟩, ⟨21, 1, 0, 2, 2, 30, 2, 0, 16, 17⟩, ⟨22, 1, 0,
  3, 1, 20, 3, 0, 17, 18⟩, ⟨23, 1, 1, 0, 3, 20, 5, 15, 0, 19⟩, ⟨24, 1, 1, 1, 2, 60, 6, 16, 19, 20⟩, ⟨25, 1, 1, 2, 1, 60, 7, 17, 20, 21⟩, ⟨26, 1, 1, 3, 0, 20,
  8, 18, 21, 0⟩, ⟨27, 1, 2, 0, 2, 30, 9, 19, 0, 22⟩, ⟨28, 1, 2, 1, 1, 60, 10, 20, 22, 23⟩, ⟨29, 1, 2, 2, 0, 30, 11, 21, 23, 0⟩, ⟨30, 1, 3, 0, 1, 20, 12, 22,
  0, 24⟩, ⟨31, 1, 3, 1, 0, 20, 13, 23, 24, 0⟩, ⟨32, 2, 0, 0, 3, 10, 15, 0, 0, 25⟩, ⟨33, 2, 0, 1, 2, 30, 16, 0, 25, 26⟩, ⟨34, 2, 0, 2, 1, 30, 17, 0, 26, 27⟩,
  ⟨35, 2, 1, 0, 2, 30, 19, 25, 0, 28⟩, ⟨36, 2, 1, 1, 1, 60, 20, 26, 28, 29⟩, ⟨37, 2, 1, 2, 0, 30, 21, 27, 29, 0⟩, ⟨38, 2, 2, 0, 1, 30, 22, 28, 0, 30⟩, ⟨39, 2,
  2, 1, 0, 30, 23, 29, 30, 0⟩, ⟨40, 3, 0, 0, 2, 10, 25, 0, 0, 31⟩, ⟨41, 3, 0, 1, 1, 20, 26, 0, 31, 32⟩, ⟨42, 3, 1, 0, 1, 20, 28, 31, 0, 33⟩, ⟨43, 3, 1, 1, 0,
  20, 29, 32, 33, 0⟩, ⟨44, 4, 0, 0, 1, 5, 31, 0, 0, 34⟩]

/-- The index of a type. -/
def ix (τ : Fin 4 → ℕ) : ℕ := tys.idxOf τ

def toTy (τ : Fin 4 → ℕ) : Ty := ⟨ix τ, τ 0, τ 1, τ 2, τ 3, mult τ⟩

def toEy (ε : Fin 4 → ℕ) : Ey :=
  ⟨etys.idxOf ε, ε 0, ε 1, ε 2, ε 3, multE ε, if ε 0 = 0 then 0 else ix (pred ε 0), if ε 1 = 0 then 0 else ix (pred ε 1), if ε 2 = 0 then 0 else ix (pred ε 2),
    if ε 3 = 0 then 0 else ix (pred ε 3)⟩

deriving instance DecidableEq for Ty, Ey

theorem tyL_eq : tyL = tys.map toTy := by decide +kernel

theorem eyL_eq : eyL = etys.map toEy := by decide +kernel

end PowersFive.Low.Corner
