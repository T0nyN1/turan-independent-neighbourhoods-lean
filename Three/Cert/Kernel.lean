/-!
# Functions for the certificates of Section 3 that the kernel can evaluate (no Mathlib)

A coloured `3`-graph on the vertices `0, …, 4` is given by a colour code `C` (bit `i` is `1` if `i` has the colour `B`) and a mask
`m < 2 ^ 10` for the edges. The functions `i1, i3, iL, iO, val` take the colour `κ` and the edge indicator `β` as arguments;
the same definitions are used for masks (in kernel computations) and for the vertices of a weighted `3`-graph (in the proofs).

All tables are natural numbers with fields of 80 bits. Entry `x` of a table consists of four fields; they are the coefficients of a
cubic form in `P, Q ≥ 0` with `P + Q = 1` (with respect to `P³, P²Q, PQ², Q³`), shifted by `off = 2 ^ 68`.
-/

namespace Three.Cert

universe u

/-! ### Basic functions -/

/-- `k x`, but the kernel evaluates `x` first. -/
noncomputable def force {α : Type} (x : Nat) (k : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (k (nat_lit 0)) (fun n _ => k (Nat.succ n)) x

/-- `k x`, but the kernel evaluates the integer `x` first. -/
noncomputable def forceZ {α : Type} (x : Int) (k : Int → α) : α :=
  Int.rec (motive := fun _ => α) (fun n => force n fun n => k (Int.ofNat n)) (fun n => force n fun n => k (Int.negSucc n)) x

/-- `f` holds for `0, …, n - 1`. -/
noncomputable def all (f : Nat → Bool) (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun n ih => cond (f n) ih false) n

/-- Equality of integers. -/
def eqZ : Int → Int → Bool
  | Int.ofNat m, Int.ofNat n => Nat.beq m n
  | Int.negSucc m, Int.negSucc n => Nat.beq m n
  | _, _ => false

/-- `∑ x_i y_i` -/
noncomputable def dot (x y : List Int) : Int :=
  List.rec (motive := fun _ => List Int → Int) (fun _ => Int.ofNat (nat_lit 0))
    (fun a _ ih y => List.rec (motive := fun _ => Int) (Int.ofNat (nat_lit 0)) (fun b l _ => Int.add (Int.mul a b) (ih l)) y) x y

/-! ### Fields of a table -/

/-- Field `x` of 80 bits. -/
def fld (T x : Nat) : Nat := Nat.mod (Nat.shiftRight T (Nat.mul (nat_lit 80) x)) (nat_lit 1208925819614629174706176)

/-- Entry `x`: four fields of 80 bits. -/
def ent (T x : Nat) : Nat :=
  Nat.mod (Nat.shiftRight T (Nat.mul (nat_lit 320) x))
    (nat_lit 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576)

/-- `2 ^ 68` -/
def off : Int := Int.ofNat (nat_lit 295147905179352825856)

/-- Field `x` of `T` is `c + off`, and it is at most `2 ^ 69`. -/
noncomputable def okF (T x : Nat) (c : Int) : Bool :=
  force (fld T x) fun d => cond (Nat.ble d (nat_lit 590295810358705651712)) (eqZ (Int.ofNat d) (Int.add c off)) false

/-! ### Indices -/

section generic
variable {ι : Type u} (κ : ι → Nat) (β : ι → ι → ι → Nat)

/-- The code of the flag with one labelled vertex `i`. -/
def f1 (i j k : ι) : Nat := Nat.add (κ j) (Nat.add (Nat.mul (nat_lit 2) (κ k)) (Nat.mul (nat_lit 4) (β i j k)))

/-- The code of the flag with the labelled vertices `i, j, k`. -/
def f3 (i j k l : ι) : Nat :=
  Nat.add (κ l) (Nat.add (Nat.mul (nat_lit 2) (β i j l)) (Nat.add (Nat.mul (nat_lit 4) (β i k l)) (Nat.mul (nat_lit 8) (β j k l))))

/-- The code of the type with the labelled vertices `i, j, k`: number of vertices in `B` plus `4` for an edge, if the colours are
sorted, otherwise `4` (this code belongs to an edge in `A` and has no flags). -/
def t3 (i j k : ι) : Nat :=
  cond (and (Nat.ble (κ i) (κ j)) (Nat.ble (κ j) (κ k)))
    (Nat.add (Nat.add (κ i) (Nat.add (κ j) (κ k))) (Nat.mul (nat_lit 4) (β i j k))) (nat_lit 4)

/-- Index for the types with one vertex. -/
def i1 (i j k l p : ι) : Nat := Nat.add (Nat.mul (nat_lit 8) (Nat.add (Nat.mul (nat_lit 8) (κ i)) (f1 κ β i j k))) (f1 κ β i l p)

/-- Index for the types with three vertices. -/
def i3 (i j k l p : ι) : Nat :=
  Nat.add (Nat.mul (nat_lit 16) (Nat.add (Nat.mul (nat_lit 16) (t3 κ β i j k)) (f3 κ β i j k l))) (f3 κ β i j k p)

/-- The code of the coloured `3`-graph on the four vertices `i, j, k, l`. -/
def f4 (i j k l : ι) : Nat :=
  Nat.add (Nat.add (κ i) (Nat.add (Nat.mul (nat_lit 2) (κ j)) (Nat.add (Nat.mul (nat_lit 4) (κ k)) (Nat.mul (nat_lit 8) (κ l)))))
    (Nat.add (Nat.mul (nat_lit 16) (β i j k)) (Nat.add (Nat.mul (nat_lit 32) (β i j l))
      (Nat.add (Nat.mul (nat_lit 64) (β i k l)) (Nat.mul (nat_lit 128) (β j k l)))))

/-- Index for the degree condition. -/
def iL (i j k l p : ι) : Nat := Nat.add (f4 κ β i j k l) (Nat.mul (nat_lit 256) (β i j p))

/-- Index for the objective function. -/
def iO (i j k l p : ι) : Nat :=
  Nat.add (Nat.add (κ i) (Nat.add (Nat.mul (nat_lit 2) (κ j)) (Nat.mul (nat_lit 4) (κ k))))
    (Nat.add (Nat.mul (nat_lit 8) (β i j k)) (Nat.add (Nat.mul (nat_lit 16) (β i j l)) (Nat.mul (nat_lit 32) (β i j p))))

/-- The value of one ordering. -/
def val (T1 T3 TL TO : Nat) (i j k l p : ι) : Nat :=
  Nat.add (Nat.add (ent T1 (i1 κ β i j k l p)) (ent T3 (i3 κ β i j k l p)))
    (Nat.add (ent TL (iL κ β i j k l p)) (ent TO (iO κ β i j k l p)))

end generic

/-! ### Sums over orderings -/

/-- `f 0 + ⋯ + f 4` -/
def S5 (f : Nat → Nat) : Nat :=
  Nat.add (f (nat_lit 0)) (Nat.add (f (nat_lit 1)) (Nat.add (f (nat_lit 2)) (Nat.add (f (nat_lit 3)) (f (nat_lit 4)))))

/-- The sum of `F` over all quintuples of distinct elements of `{0, …, 4}`. -/
def tot (F : Nat → Nat → Nat → Nat → Nat → Nat) : Nat :=
  S5 fun i => S5 fun j => cond (Nat.beq j i) (nat_lit 0) <|
  S5 fun k => cond (or (Nat.beq k i) (Nat.beq k j)) (nat_lit 0) <|
  S5 fun l => cond (or (Nat.beq l i) (or (Nat.beq l j) (Nat.beq l k))) (nat_lit 0) <|
  S5 fun p => cond (or (Nat.beq p i) (or (Nat.beq p j) (or (Nat.beq p k) (Nat.beq p l)))) (nat_lit 0) <|
  F i j k l p

/-! ### Masks -/

/-- Table of the numbers of the triples (5 bits each, base 5 digits `i, j, k`): `x + C(y, 2) + C(z, 3)` for `x < y < z`,
and `31` if the entries are not distinct. -/
def idxT : Nat := nat_lit 139234637986078676464216717545636970828472731571079072036311593781083661182677730191160077256073481406789223078655672333583094183096828664639722239256614483329183407475361267212033795817471

/-- The number of the triple `{i, j, k}`, or `31` if `i, j, k` are not distinct. -/
def idx (i j k : Nat) : Nat :=
  Nat.mod (Nat.shiftRight idxT (Nat.mul (nat_lit 5) (Nat.add (Nat.mul (nat_lit 25) i) (Nat.add (Nat.mul (nat_lit 5) j) k)))) (nat_lit 32)

/-- `1` if `{i, j, k}` is an edge of the mask `m`, otherwise `0`. -/
def bit (m i j k : Nat) : Nat := Nat.mod (Nat.shiftRight m (idx i j k)) (nat_lit 2)

/-- Colour of the vertex `i` if the vertices `0, …, s - 1` have the colour `A`. -/
def col (s i : Nat) : Nat := cond (Nat.ble s i) (nat_lit 1) (nat_lit 0)

/-! ### The data of a box -/

/-- The table of `f 0, …, f (n - 1)`, where `f x` consists of four integers. -/
noncomputable def build (f : Nat → Nat → Int) (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun T => T)
    (fun n ih T => force (Nat.add (Nat.mul T
        (nat_lit 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576))
      (Nat.add (Int.toNat (Int.add (f n (nat_lit 0)) off)) (Nat.mul (nat_lit 1208925819614629174706176)
      (Nat.add (Int.toNat (Int.add (f n (nat_lit 1)) off)) (Nat.mul (nat_lit 1208925819614629174706176)
      (Nat.add (Int.toNat (Int.add (f n (nat_lit 2)) off)) (Nat.mul (nat_lit 1208925819614629174706176)
        (Int.toNat (Int.add (f n (nat_lit 3)) off))))))))) ih) n

/-- The table `T` consists of `f 0, …, f (n - 1)`. -/
noncomputable def okT (f : Nat → Nat → Int) (n T : Nat) : Bool :=
  all (fun x => force (Nat.mul (nat_lit 4) x) fun y =>
    cond (okF T y (f x (nat_lit 0))) (cond (okF T (Nat.add y (nat_lit 1)) (f x (nat_lit 1)))
      (cond (okF T (Nat.add y (nat_lit 2)) (f x (nat_lit 2))) (okF T (Nat.add y (nat_lit 3)) (f x (nat_lit 3))) false) false) false) n

/-- `a, b, c, d` for `n = 0, 1, 2, 3`. -/
noncomputable def w3 (a b c d : Int) (n : Nat) : Int :=
  Nat.rec (motive := fun _ => Int) a (fun n _ => Nat.rec (motive := fun _ => Int) b
    (fun n _ => Nat.rec (motive := fun _ => Int) c (fun _ _ => d) n) n) n

/-- The four coefficients of `(a P² + b P Q + c Q²) (P + Q)`. -/
noncomputable def el2 (a b c : Int) : Nat → Int := w3 a (Int.add a b) (Int.add b c) c

/-- Entry `n` of a list. -/
noncomputable def nth (l : List (List Int)) (n : Nat) : List Int :=
  List.rec (motive := fun _ => Nat → List Int) (fun _ => List.nil)
    (fun a _ ih n => Nat.rec (motive := fun _ => List Int) a (fun n _ => ih n) n) l n

/-- The four coefficients of `∑ (x_k P + x'_k Q) (y_k P + y'_k Q)`, where `x, y` are the rows `r, q` of `R0`, and `x', y'` those of `R1`. -/
noncomputable def quad (R0 R1 : List (List Int)) (r q c : Nat) : Int :=
  el2 (dot (nth R0 r) (nth R0 q)) (Int.add (dot (nth R0 r) (nth R1 q)) (dot (nth R1 r) (nth R0 q))) (dot (nth R1 r) (nth R1 q)) c

/-- Unpack `n` fields of 40 bits. -/
noncomputable def unp (n x : Nat) : List Int :=
  Nat.rec (motive := fun _ => Nat → List Int) (fun _ => List.nil)
    (fun _ ih x => List.cons (Int.subNatNat (Nat.mod x (nat_lit 1099511627776)) (nat_lit 549755813888))
      (ih (Nat.div x (nat_lit 1099511627776)))) n x

/-- `k l`, but the kernel evaluates the list first. -/
noncomputable def forceL {α : Type} (l : List Int) (k : List Int → α) : α :=
  List.rec (motive := fun _ => (List Int → α) → α) (fun k => k List.nil)
    (fun a _ ih k => forceZ a fun a => ih fun l => k (List.cons a l)) l k

/-- `k` for the list of the unpacked rows; the kernel evaluates them first. -/
noncomputable def rows {α : Type} (l : List (Nat × Nat)) (k : List (List Int) → α) : α :=
  List.rec (motive := fun _ => (List (List Int) → α) → α) (fun k => k List.nil)
    (fun a _ ih k => forceL (unp a.1 a.2) fun r => ih fun l => k (List.cons r l)) l k

/-! ### The check of a box -/

/-- The data of a box: `a = (lo P + hi Q) / 8192`; the rows `r10, r11` (types with one vertex, index `8 c + f`), `r30, r31` (types with
three vertices, index `16 t + f`), packed in fields of 40 bits; the multipliers `lam` (32 bits each); the coefficients `g` of the
objective function (rows `4 c + l`, where `c` is the code of the colours of `i, j, k`); the bounds `cs` (row `s`, four columns). -/
structure Box where
  (lo hi : Nat) (r10 r11 r30 r31 : List (Nat × Nat)) (lam : Nat) (g : Nat → Nat → Int) (cs : List (List Int))

/-- Entry `n` of a list of integers. -/
noncomputable def nthZ (l : List Int) (n : Nat) : Int :=
  List.rec (motive := fun _ => Nat → Int) (fun _ => Int.ofNat (nat_lit 0))
    (fun a _ ih n => Nat.rec (motive := fun _ => Int) a (fun n _ => ih n) n) l n

/-- The multiplier with the index `x`. -/
def lamb (L x : Nat) : Nat :=
  Nat.mul (nat_lit 1048576) (Nat.mod (Nat.shiftRight L (Nat.mul (nat_lit 32) x)) (nat_lit 4294967296))

/-- Table for the types with one vertex. -/
noncomputable def F1 (R0 R1 : List (List Int)) (x : Nat) : Nat → Int :=
  quad R0 R1 (Nat.div x (nat_lit 8)) (Nat.add (Nat.mul (nat_lit 8) (Nat.div x (nat_lit 64))) (Nat.mod x (nat_lit 8)))

/-- Table for the types with three vertices. -/
noncomputable def F3 (R0 R1 : List (List Int)) (x : Nat) : Nat → Int :=
  quad R0 R1 (Nat.div x (nat_lit 16)) (Nat.add (Nat.mul (nat_lit 16) (Nat.div x (nat_lit 256))) (Nat.mod x (nat_lit 16)))

/-- Table for the degree condition: `λ (8192 a - 8192 e)`. -/
noncomputable def FL (lo hi L x c : Nat) : Int :=
  Int.mul (Int.ofNat (lamb L (Nat.mod x (nat_lit 256))))
    (Int.sub (el2 (Int.ofNat lo) (Int.ofNat (Nat.add lo hi)) (Int.ofNat hi) c)
      (Int.mul (Int.ofNat (Nat.div x (nat_lit 256)))
        (el2 (Int.ofNat (nat_lit 8192)) (Int.ofNat (nat_lit 16384)) (Int.ofNat (nat_lit 8192)) c)))

/-- Table for the objective function: `g₀ + e (g₁ + e' (g₂ + e'' g₃))`. -/
noncomputable def FO (g : Nat → Nat → Int) (x c : Nat) : Int :=
  Int.add (g (Nat.mul (nat_lit 4) (Nat.mod x (nat_lit 8))) c)
    (Int.mul (Int.ofNat (Nat.mod (Nat.div x (nat_lit 8)) (nat_lit 2)))
      (Int.add (g (Nat.add (Nat.mul (nat_lit 4) (Nat.mod x (nat_lit 8))) (nat_lit 1)) c)
        (Int.mul (Int.ofNat (Nat.mod (Nat.div x (nat_lit 16)) (nat_lit 2)))
          (Int.add (g (Nat.add (Nat.mul (nat_lit 4) (Nat.mod x (nat_lit 8))) (nat_lit 2)) c)
            (Int.mul (Int.ofNat (Nat.div x (nat_lit 32))) (g (Nat.add (Nat.mul (nat_lit 4) (Nat.mod x (nat_lit 8))) (nat_lit 3)) c))))))

/-- `z ≤ y` -/
noncomputable def leZ (z : Nat) (y : Int) : Bool := Int.rec (motive := fun _ => Bool) (fun n => Nat.ble z n) (fun _ => false) y

/-- The bound for column `c` of a sum of `480` fields. -/
noncomputable def bnd (l : List Int) (c : Nat) : Int := Int.add (nthZ l c) (Int.ofNat (nat_lit 141670994486089356410880))

/-- The four fields of `Z` are at most the shifted entries of the list. -/
noncomputable def leF (Z : Nat) (l : List Int) : Bool := all (fun c => leZ (fld Z c) (bnd l c)) (nat_lit 4)

/-- The inequalities for the classes in the list; a class is `1024 s + m`. -/
noncomputable def main (T1 T3 TL TO : Nat) (cs : List (List Int)) (l : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun x _ ih => force (Nat.div x (nat_lit 1024)) fun s => force (Nat.mod x (nat_lit 1024)) fun m =>
      cond (force (tot (val (col s) (bit m) T1 T3 TL TO)) fun Z => leF Z (nth cs s)) ih false) l

/-- The check of a box for the classes in the list. -/
noncomputable def check (B : Box) (l : List Nat) : Bool :=
  rows B.r10 fun A0 => rows B.r11 fun A1 => rows B.r30 fun C0 => rows B.r31 fun C1 =>
  force (build (F1 A0 A1) (nat_lit 128) (nat_lit 0)) fun T1 => force (build (F3 C0 C1) (nat_lit 2048) (nat_lit 0)) fun T3 =>
  force (build (FL B.lo B.hi B.lam) (nat_lit 512) (nat_lit 0)) fun TL => force (build (FO B.g) (nat_lit 64) (nat_lit 0)) fun TO =>
  cond (okT (F1 A0 A1) (nat_lit 128) T1) (cond (okT (F3 C0 C1) (nat_lit 2048) T3)
    (cond (okT (FL B.lo B.hi B.lam) (nat_lit 512) TL) (cond (okT (FO B.g) (nat_lit 64) TO)
      (main T1 T3 TL TO B.cs l) false) false) false) false

/-! ### Objective functions

`S = 2 ^ 58` is the scale of all values. -/

/-- `(P + Q) ^ 3` -/
noncomputable def one : Nat → Int := w3 (Int.ofNat (nat_lit 1)) (Int.ofNat (nat_lit 3)) (Int.ofNat (nat_lit 3)) (Int.ofNat (nat_lit 1))

/-- The density plus `pen` for a triple that lies in exactly one of the `3`-graph and `O(A, B)`. -/
noncomputable def gL (pen : Nat) (x c : Nat) : Int :=
  Int.mul (one c) (nthZ (nth
    [[Int.ofNat (nat_lit 0), Int.ofNat (Nat.add (nat_lit 288230376151711744) pen)],
     [Int.ofNat pen, Int.sub (Int.ofNat (nat_lit 288230376151711744)) (Int.ofNat pen)]]
    (cond (Nat.beq (Nat.add (Nat.mod (Nat.div x (nat_lit 4)) (nat_lit 2)) (Nat.add (Nat.mod (Nat.div x (nat_lit 8)) (nat_lit 2))
      (Nat.div x (nat_lit 16)))) (nat_lit 1)) (nat_lit 1) (nat_lit 0))) (Nat.mod x (nat_lit 4)))

/-- Code of the colours of a pair: `0` for `AA`, `1` for `AB`, `2` for `BB`. -/
def chi (x : Nat) : Nat := Nat.add (Nat.mod (Nat.div x (nat_lit 4)) (nat_lit 2)) (Nat.mod (Nat.div x (nat_lit 8)) (nat_lit 2))

/-- Constant cubic polynomials with the coefficients `2 ^ (-20) g`, for the pairs `AA, AB, BB`. -/
noncomputable def gS (g : List (List Int)) (x c : Nat) : Int :=
  Int.mul (one c) (Int.mul (Int.ofNat (nat_lit 274877906944)) (nthZ (nth g (chi x)) (Nat.mod x (nat_lit 4))))

/-- The polynomials `0`, `t - b + (a - t) r (a - t)`, `t q(t)` for the pairs `AA, AB, BB`; `r` and `q` have the denominator `2 ^ 19`. -/
noncomputable def gT (lo hi r0 r1 r2 q0 q1 q2 : Int) (x c : Nat) : Int :=
  let D := Int.ofNat (nat_lit 8192)
  let G := Int.ofNat (nat_lit 524288)
  let A1 := el2 lo (Int.add lo hi) hi c
  let A2 := el2 (Int.mul lo lo) (Int.mul (Int.ofNat (nat_lit 2)) (Int.mul lo hi)) (Int.mul hi hi) c
  let A3 := w3 (Int.mul lo (Int.mul lo lo)) (Int.mul (Int.ofNat (nat_lit 3)) (Int.mul lo (Int.mul lo hi)))
    (Int.mul (Int.ofNat (nat_lit 3)) (Int.mul lo (Int.mul hi hi))) (Int.mul hi (Int.mul hi hi)) c
  let D2 := Int.mul D D
  let D3 := Int.mul D D2
  nthZ (nth
    [[],
     [Int.add (Int.add (Int.mul (Int.mul G D2) (Int.sub A1 (Int.mul D (one c)))) (Int.mul (Int.mul r0 D2) A1))
        (Int.add (Int.mul (Int.mul r1 D) A2) (Int.mul r2 A3)),
      Int.sub (Int.sub (Int.mul (Int.mul (Int.sub G r0) D3) (one c)) (Int.mul (Int.mul (Int.ofNat (nat_lit 2)) (Int.mul r1 D2)) A1))
        (Int.mul (Int.mul (Int.ofNat (nat_lit 3)) (Int.mul r2 D)) A2),
      Int.add (Int.mul (Int.mul r1 D3) (one c)) (Int.mul (Int.mul (Int.ofNat (nat_lit 3)) (Int.mul r2 D2)) A1),
      Int.neg (Int.mul (Int.mul r2 D3) (one c))],
     [Int.ofNat (nat_lit 0), Int.mul (Int.mul q0 D3) (one c), Int.mul (Int.mul q1 D3) (one c), Int.mul (Int.mul q2 D3) (one c)]]
    (chi x)) (Nat.mod x (nat_lit 4))

/-! ### The list of classes -/

/-- The transposition of `t` and `t + 1`. -/
def swp (t i : Nat) : Nat := cond (Nat.beq i t) (Nat.succ t) (cond (Nat.beq i (Nat.succ t)) t i)

/-- The mask of an edge indicator. -/
def mk (β : Nat → Nat → Nat → Nat) : Nat :=
  let h := fun x y => Nat.add x (Nat.mul (nat_lit 2) y)
  h (β (nat_lit 0) (nat_lit 1) (nat_lit 2)) <| h (β (nat_lit 0) (nat_lit 1) (nat_lit 3)) <| h (β (nat_lit 0) (nat_lit 2) (nat_lit 3)) <|
  h (β (nat_lit 1) (nat_lit 2) (nat_lit 3)) <| h (β (nat_lit 0) (nat_lit 1) (nat_lit 4)) <| h (β (nat_lit 0) (nat_lit 2) (nat_lit 4)) <|
  h (β (nat_lit 1) (nat_lit 2) (nat_lit 4)) <| h (β (nat_lit 0) (nat_lit 3) (nat_lit 4)) <| h (β (nat_lit 1) (nat_lit 3) (nat_lit 4))
  (β (nat_lit 2) (nat_lit 3) (nat_lit 4))

/-- `f i j k x y` for all `i < j < k`, where `x < y` are the other two elements of `{0, …, 4}`. -/
def allT (f : Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  and (f (nat_lit 0) (nat_lit 1) (nat_lit 2) (nat_lit 3) (nat_lit 4)) (
  and (f (nat_lit 0) (nat_lit 1) (nat_lit 3) (nat_lit 2) (nat_lit 4)) (
  and (f (nat_lit 0) (nat_lit 2) (nat_lit 3) (nat_lit 1) (nat_lit 4)) (
  and (f (nat_lit 1) (nat_lit 2) (nat_lit 3) (nat_lit 0) (nat_lit 4)) (
  and (f (nat_lit 0) (nat_lit 1) (nat_lit 4) (nat_lit 2) (nat_lit 3)) (
  and (f (nat_lit 0) (nat_lit 2) (nat_lit 4) (nat_lit 1) (nat_lit 3)) (
  and (f (nat_lit 1) (nat_lit 2) (nat_lit 4) (nat_lit 0) (nat_lit 3)) (
  and (f (nat_lit 0) (nat_lit 3) (nat_lit 4) (nat_lit 1) (nat_lit 2)) (
  and (f (nat_lit 1) (nat_lit 3) (nat_lit 4) (nat_lit 0) (nat_lit 2)) (
  (f (nat_lit 2) (nat_lit 3) (nat_lit 4) (nat_lit 0) (nat_lit 1)))))))))))

/-- Minimality for the transposition of `t` and `t + 1`, if they have the same colour. -/
def minT (s m t : Nat) : Bool :=
  cond (Nat.beq (col s t) (col s (Nat.succ t))) (Nat.ble m (mk fun i j k => bit m (swp t i) (swp t j) (swp t k))) true

/-- No edge in `A = {0, …, s - 1}`, no pair whose neighbourhood contains an edge, and `m` is minimal for the transpositions of
neighbours of the same colour. -/
def cand (s m : Nat) : Bool :=
  cond (allT fun i j k x y => cond (Nat.beq (bit m i j k) (nat_lit 1))
    (cond (Nat.ble s k) (not (and (Nat.beq (bit m x y i) (nat_lit 1))
      (and (Nat.beq (bit m x y j) (nat_lit 1)) (Nat.beq (bit m x y k) (nat_lit 1))))) false) true)
    (and (minT s m (nat_lit 0)) (and (minT s m (nat_lit 1)) (and (minT s m (nat_lit 2)) (minT s m (nat_lit 3))))) false

/-- Is `x` in the list? -/
def mem (x : Nat) : List Nat → Bool
  | [] => false
  | y :: l => cond (Nat.beq x y) true (mem x l)

/-- The classes `1024 s + m`. -/
def cls : List Nat := 
  [0, 1, 3, 7, 15, 19, 20, 21, 23, 28, 29, 31, 54, 55, 56, 57, 58, 59, 62, 63, 126, 127, 183, 200, 202, 218, 220, 492, 1024, 1025,
  1027, 1031, 1032, 1033, 1035, 1039, 1043, 1044, 1045, 1047, 1048, 1049, 1051, 1052, 1053, 1055, 1078, 1079, 1080, 1081, 1082,
  1083, 1086, 1087, 1096, 1097, 1098, 1099, 1102, 1103, 1114, 1115, 1116, 1117, 1118, 1119, 1150, 1151, 1207, 1224, 1226, 1242,
  1244, 1352, 1353, 1355, 1356, 1357, 1359, 1371, 1388, 1516, 1864, 1865, 1867, 1871, 2048, 2049, 2051, 2052, 2053, 2055, 2060,
  2061, 2063, 2067, 2068, 2069, 2071, 2076, 2077, 2079, 2084, 2085, 2086, 2087, 2088, 2089, 2090, 2091, 2092, 2093, 2094, 2095,
  2102, 2103, 2104, 2105, 2106, 2107, 2108, 2109, 2110, 2111, 2156, 2157, 2158, 2159, 2174, 2175, 2212, 2213, 2215, 2216, 2217,
  2219, 2220, 2221, 2223, 2231, 2248, 2250, 2252, 2266, 2268, 2284, 2540, 2560, 2561, 2563, 2564, 2565, 2567, 2572, 2573, 2575,
  2580, 2581, 2596, 2597, 2598, 2599, 2600, 2601, 2602, 2603, 2604, 2605, 2606, 2607, 2614, 2616, 2617, 2618, 2668, 2669, 2724,
  2725, 2727, 2728, 2729, 2731, 2732, 2733, 2735, 2760, 2762, 2764, 2778, 2796, 3052, 3072, 3074, 3078, 3086, 3090, 3092, 3094,
  3100, 3102, 3126, 3128, 3130, 3134, 3198, 3200, 3202, 3206, 3208, 3210, 3214, 3218, 3220, 3222, 3224, 3226, 3228, 3230, 3254,
  3272, 3274, 3290, 3292, 3456, 3458, 3460, 3462, 3468, 3470, 3474, 3476, 3478, 3484, 3486, 3492, 3494, 3496, 3500, 3510, 3564,
  3968, 3970, 3974, 3982, 3986, 3988, 3990, 4022, 4096, 4112, 4144, 4208, 4272, 4288, 4304, 4336, 4576, 4592, 5104, 5120]

/-- The list `cls` is complete. -/
theorem cls_ok : all (fun s => all (fun m => cond (cand s m) (mem (Nat.add (Nat.mul (nat_lit 1024) s) m) cls) true)
  (nat_lit 1024)) (nat_lit 6) = true := by decide +kernel

end Three.Cert
