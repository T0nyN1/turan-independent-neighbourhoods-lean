import Three.Dens.Tables

/-!
# Functions for the density theorem that the kernel can evaluate

Everything here is written with raw `Nat` operations and structural recursion, so that `decide +kernel` evaluates it quickly.
This file does not import Mathlib.

A `3`-graph on `{0, …, 5}` is a mask `m < 2 ^ 20`; `bit m i j k` is `1` if `{i, j, k}` is an edge.
The functions `c1`, `c2`, `phiP` take the edge indicator `β` as an argument, so that the same definition is used for masks (in kernel
computations) and for the `3`-graph `G` (in the proofs).
-/

namespace Three.Dens

universe u

/-- The bit of the triple `{i, j, k}` in a mask, or `31` if `i, j, k` are not distinct. -/
def idx (i j k : Nat) : Nat :=
  Nat.mod (Nat.shiftRight idxT (Nat.mul 5 (Nat.add (Nat.mul 36 i) (Nat.add (Nat.mul 6 j) k)))) 32

/-- `1` if `{i, j, k}` is an edge of the mask `m`, otherwise `0`. -/
def bit (m i j k : Nat) : Nat := Nat.mod (Nat.shiftRight m (idx i j k)) 2

/-- Field `s r + c` of the table `T`. -/
def look (T s r c : Nat) : Nat := Nat.mod (Nat.shiftRight T (Nat.mul 64 (Nat.add (Nat.mul s r) c))) 18446744073709551616

section generic
variable {ι : Type u}

/-- The code of the flag spanned by the labelled vertices `i, j` and the pair `x, y`: bits for `ijx, ijy, ixy, jxy`. -/
def c1 (β : ι → ι → ι → Nat) (i j x y : ι) : Nat :=
  Nat.add (β i j x) (Nat.add (Nat.mul 2 (β i j y)) (Nat.add (Nat.mul 4 (β i x y)) (Nat.mul 8 (β j x y))))

/-- The code of the flag spanned by the labelled vertices `i, j, k, l` and `x`: bits for `ijx, ikx, jkx, ilx, jlx, klx`. -/
def c2 (β : ι → ι → ι → Nat) (i j k l x : ι) : Nat :=
  Nat.add (β i j x) (Nat.add (Nat.mul 2 (β i k x)) (Nat.add (Nat.mul 4 (β j k x))
    (Nat.add (Nat.mul 8 (β i l x)) (Nat.add (Nat.mul 16 (β j l x)) (Nat.mul 32 (β k l x))))))

/-- `2 OFF + D (β i j k + Q₁-entry + Q₂-entry)` for one ordering of six vertices. -/
def phiP (β : ι → ι → ι → Nat) (i j k l p q : ι) : Nat :=
  Nat.add (Nat.mul D (β i j k)) (Nat.add (look T1 16 (c1 β i j k l) (c1 β i j p q))
    (cond (Nat.beq (c1 β i j k l) 3) (look T2 64 (c2 β i j k l p) (c2 β i j k l q)) OFF))

end generic

/-- `f 0 + ⋯ + f 5`. -/
def S6 (f : Nat → Nat) : Nat :=
  Nat.add (f 0) (Nat.add (f 1) (Nat.add (f 2) (Nat.add (f 3) (Nat.add (f 4) (f 5)))))

/-- The sum of `F` over all sextuples of distinct elements of `{0, …, 5}`. -/
def tot (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat) : Nat :=
  S6 fun i => S6 fun j => cond (Nat.beq j i) 0 <|
  S6 fun k => cond (or (Nat.beq k i) (Nat.beq k j)) 0 <|
  S6 fun l => cond (or (Nat.beq l i) (or (Nat.beq l j) (Nat.beq l k))) 0 <|
  S6 fun p => cond (or (Nat.beq p i) (or (Nat.beq p j) (or (Nat.beq p k) (Nat.beq p l)))) 0 <|
  S6 fun q => cond (or (Nat.beq q i) (or (Nat.beq q j) (or (Nat.beq q k)
    (or (Nat.beq q l) (Nat.beq q p))))) 0 <|
  F i j k l p q

/-- The `i`-th class representative on six vertices. -/
def rep6 (i : Nat) : Nat := Nat.mod (Nat.shiftRight reps6T (Nat.mul 20 i)) 1048576

/-- The `i`-th class representative on five vertices. -/
def rep5 (i : Nat) : Nat := Nat.mod (Nat.shiftRight reps5T (Nat.mul 10 i)) 1024

/-- The sum over the `720` orderings of the `i`-th class is at most `720 * 4 / 9 = 320`. -/
def goodK (i : Nat) : Bool := Nat.ble (tot (phiP (bit (rep6 i)))) (Nat.add (Nat.mul 1440 OFF) (Nat.mul 320 D))

/-- `f` holds for `lo, …, lo + n - 1`. -/
def allFrom (f : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => and (f (Nat.add lo n)) (allFrom f lo n)

/-! ### Classification -/

/-- The `t`-th octal digit of `w`. -/
def dig (w t : Nat) : Nat := Nat.mod (Nat.shiftRight w (Nat.mul 3 t)) 8

/-- The six lowest octal digits of `w` form a permutation of `0, …, 5`. -/
def permOK (w : Nat) : Bool :=
  and (Nat.blt (dig w 0) 6) <| and (Nat.blt (dig w 1) 6) <| and (Nat.blt (dig w 2) 6) <|
  and (Nat.blt (dig w 3) 6) <| and (Nat.blt (dig w 4) 6) <| and (Nat.blt (dig w 5) 6) <|
  and (not (Nat.beq (dig w 0) (dig w 1))) <| and (not (Nat.beq (dig w 0) (dig w 2))) <|
  and (not (Nat.beq (dig w 0) (dig w 3))) <| and (not (Nat.beq (dig w 0) (dig w 4))) <|
  and (not (Nat.beq (dig w 0) (dig w 5))) <| and (not (Nat.beq (dig w 1) (dig w 2))) <|
  and (not (Nat.beq (dig w 1) (dig w 3))) <| and (not (Nat.beq (dig w 1) (dig w 4))) <|
  and (not (Nat.beq (dig w 1) (dig w 5))) <| and (not (Nat.beq (dig w 2) (dig w 3))) <|
  and (not (Nat.beq (dig w 2) (dig w 4))) <| and (not (Nat.beq (dig w 2) (dig w 5))) <|
  and (not (Nat.beq (dig w 3) (dig w 4))) <| and (not (Nat.beq (dig w 3) (dig w 5))) <|
  not (Nat.beq (dig w 4) (dig w 5))

/-- The triple `ijk` of `m` corresponds to the triple of the images in `r`. -/
def e3 (m r w i j k : Nat) : Bool :=
  Nat.beq (bit m i j k) (bit r (dig w i) (dig w j) (dig w k))

/-- On `{0, …, 4}` the mask `m` is the pullback of `r` under the digits of `w`. -/
def eq5 (m r w : Nat) : Bool :=
  and (e3 m r w 0 1 2) <| and (e3 m r w 0 1 3) <| and (e3 m r w 0 2 3) <| and (e3 m r w 1 2 3) <|
  and (e3 m r w 0 1 4) <| and (e3 m r w 0 2 4) <| and (e3 m r w 1 2 4) <| and (e3 m r w 0 3 4) <|
  and (e3 m r w 1 3 4) (e3 m r w 2 3 4)

/-- The mask `m` is the pullback of `r` under the digits of `w`. -/
def eq6 (m r w : Nat) : Bool :=
  and (eq5 m r w) <|
  and (e3 m r w 0 1 5) <| and (e3 m r w 0 2 5) <| and (e3 m r w 1 2 5) <| and (e3 m r w 0 3 5) <|
  and (e3 m r w 1 3 5) <| and (e3 m r w 2 3 5) <| and (e3 m r w 0 4 5) <| and (e3 m r w 1 4 5) <|
  and (e3 m r w 2 4 5) (e3 m r w 3 4 5)

/-- `xya, xyb, xyc, abc` are edges of `m`, where `x, y, a, b, c` are the digits of `w`. -/
def forbAt (m w : Nat) : Bool :=
  and (Nat.beq (bit m (dig w 0) (dig w 1) (dig w 2)) 1) <|
  and (Nat.beq (bit m (dig w 0) (dig w 1) (dig w 3)) 1) <|
  and (Nat.beq (bit m (dig w 0) (dig w 1) (dig w 4)) 1)
    (Nat.beq (bit m (dig w 2) (dig w 3) (dig w 4)) 1)

/-- One of the configurations in the list is present in `m`. -/
def anyForb (m : Nat) : List Nat → Bool
  | [] => false
  | w :: ws => or (forbAt m w) (anyForb m ws)

/-- The six-vertex representative of index `e / 2 ^ 18` pulls back to `m` under the digits
of `e`. -/
def wOK6 (m e : Nat) : Bool :=
  and (Nat.blt (Nat.shiftRight e 18) 426) <| and (permOK e) (eq6 m (rep6 (Nat.shiftRight e 18)) e)

/-- The five-vertex representative of index `e / 2 ^ 18` pulls back to `m` under the digits
of `e`, and the digits fix `5`. -/
def wOK5 (m e : Nat) : Bool :=
  and (Nat.blt (Nat.shiftRight e 18) 22) <| and (permOK e) <| and (Nat.beq (dig e 5) 5)
    (eq5 m (rep5 (Nat.shiftRight e 18)) e)

/-- Field `i` of a table of 32-bit fields. -/
def field32 (W i : Nat) : Nat := Nat.mod (Nat.shiftRight W (Nat.mul 32 i)) 4294967296

/-- The five-vertex mask `m` is not free, or the table `W` has a witness for it. -/
def w5chk (W m : Nat) : Bool := or (anyForb m FORB5) (wOK5 m (field32 W m))

/-- The extension of the five-vertex mask `r` by the link `link` of the sixth vertex is not free,
or the table `W` has a witness for it. -/
def w6chk (W r link : Nat) : Bool :=
  or (anyForb (Nat.add r (Nat.mul link 1024)) FORB6)
    (wOK6 (Nat.add r (Nat.mul link 1024)) (field32 W link))

/-! ### Positive semidefiniteness

A column is `(w, M)`: the weight `w` and a table `M` of 32-bit fields whose field `r + 2` is `2 ^ 20` plus the entry in row `r`. -/

/-- Row `r` of the column table `M`, with the offset `2 ^ 20`. -/
def colE (M r : Nat) : Nat := Nat.mod (Nat.shiftRight M (Nat.mul 32 (Nat.add r 2))) 4294967296

/-- The positive part `∑ w (a b + 2 ^ 40)` of `∑ w (a - 2 ^ 20) (b - 2 ^ 20)`. -/
def psdP : List (Nat × Nat) → Nat → Nat → Nat
  | [], _, _ => 0
  | (w, M) :: rest, r, c => Nat.add (Nat.mul w (Nat.add (Nat.mul (colE M r) (colE M c)) 1099511627776)) (psdP rest r c)

/-- The negative part `∑ w 2 ^ 20 (a + b)` of `∑ w (a - 2 ^ 20) (b - 2 ^ 20)`. -/
def psdN : List (Nat × Nat) → Nat → Nat → Nat
  | [], _, _ => 0
  | (w, M) :: rest, r, c => Nat.add (Nat.mul w (Nat.mul 1048576 (Nat.add (colE M r) (colE M c)))) (psdN rest r c)

/-- The entry `(r, c)` of the table `T` is `OFF + ∑ w m(r) m(c)`. -/
def psdChk (cols : List (Nat × Nat)) (T s r c : Nat) : Bool :=
  Nat.beq (Nat.add (psdP cols r c) OFF) (Nat.add (psdN cols r c) (look T s r c))

end Three.Dens
