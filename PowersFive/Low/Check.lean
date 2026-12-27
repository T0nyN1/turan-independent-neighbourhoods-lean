import PowersFive.Low.Const

/-!
# The kernel checker for one leaf

A leaf is a box in `(p, a, ze, th)` with the parameters `θ, α, ζ, τ ∈ [0, 1)`. In the variables `s = θ / (1 - θ)` and so on everything is a polynomial with natural
numbers as coefficients, and a polynomial is stored as one number with digits of 320 bits (`t = 2 ^ 320`): `s ↦ t`, `α ↦ t ^ 3`, and `t ^ (6 * index ε)` for the 56
types `ε` of 5-tuples, or `ζ ↦ t ^ 21`, `τ ↦ t ^ 126` in the last step. The multipliers are affine in `θ` (the names with `'` are the values for `θ = 1`); the bounds
for the powers are affine in `θ` and in `α`. The file is written by `gen5/low_check.py`.
-/

namespace PowersFive.Low

open Turan5.Checker (force)

/-- Multipliers for each type: `x`, `wc`, `y` and the weights of the five linear bounds for `s ^ p`. -/
inductive Rw | nil | cons (x wc y v0 v1 v2 v3 v4 : Nat) (l : Rw)

/-- Values at the four corners `(θ, α) = (0, 0), (1, 0), (0, 1), (1, 1)`. -/
structure Quad where
  (a b c d : Nat)

/-- The packed values. -/
def Quad.pk (q : Quad) : Nat := Nat.add (Nat.add q.a (Nat.shiftLeft q.b 320)) (Nat.add (Nat.shiftLeft q.c 960) (Nat.shiftLeft q.d 1280))

/-- All values are at most `2 ^ 40`. -/
def Quad.ok (q : Quad) : Bool := Nat.ble (Nat.add (Nat.add q.a q.b) (Nat.add q.c q.d)) 1099511627776

/-- Values for `θ = 0` and `θ = 1`. -/
def pr (x x' : Nat) : Nat := Nat.add x (Nat.shiftLeft x' 320)

/-- The data of a leaf. Units: `rows`, `w`, `m*`, `n*` in `2 ^ (-30)`; the bounds for the powers in `2 ^ (-30)`, and `T`, `TT` in `2 ^ (-30) / 81`; `k`, `kc`, `d1`,
`a*` in `1 / 1000`; `z*` in `1 / 1024`, `t*` in `1 / 2048`; the weights `al*`, `be*` in `1 / 16`. -/
structure Leaf where
  (rows rows' : Rw)
  (w w' m0 m0' m1 m1' m2 m2' m3 m3' : Nat)
  (A PA B PB G PG V PV A1 B1 A2 B2 A3 B3 A4 B4 : Quad)
  (k kc d1 al1 be1 al2 be2 n1 n1' n2 n2' : Nat)
  (T TT : Quad)
  (a0 a1 z0 z1 t0 t1 sg sg' : Nat)

/-- `(1 + s) (1 + α)`. -/
def J1 : Nat := Nat.mul (Nat.succ (Nat.pow 2 320)) (Nat.succ (Nat.pow 2 960))

/-- The multipliers for `(w + Σ mu i τ i) s ^ p` are large enough. -/
def rowOk (w m0 m1 m2 m3 a0 a1 a2 a3 v0 v1 v2 v3 v4 : Nat) : Bool :=
  Nat.ble (Nat.add w (Nat.add (Nat.add (Nat.mul m0 a0) (Nat.mul m1 a1)) (Nat.add (Nat.mul m2 a2) (Nat.mul m3 a3)))) (Nat.add (Nat.add (Nat.add v0 v1) (Nat.add v2 v3)) v4)

/-- The accumulated sums over the types: `U` from the bounds for the powers, `N` from the constraints, `R` from the right sides of the constraints, and `tot`, the
sum of all multipliers. -/
noncomputable def loop (w m0 m1 m2 m3 w' m0' m1' m2' m3' M0 M1 M2 M3 C P A1 B1 A2 B2 A3 B3 A4 B4 k kc nA nB : Nat) (t : Tx) :
    Rw → Rw → Nat → Nat → Nat → Nat → (Rw → Rw → Nat → Nat → Nat → Nat → Bool) → Bool :=
  Tx.rec (motive := fun _ => Rw → Rw → Nat → Nat → Nat → Nat → (Rw → Rw → Nat → Nat → Nat → Nat → Bool) → Bool)
    (fun r s U N R tot K => K r s U N R tot)
    (fun m a0 a1 a2 a3 p0 p1 p2 p3 _ ih r s U N R tot K =>
      Rw.rec (motive := fun _ => Bool) false
        (fun x wc y v0 v1 v2 v3 v4 r' _ => Rw.rec (motive := fun _ => Bool) false
        (fun x' wc' y' v0' v1' v2' v3' v4' s' _ =>
          Bool.rec false
            (force (pr x x') fun X => force (pr wc wc') fun WC => force (pr y y') fun Y =>
            force (Nat.mul (pr v0 v0') C) fun vC => force (pr v1 v1') fun V1 => force (pr v2 v2') fun V2 => force (pr v3 v3') fun V3 => force (pr v4 v4') fun V4 =>
            force (Nat.add (Nat.add (Nat.add (Nat.add vC (Nat.mul V1 A1)) (Nat.mul V2 A2)) (Nat.mul V3 A3)) (Nat.mul V4 A4)) fun VA =>
            force (Nat.add (Nat.add (Nat.add (Nat.add vC (Nat.mul V1 B1)) (Nat.mul V2 B2)) (Nat.mul V3 B3)) (Nat.mul V4 B4)) fun VB =>
            force (Nat.add (Nat.add (Nat.mul X 1000) (Nat.mul WC kc)) (Nat.mul Y k)) fun nA' =>
            force (Nat.mul (Nat.add (Nat.add X WC) Y) 1000) fun nB' =>
            force (Nat.add (Nat.mul X 1000000) (Nat.mul WC nA)) fun r1 =>
            force (Nat.mul WC nB) fun r3 =>
            force (Nat.add U (Nat.mul m (Nat.add (Nat.add (Nat.add (Nat.shiftLeft (Nat.add VA (Nat.mul P M0)) p0) (Nat.shiftLeft (Nat.add VA (Nat.mul P M1)) p1))
              (Nat.shiftLeft (Nat.add VB (Nat.mul P M2)) p2)) (Nat.shiftLeft (Nat.add VB (Nat.mul P M3)) p3)))) fun U =>
            force (Nat.add N (Nat.mul m (Nat.add (Nat.add (Nat.add (Nat.shiftLeft nA' p0) (Nat.shiftLeft nA' p1)) (Nat.shiftLeft nB' p2)) (Nat.shiftLeft nB' p3)))) fun N =>
            force (Nat.add R (Nat.mul m (Nat.add (Nat.add (Nat.add (Nat.shiftLeft (Nat.add r1 (Nat.mul Y (Nat.mul k 1000))) p0) (Nat.shiftLeft r1 p1))
              (Nat.shiftLeft (Nat.add r3 (Nat.mul Y 1000000)) p2)) (Nat.shiftLeft r3 p3)))) fun R =>
            force (Nat.add tot (Nat.add (Nat.add (Nat.add (Nat.add x wc) y) (Nat.add (Nat.add v0 v1) (Nat.add v2 v3))) (Nat.add v4
              (Nat.add (Nat.add (Nat.add (Nat.add x' wc') y') (Nat.add (Nat.add v0' v1') (Nat.add v2' v3'))) v4')))) fun tot =>
            ih r' s' U N R tot K)
            (and (rowOk w m0 m1 m2 m3 a0 a1 a2 a3 v0 v1 v2 v3 v4) (rowOk w' m0' m1' m2' m3' a0 a1 a2 a3 v0' v1' v2' v3' v4')))
        s) r) t

/-- The form `Σ_ε c ε u ^ ε` in Horner form. -/
noncomputable def ev (c : Nat → Nat) (u0 u1 u2 u3 : Nat) (k : Nat → Bool) : Bool :=
  force u3 fun m01 =>
  force u2 fun m10 =>
  force (Nat.mul m01 u3) fun m02 =>
  force (Nat.mul m01 u2) fun m11 =>
  force (Nat.mul m10 u2) fun m20 =>
  force (Nat.mul m02 u3) fun m03 =>
  force (Nat.mul m02 u2) fun m12 =>
  force (Nat.mul m11 u2) fun m21 =>
  force (Nat.mul m20 u2) fun m30 =>
  force (Nat.mul m03 u3) fun m04 =>
  force (Nat.mul m03 u2) fun m13 =>
  force (Nat.mul m12 u2) fun m22 =>
  force (Nat.mul m21 u2) fun m31 =>
  force (Nat.mul m30 u2) fun m40 =>
  force (Nat.mul m04 u3) fun m05 =>
  force (Nat.mul m04 u2) fun m14 =>
  force (Nat.mul m13 u2) fun m23 =>
  force (Nat.mul m22 u2) fun m32 =>
  force (Nat.mul m31 u2) fun m41 =>
  force (Nat.mul m40 u2) fun m50 =>
  force (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (c (nat_lit 0)) m05) (Nat.mul (c (nat_lit 1)) m14)) (Nat.mul (c (nat_lit 2)) m23)) (Nat.mul (c (nat_lit 3)) m32)) (Nat.mul (c (nat_lit 4)) m41)) (Nat.mul (c (nat_lit 5)) m50)) (Nat.mul u1 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (c (nat_lit 6)) m04) (Nat.mul (c (nat_lit 7)) m13)) (Nat.mul (c (nat_lit 8)) m22)) (Nat.mul (c (nat_lit 9)) m31)) (Nat.mul (c (nat_lit 10)) m40)) (Nat.mul u1 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (c (nat_lit 11)) m03) (Nat.mul (c (nat_lit 12)) m12)) (Nat.mul (c (nat_lit 13)) m21)) (Nat.mul (c (nat_lit 14)) m30)) (Nat.mul u1 (Nat.add (Nat.add (Nat.add (Nat.mul (c (nat_lit 15)) m02) (Nat.mul (c (nat_lit 16)) m11)) (Nat.mul (c (nat_lit 17)) m20)) (Nat.mul u1 (Nat.add (Nat.add (Nat.mul (c (nat_lit 18)) m01) (Nat.mul (c (nat_lit 19)) m10)) (Nat.mul u1 (c (nat_lit 20)))))))))))) (Nat.mul u0 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (c (nat_lit 21)) m04) (Nat.mul (c (nat_lit 22)) m13)) (Nat.mul (c (nat_lit 23)) m22)) (Nat.mul (c (nat_lit 24)) m31)) (Nat.mul (c (nat_lit 25)) m40)) (Nat.mul u1 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (c (nat_lit 26)) m03) (Nat.mul (c (nat_lit 27)) m12)) (Nat.mul (c (nat_lit 28)) m21)) (Nat.mul (c (nat_lit 29)) m30)) (Nat.mul u1 (Nat.add (Nat.add (Nat.add (Nat.mul (c (nat_lit 30)) m02) (Nat.mul (c (nat_lit 31)) m11)) (Nat.mul (c (nat_lit 32)) m20)) (Nat.mul u1 (Nat.add (Nat.add (Nat.mul (c (nat_lit 33)) m01) (Nat.mul (c (nat_lit 34)) m10)) (Nat.mul u1 (c (nat_lit 35)))))))))) (Nat.mul u0 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (c (nat_lit 36)) m03) (Nat.mul (c (nat_lit 37)) m12)) (Nat.mul (c (nat_lit 38)) m21)) (Nat.mul (c (nat_lit 39)) m30)) (Nat.mul u1 (Nat.add (Nat.add (Nat.add (Nat.mul (c (nat_lit 40)) m02) (Nat.mul (c (nat_lit 41)) m11)) (Nat.mul (c (nat_lit 42)) m20)) (Nat.mul u1 (Nat.add (Nat.add (Nat.mul (c (nat_lit 43)) m01) (Nat.mul (c (nat_lit 44)) m10)) (Nat.mul u1 (c (nat_lit 45)))))))) (Nat.mul u0 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (c (nat_lit 46)) m02) (Nat.mul (c (nat_lit 47)) m11)) (Nat.mul (c (nat_lit 48)) m20)) (Nat.mul u1 (Nat.add (Nat.add (Nat.mul (c (nat_lit 49)) m01) (Nat.mul (c (nat_lit 50)) m10)) (Nat.mul u1 (c (nat_lit 51)))))) (Nat.mul u0 (Nat.add (Nat.add (Nat.add (Nat.mul (c (nat_lit 52)) m01) (Nat.mul (c (nat_lit 53)) m10)) (Nat.mul u1 (c (nat_lit 54)))) (Nat.mul u0 (c (nat_lit 55)))))))))))) k

/-- The top bits of `6 * 56` digits. -/
def top1 : Nat := Nat.mul (Nat.pow 2 319) (Nat.div (Nat.pred (Nat.pow 2 107520)) (Nat.pred (Nat.pow 2 320)))

/-- The top bits of `3 * 7 * 6 * 6` digits. -/
def top2 : Nat := Nat.mul (Nat.pow 2 319) (Nat.div (Nat.pred (Nat.pow 2 241920)) (Nat.pred (Nat.pow 2 320)))

/-- The digits of `(Σ u) ^ 5` times `(1 + s) (1 + α)`. -/
def ones5 : Nat := Nat.mul (Nat.pow (Nat.mul (Nat.succ (Nat.pow 2 960)) (Nat.mul (Nat.succ (Nat.pow 2 6720)) (Nat.succ (Nat.pow 2 40320)))) 5) J1

/-- Digitwise `a ≤ b`. -/
noncomputable def dle (H a b : Nat) : Bool := Nat.beq (Nat.land (Nat.sub (Nat.add H b) a) H) H

/-- `Σ_ε multE ε om ^ ε` for the weights `al` on `A` and `be` outside of `A`, in units of `1 / 16`. -/
noncomputable def wt (al be : Nat) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.mul (Nat.pow be 5) cst0) (Nat.mul (Nat.mul al (Nat.pow be 4)) cst1))
    (Nat.add (Nat.mul (Nat.mul (Nat.pow al 2) (Nat.pow be 3)) cst2) (Nat.mul (Nat.mul (Nat.pow al 3) (Nat.pow be 2)) cst3)))
    (Nat.add (Nat.mul (Nat.mul (Nat.pow al 4) be) cst4) (Nat.mul (Nat.pow al 5) cst5))

/-- The number whose coefficients have to be nonnegative: the weights of the atoms are inserted in the form with the coefficients in `Kt`. -/
noncomputable def last (L : Leaf) (Kt : Nat) : Bool :=
  and (and (and (Nat.ble L.a0 L.a1) (Nat.ble L.a1 1000)) (and (and (Nat.ble L.z0 L.z1) (Nat.ble L.z1 1024)) (and (Nat.ble L.t0 L.t1)
    (Nat.ble (Nat.mul (Nat.mul (Nat.sub 1000 L.a0) L.z1) L.t1) (Nat.mul L.a0 2097152))))) (
  force (Nat.add (Nat.sub 1000 L.a0) (Nat.shiftLeft (Nat.sub 1000 L.a1) 960)) fun b =>
  force (Nat.mul b (Nat.add L.z0 (Nat.shiftLeft L.z1 6720))) fun bz =>
  force (Nat.mul bz (Nat.add L.t0 (Nat.shiftLeft L.t1 40320))) fun u1 =>
  force (Nat.mul 2048 (Nat.succ (Nat.pow 2 40320))) fun o3 =>
  force (Nat.mul bz o3) fun u2 =>
  force (Nat.mul (Nat.mul b (Nat.add (Nat.sub 1024 L.z0) (Nat.shiftLeft (Nat.sub 1024 L.z1) 6720))) o3) fun u3 =>
  force (Nat.sub (Nat.mul (Nat.mul (Nat.add L.a0 (Nat.shiftLeft L.a1 960)) (Nat.mul 1024 (Nat.succ (Nat.pow 2 6720)))) o3) u1) fun u0 =>
  ev (fun i => Nat.mod (Nat.shiftRight Kt (Nat.mul 1920 i)) (Nat.pow 2 1920)) u0 u1 u2 u3 fun E =>
  force top2 fun H => dle H (Nat.mul (Nat.mul (Nat.add (Nat.mul (Nat.pow 2 120) (Nat.succ (Nat.pow 2 320))) (pr L.sg L.sg')) (Nat.pow 2097152000 5)) ones5) E)

/-- `S` (the multipliers of the edge types) is large enough, and `Kt` is the difference of the two sides. -/
noncomputable def fin (L : Leaf) (f1 U N R S : Nat) : Bool :=
  force top1 fun H =>
  force (Nat.add (Nat.mul (Nat.mul (Nat.pow 2 120) onesE) (Nat.mul (Nat.succ (Nat.pow 2 320)) J1))
    (Nat.mul 1000000 (Nat.add (Nat.mul (Nat.mul (pr L.w L.w') L.T.pk) onesE)
      (Nat.mul L.TT.pk (Nat.add (Nat.add (Nat.mul (pr L.m0 L.m0') ei0) (Nat.mul (pr L.m1 L.m1') ei1)) (Nat.add (Nat.mul (pr L.m2 L.m2') ei2)
        (Nat.mul (pr L.m3 L.m3') ei3))))))) fun pos =>
  force (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.mul 81 (Nat.pow 2 30)) R) (Nat.mul 40000000 f1)) J1) (Nat.mul 81000 S)) fun neg =>
  force (Nat.sub pos neg) fun Kt =>
  and (and (and (and (Nat.beq (Nat.land S H) 0) (dle H S (Nat.shiftRight H 119))) (dle H (Nat.mul 1000 U) (Nat.add (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.pow 2 30) N)
    (Nat.mul 1000 f1)) J1) S) nocc))) (and (Nat.beq (Nat.land Kt H) 0) (Nat.beq (Nat.add Kt neg) pos))) (last L Kt)

/-- Digitwise `max (b - a) 0`, for the multipliers of the edge types. Nothing has to be proved about it, because the result is checked by `fin`. -/
noncomputable def pos' (a b : Nat) (k : Nat → Bool) : Bool :=
  force top1 fun H => force (Nat.sub (Nat.add H b) a) fun D => force (Nat.land D H) fun M => force (Nat.land D (Nat.sub M (Nat.shiftRight M 319))) k

/-- One loop with the bounds `C`, `P` of a class of types. -/
noncomputable def loopL (L : Leaf) (C P : Quad) (t : Tx) :
    Rw → Rw → Nat → Nat → Nat → Nat → (Rw → Rw → Nat → Nat → Nat → Nat → Bool) → Bool :=
  force C.pk fun C => force P.pk fun P => force L.A1.pk fun A1 => force L.B1.pk fun B1 => force L.A2.pk fun A2 => force L.B2.pk fun B2 =>
  force L.A3.pk fun A3 => force L.B3.pk fun B3 => force L.A4.pk fun A4 => force L.B4.pk fun B4 => force (Nat.mul (Nat.sub 1000 L.kc) L.d1) fun nB =>
  force (Nat.add (Nat.mul 1000 L.kc) nB) fun nA =>
  force (pr L.m0 L.m0') fun M0 => force (pr L.m1 L.m1') fun M1 => force (pr L.m2 L.m2') fun M2 => force (pr L.m3 L.m3') fun M3 =>
  loop L.w L.m0 L.m1 L.m2 L.m3 L.w' L.m0' L.m1' L.m2' L.m3' M0 M1 M2 M3 C P A1 B1 A2 B2 A3 B3 A4 B4 L.k L.kc nA nB t

/-- The bounds for the size of the data. -/
def Leaf.small (L : Leaf) : Bool :=
  and (and (and (and L.A.ok L.PA.ok) (and L.B.ok L.PB.ok)) (and (and L.G.ok L.PG.ok) (and L.V.ok L.PV.ok)))
    (and (and (and (and L.A1.ok L.B1.ok) (and L.A2.ok L.B2.ok)) (and (and L.A3.ok L.B3.ok) (and L.A4.ok L.B4.ok)))
      (and (and (and L.T.ok L.TT.ok) (Nat.ble (Nat.add (Nat.add (Nat.add (Nat.add L.n1 L.n2) (Nat.add L.w L.sg)) (Nat.add (Nat.add L.m0 L.m1) (Nat.add L.m2 L.m3)))
        (Nat.add (Nat.add (Nat.add L.n1' L.n2') (Nat.add L.w' L.sg')) (Nat.add (Nat.add L.m0' L.m1') (Nat.add L.m2' L.m3')))) 1099511627776)) (and (Nat.ble (Nat.add (Nat.add L.al1 L.be1) (Nat.add L.al2 L.be2)) 128) (Nat.ble (Nat.add (Nat.add L.k L.kc) L.d1) 3000))))

/-- The checker for the multipliers of a leaf. -/
noncomputable def chk (L : Leaf) : Bool :=
  and L.small
  (loopL L L.A L.PA txG L.rows L.rows' 0 0 0 0 fun r s U N R tot => loopL L L.B L.PB txA r s U N R tot fun r s U N R tot =>
  loopL L L.G L.PG txN r s U N R tot fun r s U N R tot => loopL L L.V L.PV txU r s U N R tot fun _ _ U N R tot =>
  and (Nat.ble tot 17592186044416)
    (force (Nat.mul 1024 (Nat.add (Nat.mul (pr L.n1 L.n1') (wt L.al1 L.be1)) (Nat.mul (pr L.n2 L.n2') (wt L.al2 L.be2)))) fun f1 =>
      pos' (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.pow 2 30) N) (Nat.mul 1000 f1)) J1) nocc) (Nat.mul 1000 U) fun S => fin L f1 U N R S))

end PowersFive.Low
