/-!
# The checker for the certificates of Lemmas 3.13 and 3.15 (no Mathlib)

Natural numbers only; all roundings go outwards. `gen/model.py` is the same algorithm in Python.
Scales: `S` for `a, e, ζ, r`; `FS` for `f`; `K` for slopes, heights and rows; `R = 10^9` for multipliers.
The functions are written so that the kernel evaluates them quickly (raw literals, `force`).
-/
namespace Turan5.Checker

/-- `k x`, but the kernel evaluates `x` first. -/
noncomputable def force {α : Type} (x : Nat) (k : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (k (nat_lit 0)) (fun n _ => k (Nat.succ n)) x

theorem force_eq {α : Type} (x : Nat) (k : Nat → α) : force x k = k x := by cases x <;> rfl

/-- Lists of vectors in `ℕ⁴`. -/
inductive L | nil | cons (a b c d : Nat) (l : L)

/-! ### Packed 5-linear forms -/

/-- Insert the vector `(a, b, c, d)` in the first argument of the packed form `T`; one quarter of `T` has `s` bits, `m = 2 ^ s`. -/
def con (s s2 s3 m T a b c d : Nat) : Nat :=
  Nat.add (Nat.add (Nat.mul a (Nat.mod T m)) (Nat.mul b (Nat.mod (Nat.shiftRight T s) m)))
    (Nat.add (Nat.mul c (Nat.mod (Nat.shiftRight T s2) m)) (Nat.mul d (Nat.shiftRight T s3)))

/-- All values of a linear form at the packed vectors `X` are at most `B`; `C = (2^(W-1) + B) * ones`, `H = 2^(W-1) * ones`. -/
def lin (W W2 W3 m C H X0 X1 X2 X3 T : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.sub C (con W W2 W3 m T X0 X1 X2 X3)) H) H

/-- Add 64 higher bits of `T` to `T`: only the lowest field grows, by less than `2 ^ 64`. The kernel hashes a literal by its
low 64 bits, which are often zero for all forms of a box; with this step the hashes differ. -/
def salt (T : Nat) : Nat := Nat.add T (Nat.mod (Nat.shiftRight T (nat_lit 128)) (nat_lit 18446744073709551616))

/-- Insert each vector `v` of the list and continue with the list that starts with `v`. -/
noncomputable def lev (s s2 s3 m : Nat) (k : L → Nat → Bool) (l : L) (T : Nat) : Bool :=
  L.rec (motive := fun _ => Bool) true
    (fun a b c d vs ih => cond (force (salt (con s s2 s3 m T a b c d)) (k (L.cons a b c d vs))) ih false) l

/-- The packed coordinates of the vectors of a list, and the number `Σ 2^(W i)`. -/
noncomputable def packL (z : Nat) (l : L) (k : Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  L.rec (motive := fun _ => (Nat → Nat → Nat → Nat → Nat → Bool) → Bool) (fun k => k (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0))
    (fun a b c d _ ih k => ih fun x0 x1 x2 x3 o =>
      force (Nat.add a (Nat.mul z x0)) fun x0 => force (Nat.add b (Nat.mul z x1)) fun x1 =>
      force (Nat.add c (Nat.mul z x2)) fun x2 => force (Nat.add d (Nat.mul z x3)) fun x3 =>
      force (Nat.succ (Nat.mul z o)) fun o => k x0 x1 x2 x3 o) l k

/-- Is the vector in the list? -/
noncomputable def mem (a b c d : Nat) (l : L) : Bool :=
  L.rec (motive := fun _ => Bool) false
    (fun a' b' c' d' _ ih =>
      cond (Nat.beq d d') (cond (Nat.beq a a') (cond (Nat.beq b b') (cond (Nat.beq c c') true ih) ih) ih) ih) l

/-- Remove repeated vectors. -/
noncomputable def dedup (l : L) (k : L → Bool) : Bool :=
  L.rec (motive := fun _ => (L → Bool) → Bool) (fun k => k L.nil)
    (fun a b c d _ ih k => ih fun l => cond (mem a b c d l) (k l) (k (L.cons a b c d l))) l k

/-- Number of bits of a field. -/
def W : Nat := nat_lit 384

/-- All values of the packed form `T` at five vectors of the list are at most `B`. -/
noncomputable def le5 (B : Nat) (l : L) (T : Nat) : Bool :=
  dedup l fun l =>
  force (Nat.pow (nat_lit 2) (nat_lit 384)) fun z =>
  packL z l fun x0 x1 x2 x3 o =>
  force (Nat.pow (nat_lit 2) (nat_lit 383)) fun h =>
  force (Nat.mul (Nat.add h B) o) fun C => force (Nat.mul h o) fun H =>
  force (Nat.pow (nat_lit 2) (nat_lit 1536)) fun m2 => force (Nat.pow (nat_lit 2) (nat_lit 6144)) fun m3 =>
  force (Nat.pow (nat_lit 2) (nat_lit 24576)) fun m4 => force (Nat.pow (nat_lit 2) (nat_lit 98304)) fun m5 =>
  lev (nat_lit 98304) (nat_lit 196608) (nat_lit 294912) m5
    (lev (nat_lit 24576) (nat_lit 49152) (nat_lit 73728) m4
      (lev (nat_lit 6144) (nat_lit 12288) (nat_lit 18432) m3
        (lev (nat_lit 1536) (nat_lit 3072) (nat_lit 4608) m2
          fun _ => lin (nat_lit 384) (nat_lit 768) (nat_lit 1152) z C H x0 x1 x2 x3))) l T

/-! ### The coefficients of the dual bound -/

/-- Field `i` of the packed multipliers (40 bits each). -/
def fld (w i : Nat) : Nat := Nat.mod (Nat.shiftRight w (Nat.mul (nat_lit 40) i)) (nat_lit 1099511627776)

/-- A pattern `φ` of five atoms. `mB`: number of entries in `B`; `ok`: the pattern is allowed;
for `i = 0, …, 3` the number `ci` of entries in the atom `i` and the number `qi` of the pattern without one of them
(`0` if `ci = 0`); `mask = Σ 2^(W * pos)` over all positions of the pattern in the packed form. -/
inductive Pats
  | nil
  | cons (ok mB c0 c1 c2 c3 q0 q1 q2 q3 mask : Nat) (l : Pats)

/-- The multipliers of one projection: `w0 … w3` are `ω_i + Ω`, `x1 x2 x3` the packed `ξ` of the three rows. -/
structure Mult where
  (w0 w1 w2 w3 x1 x2 x3 : Nat)

/-- The rows: `x + y ≤ a`; `kp x + y ≤ kp a + h2 (a + b)`; `km x + y ≤ b + h3 (a + b) - z (a + b)`; all at scale `K`. -/
structure Rows where
  (kp h2 km h3 z : Nat)

/-- `Σ_{i ∈ φ ∩ A} ξ_{φ - i}` -/
def sA (x c0 c1 q0 q1 : Nat) : Nat := Nat.add (Nat.mul c0 (fld x q0)) (Nat.mul c1 (fld x q1))

variable (K Om : Nat)

/-- The coefficient `c_φ` of the dual bound, multiplied by `405 K R` and shifted by `200 K Ω`; `p = Ω + R ± π_j`. -/
noncomputable def coef (r : Rows) (w : Mult) (p : Nat) (ok c0 c1 c2 c3 q0 q1 q2 q3 : Nat) : Nat :=
  force (Nat.add (Nat.add (Nat.mul c0 w.w0) (Nat.mul c1 w.w1)) (Nat.add (Nat.mul c2 w.w2) (Nat.mul c3 w.w3))) fun om =>
  force (sA w.x1 c0 c1 q0 q1) fun a1 => force (sA w.x1 c2 c3 q2 q3) fun b1 =>
  force (sA w.x2 c0 c1 q0 q1) fun a2 => force (sA w.x2 c2 c3 q2 q3) fun b2 =>
  force (sA w.x3 c0 c1 q0 q1) fun a3 => force (sA w.x3 c2 c3 q2 q3) fun b3 =>
  Nat.add
    (Nat.sub
      (Nat.add (Nat.mul (Nat.mul (nat_lit 40) K) om)
        (Nat.mul (nat_lit 81)
          (Nat.add (Nat.mul K (Nat.add a1 b3))
            (Nat.add (Nat.add (Nat.mul r.kp a2) (Nat.mul r.h2 (Nat.add a2 b2))) (Nat.mul r.h3 (Nat.add a3 b3))))))
      (Nat.mul (nat_lit 81) (Nat.mul r.z (Nat.add a3 b3))))
    (Nat.mul (Nat.mul (nat_lit 81) ok)
      (Nat.sub (Nat.mul (nat_lit 5) (Nat.mul K (Nat.add p Om)))
        (Nat.add (Nat.add (Nat.mul K (Nat.add om (Nat.mul (nat_lit 5) Om))) (Nat.mul K (Nat.add (Nat.add a1 b1) (Nat.add b2 b3))))
          (Nat.add (Nat.mul r.kp a2) (Nat.mul r.km a3)))))

/-- The packed form `Σ_φ c_φ mask_φ`, if all `c_φ` are at most `2 ^ 120`; `P` holds the five numbers `p` for `j = 1, …, 5`. -/
noncomputable def form (r : Rows) (w : Mult) (P : Nat) (l : Pats) (k : Nat → Bool) : Bool :=
  Pats.rec (motive := fun _ => (Nat → Bool) → Bool) (fun k => k (nat_lit 0))
    (fun ok mB c0 c1 c2 c3 q0 q1 q2 q3 mask _ ih k =>
      force (coef K Om r w (fld P (Nat.pred mB)) ok c0 c1 c2 c3 q0 q1 q2 q3) fun c =>
      cond (Nat.ble c (nat_lit 1329227995784915872903807060280344576))
        (ih fun T => force (Nat.add (Nat.mul c mask) T) k) false) l k

/-! ### Boxes -/

/-- The coordinates of every vector of the list have the sum `D`. -/
noncomputable def sums (D : Nat) (l : L) : Bool :=
  L.rec (motive := fun _ => Bool) true
    (fun a b c d _ ih => cond (Nat.beq (Nat.add (Nat.add a b) (Nat.add c d)) D) ih false) l

/-- `⌈x / y⌉` -/
def cdiv (x y : Nat) : Nat := Nat.div (Nat.add x (Nat.pred y)) y
def nmin (x y : Nat) : Nat := cond (Nat.ble x y) x y
def nmax (x y : Nat) : Nat := cond (Nat.ble x y) y x

/-- Scales: `S = 16384000`, `K = 6400 S`, `FS = 1024`, `R = 10^9`, `Ω = 10^11`. -/
def S : Nat := nat_lit 16384000
def KK : Nat := nat_lit 104857600000
def OM : Nat := nat_lit 100000000000

/-- A box of parameters `(a, z, r, f)` with `z = e` (high intercept) or `z = ζ` (low intercept). -/
structure Box where
  (al zl rl fl ah zh rh fh : Nat)

/-- The data for a final box: multipliers for both projections, prices, and the bounds for the two forms. -/
structure Data where
  (w0 w1 : Mult) (P0 P1 B0 B1 : Nat)

/-- Height (scale `K`) of the line with slope `k / K` through `(r, r)` at `d = d4 / (4 S)`, times `4 S`. -/
def hgt (d4 k r : Nat) : Nat := Nat.add (Nat.mul k d4) (Nat.mul (Nat.sub KK k) (Nat.mul (nat_lit 4) r))

/-- The vector `(d, a - d, b - y, y)` at scale `K`; `A = K a`. -/
def vec (A d y : Nat) (l : L) : L := L.cons d (Nat.sub A d) (Nat.sub (Nat.sub KK A) y) y l

/-- The two vectors `(1 - f) (t, a - t, b - y, y) + f (p0, p1, p2, p3)` for `f = fl, fh`, at scale `FS K`. -/
noncomputable def mix (A t y fl fh p0 p1 p2 p3 : Nat) (l : L) : L :=
  let g := fun f l =>
    L.cons (Nat.add (Nat.mul (Nat.sub (nat_lit 1024) f) t) (Nat.mul f p0))
      (Nat.add (Nat.mul (Nat.sub (nat_lit 1024) f) (Nat.sub A t)) (Nat.mul f p1))
      (Nat.add (Nat.mul (Nat.sub (nat_lit 1024) f) (Nat.sub (Nat.sub KK A) y)) (Nat.mul f p2))
      (Nat.add (Nat.mul (Nat.sub (nat_lit 1024) f) y) (Nat.mul f p3)) l
  g fl (g fh l)

/-- Evaluate all entries of a list. -/
noncomputable def forceL (l : L) (k : L → Bool) : Bool :=
  L.rec (motive := fun _ => (L → Bool) → Bool) (fun k => k L.nil)
    (fun a b c d _ ih k => ih fun l => force a fun a => force b fun b => force c fun c => force d fun d => k (L.cons a b c d l)) l k

/-- The final test for two lists of vectors and three rows. -/
noncomputable def test (pats : Pats) (r : Rows) (d : Data) (l0 l1 : L) : Bool :=
  forceL l0 fun l0 => forceL l1 fun l1 =>
  cond (sums (nat_lit 104857600000) l0) (cond (sums (nat_lit 107374182400000) l1)
    (form (nat_lit 104857600000) (nat_lit 100000000000) r d.w0 d.P0 pats fun T0 =>
      cond (le5 d.B0 l0 T0)
        (form (nat_lit 104857600000) (nat_lit 100000000000) r d.w1 d.P1 pats fun T1 =>
          le5 d.B1 l1 T1) false) false) false

/-! ### From a box to the vectors and rows -/

/-- `6400 x`: from scale `S` to scale `K`. -/
def up (x : Nat) : Nat := Nat.mul (nat_lit 6400) x

/-- Lower and upper height (scale `K`) of the supporting line at `d = b / 4`, for one end `a` of the box (`t4 = S - a`). -/
def lowY (km rl t4 : Nat) : Nat := Nat.div (hgt t4 km rl) (nat_lit 65536000)
def highY (kp rh ah t4 : Nat) : Nat :=
  cond (Nat.ble (Nat.mul (nat_lit 4) rh) (Nat.sub S ah)) (cdiv (hgt t4 kp rh) (nat_lit 65536000)) (Nat.mul (nat_lit 1600) t4)

/-- The vectors of the left witness for one end `a` of the box (Lemma 3.9). -/
def leftV (a y0 y1 rl rh : Nat) (l : L) : L :=
  let A := up a
  let t := Nat.mul (nat_lit 1600) (Nat.sub S a)
  vec A (up rl) (up rl) (vec A (up rh) (up rh) (vec A t y0 (vec A t y1 l)))

/-- Heights (scale `K`) of the line at `d = 0.03 a`, `d` at scale `K`. -/
def lowD (km rl d : Nat) : Nat := Nat.div (Nat.add (Nat.mul km d) (Nat.mul (Nat.sub KK km) (up rl))) KK
def highD (kp rh d : Nat) : Nat := cdiv (Nat.add (Nat.mul kp d) (Nat.mul (Nat.sub KK kp) (up rh))) KK

/-- The vectors of the left witness for one end `a` in case (b) of the proof of Lemma 3.15. -/
def leftB (a km kp rl rh : Nat) (l : L) : L :=
  let A := up a
  let d := Nat.mul (nat_lit 192) a
  let t := Nat.mul (nat_lit 1600) (Nat.sub S a)
  vec A d (lowD km rl d) (vec A d (highD kp rh d) (vec A t (lowD km rl t) (vec A t (highD kp rh t) l)))

/-- The vectors of the right witness for one end `a`, high intercept. -/
noncomputable def rightH (a y0 y1 el eh fl fh : Nat) (l : L) : L :=
  let A := up a
  let t := Nat.mul (nat_lit 1600) (Nat.sub S a)
  let g := fun y e l => mix A t y fl fh (up (Nat.sub a e)) (up e) (nat_lit 0) (up (Nat.sub S a)) l
  g y0 el (g y0 eh (g y1 el (g y1 eh l)))

/-- The vectors of the right witness for one end `a`, low intercept. -/
noncomputable def rightL (a y0 y1 zl zh fl fh : Nat) (l : L) : L :=
  let A := up a
  let t := Nat.mul (nat_lit 1600) (Nat.sub S a)
  mix A t y0 fl fh A (nat_lit 0) (up zh) (up (Nat.sub (Nat.sub S a) zh))
    (mix A t y1 fl fh A (nat_lit 0) (up zl) (up (Nat.sub (Nat.sub S a) zl)) l)

/-- Final box, high intercept; `st`: the information `r > 0` is available. -/
noncomputable def leafH (pats : Pats) (st : Bool) (b : Box) (d : Data) : Bool :=
  cond (or (Nat.blt (Nat.mul (nat_lit 2) b.ah) (Nat.add S b.zl)) (Nat.blt (Nat.sub S b.al) (Nat.mul (nat_lit 4) b.rl))) true <|
  force (nmax b.al (Nat.div (Nat.add S b.zl) (nat_lit 2))) fun al =>
  force (nmin b.zh (Nat.sub (Nat.mul (nat_lit 2) b.ah) S)) fun eh =>
  force (nmin b.rh (cdiv (Nat.sub S al) (nat_lit 4))) fun rh =>
  force (Nat.div (Nat.mul KK (Nat.sub (Nat.sub S b.ah) rh)) (Nat.sub (Nat.sub b.ah b.zl) rh)) fun km =>
  force (cond (Nat.blt (Nat.add eh b.rl) al)
    (nmin KK (cdiv (Nat.mul KK (Nat.sub (Nat.sub S al) b.rl)) (Nat.sub (Nat.sub al eh) b.rl))) KK) fun kp =>
  force (cdiv (Nat.mul (Nat.sub KK kp) rh) S) fun h2 => force (cdiv (Nat.mul km eh) S) fun h3 =>
  force (lowY km b.rl (Nat.sub S al)) fun y0 => force (highY kp rh b.ah (Nat.sub S al)) fun y1 =>
  force (lowY km b.rl (Nat.sub S b.ah)) fun Y0 => force (highY kp rh b.ah (Nat.sub S b.ah)) fun Y1 =>
  test pats ⟨kp, h2, km, h3, nat_lit 0⟩ d
    (cond (and (Nat.ble (nat_lit 10485760) al) (and (Nat.ble b.ah (nat_lit 10731520)) (and (Nat.ble eh (nat_lit 655360)) (Nat.ble rh (nat_lit 81920)))))
      (cond (or st (Nat.blt (nat_lit 0) b.rl)) (leftB al km kp b.rl rh (leftB b.ah km kp b.rl rh L.nil))
        (cond (Nat.beq rh (nat_lit 0)) (vec (up al) (nat_lit 0) (nat_lit 0) (vec (up b.ah) (nat_lit 0) (nat_lit 0) L.nil))
          (leftV al y0 y1 b.rl rh (leftV b.ah Y0 Y1 b.rl rh L.nil))))
      (leftV al y0 y1 b.rl rh (leftV b.ah Y0 Y1 b.rl rh L.nil)))
    (rightH al y0 y1 b.zl eh b.fl b.fh (rightH b.ah Y0 Y1 b.zl eh b.fl b.fh L.nil))

/-- Final box, low intercept. -/
noncomputable def leafL (pats : Pats) (b : Box) (d : Data) : Bool :=
  cond (or (Nat.blt (Nat.add (Nat.mul (nat_lit 41) (Nat.sub S b.al)) (nat_lit 81)) (Nat.mul (nat_lit 81) b.zl)) (Nat.blt (Nat.sub S b.al) (Nat.mul (nat_lit 4) b.rl))) true <|
  force (nmin b.rh (cdiv (Nat.sub S b.al) (nat_lit 4))) fun rh =>
  force (nmin b.zh (Nat.succ (cdiv (Nat.mul (nat_lit 41) (Nat.sub S b.al)) (nat_lit 81)))) fun zh =>
  force (Nat.div (Nat.mul KK (Nat.sub (Nat.sub S b.ah) (Nat.add zh rh))) (Nat.sub b.ah rh)) fun km =>
  force (nmin KK (cdiv (Nat.mul KK (Nat.sub (Nat.sub (Nat.sub S b.al) b.zl) b.rl)) (Nat.sub b.al b.rl))) fun kp =>
  force (cdiv (Nat.mul (Nat.sub KK kp) rh) S) fun h2 => force (up b.zl) fun z =>
  force (lowY km b.rl (Nat.sub S b.al)) fun y0 => force (highY kp rh b.ah (Nat.sub S b.al)) fun y1 =>
  force (lowY km b.rl (Nat.sub S b.ah)) fun Y0 => force (highY kp rh b.ah (Nat.sub S b.ah)) fun Y1 =>
  test pats ⟨kp, h2, km, nat_lit 0, z⟩ d
    (leftV b.al y0 y1 b.rl rh (leftV b.ah Y0 Y1 b.rl rh L.nil))
    (rightL b.al y0 y1 b.zl zh b.fl b.fh (rightL b.ah Y0 Y1 b.zl zh b.fl b.fh L.nil))

/-- `|ω_i| ≤ 100` -/
def okMult (w : Mult) : Bool :=
  and (and (Nat.ble w.w0 (nat_lit 200000000000)) (Nat.ble w.w1 (nat_lit 200000000000)))
    (and (Nat.ble w.w2 (nat_lit 200000000000)) (Nat.ble w.w3 (nat_lit 200000000000)))

/-- The numerical conditions on the data: `P0 + P1 = 2 (Ω + R)` in all five fields, `|ω_i| ≤ 100`, and `B0 / K^5 + B1 / (FS K)^5`
is smaller than `400 K (R + Ω - 10)`; the number `10 = R / 10^8` is the margin that is used for the stability theorem. -/
def okData (d : Data) : Bool :=
  let c := fun i => Nat.beq (Nat.add (fld d.P0 i) (fld d.P1 i)) (nat_lit 202000000000)
  and (and (okMult d.w0) (okMult d.w1)) <|
  and (and (c (nat_lit 0)) (and (c (nat_lit 1)) (and (c (nat_lit 2)) (and (c (nat_lit 3)) (c (nat_lit 4))))))
    (Nat.blt (Nat.add (Nat.mul d.B0 (Nat.pow (nat_lit 1024) (nat_lit 5))) d.B1)
      (Nat.mul (Nat.mul (nat_lit 400) (Nat.mul KK (nat_lit 100999999990))) (Nat.pow (Nat.mul (nat_lit 1024) KK) (nat_lit 5))))

/-- A subdivision with the data of its final boxes. `split j`: halve the coordinate `j`; `zero`: the parts `r = 0` and `r > 0`. -/
inductive Tree
  | leaf (d : Data)
  | split (j : Nat) (l h : Tree)
  | zero (l h : Tree)

end Turan5.Checker
