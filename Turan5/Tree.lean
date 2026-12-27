import Turan5.Pats

/-! # Subdivisions of a box, checked by the kernel (no Mathlib) -/

namespace Turan5.Checker

/-- Boolean form of `BoxOK`. -/
def boxB (b : Box) : Bool :=
  and (Nat.ble (nat_lit 851968000) (Nat.mul (nat_lit 100) b.al)) <| and (Nat.ble b.al b.ah) <|
  and (Nat.ble (Nat.mul (nat_lit 1000) b.ah) (nat_lit 10731520000)) <| and (Nat.ble b.zl b.zh) <|
  and (Nat.ble b.rl b.rh) <| and (Nat.ble (Nat.mul (nat_lit 100) b.rh) (nat_lit 196608000)) <|
  and (Nat.ble b.fl b.fh) (Nat.ble b.fh (nat_lit 1024))

def mid (x y : Nat) : Nat := Nat.div (Nat.add x y) (nat_lit 2)

/-- The two parts of a box that is divided in the coordinate `j`. -/
noncomputable def halves (j : Nat) (b : Box) (k : Box → Box → Bool) : Bool :=
  cond (Nat.beq j (nat_lit 0))
    (force (mid b.al b.ah) fun m => k ⟨b.al, b.zl, b.rl, b.fl, m, b.zh, b.rh, b.fh⟩ ⟨m, b.zl, b.rl, b.fl, b.ah, b.zh, b.rh, b.fh⟩) <|
  cond (Nat.beq j (nat_lit 1))
    (force (mid b.zl b.zh) fun m => k ⟨b.al, b.zl, b.rl, b.fl, b.ah, m, b.rh, b.fh⟩ ⟨b.al, m, b.rl, b.fl, b.ah, b.zh, b.rh, b.fh⟩) <|
  cond (Nat.beq j (nat_lit 2))
    (force (mid b.rl b.rh) fun m => k ⟨b.al, b.zl, b.rl, b.fl, b.ah, b.zh, m, b.fh⟩ ⟨b.al, b.zl, m, b.fl, b.ah, b.zh, b.rh, b.fh⟩)
    (force (mid b.fl b.fh) fun m => k ⟨b.al, b.zl, b.rl, b.fl, b.ah, b.zh, b.rh, m⟩ ⟨b.al, b.zl, b.rl, m, b.ah, b.zh, b.rh, b.fh⟩)

/-- Check a subdivision; `leaf st b d` is the test of a final box. -/
noncomputable def chk (leaf : Bool → Box → Data → Bool) (t : Tree) : Bool → Box → Bool :=
  Tree.rec (motive := fun _ => Bool → Box → Bool)
    (fun d st b => and (boxB b) (and (leaf st b d) (okData d)))
    (fun j _ _ l h st b => halves j b fun b0 b1 => and (l st b0) (h st b1))
    (fun _ _ l h _ b => and (l false ⟨b.al, b.zl, b.rl, b.fl, b.ah, b.zh, nat_lit 0, b.fh⟩) (h true b)) t

/-- High intercept. -/
noncomputable def chkH (t : Tree) (st : Bool) (b : Box) : Bool := chk (leafH pats) t st b
/-- Low intercept: in addition `ζ ≤ 0.244`. -/
noncomputable def chkL (t : Tree) (b : Box) : Bool :=
  chk (fun _ b d => and (Nat.ble (Nat.mul (nat_lit 1000) b.zh) (nat_lit 3997696000)) (leafL pats b d)) t false b

/-- Data for boxes that are empty. -/
def noData : Data := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0⟩,
  nat_lit 0x2f082364002f082364002f082364002f082364002f08236400, nat_lit 0x0, nat_lit 0, nat_lit 0⟩

end Turan5.Checker
