import Turan5.Middle
import Turan5.Tree

/-! # A checked subdivision covers its box -/

namespace Turan5
open Checker

/-- Every point of the box (with `0 < r` if `st`) lies in a final box that passes the test for a high intercept. -/
def CovH (st : Bool) (b : Box) : Prop :=
  ∀ a e r f : ℝ, InBox b a e r f → 0 ≤ r → (st = true → 0 < r) →
    ∃ (st' : Bool) (b' : Box) (d : Data), BoxOK b' ∧ InBox b' a e r f ∧ (st' = true → 0 < r) ∧
      leafH pats st' b' d = true ∧ okData d = true

/-- The same for a low intercept. -/
def CovL (b : Box) : Prop :=
  ∀ a ζ r f : ℝ, InBox b a ζ r f → 0 ≤ r →
    ∃ (b' : Box) (d : Data), BoxOK b' ∧ 1000 * b'.zh ≤ 244 * S ∧ InBox b' a ζ r f ∧ leafL pats b' d = true ∧ okData d = true

theorem boxOK_of {b : Box} (h : boxB b = true) : BoxOK b := by
  simp only [boxB, Bool.and_eq_true, Nat.ble_eq] at h
  simp only [Nat.mul_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- General covering lemma for `chk`. -/
theorem chk_cover (leaf : Bool → Box → Data → Bool) (t : Tree) : ∀ (st : Bool) (b : Box), chk leaf t st b = true →
    ∀ a e r f : ℝ, InBox b a e r f → 0 ≤ r → (st = true → 0 < r) →
      ∃ (st' : Bool) (b' : Box) (d : Data), BoxOK b' ∧ InBox b' a e r f ∧ (st' = true → 0 < r) ∧
        leaf st' b' d = true ∧ okData d = true := by
  induction t with
  | leaf d =>
    intro st b h a e r f hb hr hst
    have h' : (boxB b && (leaf st b d && okData d)) = true := h
    simp only [Bool.and_eq_true] at h'
    exact ⟨st, b, d, boxOK_of h'.1, hb, hst, h'.2.1, h'.2.2⟩
  | split j l h ihl ihh =>
    intro st b hc a e r f hb hr hst
    have h' : halves j b (fun b0 b1 => chk leaf l st b0 && chk leaf h st b1) = true := hc
    obtain ⟨⟨a0, a1⟩, ⟨e0, e1⟩, ⟨r0, r1⟩, f0, f1⟩ := hb
    simp only [halves, force_eq, cond_eq_ite] at h'
    split_ifs at h' with j0 j1 j2 <;> simp only [Bool.and_eq_true] at h'
    · rcases le_total a ((mid b.al b.ah : ℕ) / S : ℝ) with hh | hh
      · exact ihl _ _ h'.1 a e r f ⟨⟨a0, hh⟩, ⟨e0, e1⟩, ⟨r0, r1⟩, f0, f1⟩ hr hst
      · exact ihh _ _ h'.2 a e r f ⟨⟨hh, a1⟩, ⟨e0, e1⟩, ⟨r0, r1⟩, f0, f1⟩ hr hst
    · rcases le_total e ((mid b.zl b.zh : ℕ) / S : ℝ) with hh | hh
      · exact ihl _ _ h'.1 a e r f ⟨⟨a0, a1⟩, ⟨e0, hh⟩, ⟨r0, r1⟩, f0, f1⟩ hr hst
      · exact ihh _ _ h'.2 a e r f ⟨⟨a0, a1⟩, ⟨hh, e1⟩, ⟨r0, r1⟩, f0, f1⟩ hr hst
    · rcases le_total r ((mid b.rl b.rh : ℕ) / S : ℝ) with hh | hh
      · exact ihl _ _ h'.1 a e r f ⟨⟨a0, a1⟩, ⟨e0, e1⟩, ⟨r0, hh⟩, f0, f1⟩ hr hst
      · exact ihh _ _ h'.2 a e r f ⟨⟨a0, a1⟩, ⟨e0, e1⟩, ⟨hh, r1⟩, f0, f1⟩ hr hst
    · rcases le_total f ((mid b.fl b.fh : ℕ) / 1024 : ℝ) with hh | hh
      · exact ihl _ _ h'.1 a e r f ⟨⟨a0, a1⟩, ⟨e0, e1⟩, ⟨r0, r1⟩, f0, hh⟩ hr hst
      · exact ihh _ _ h'.2 a e r f ⟨⟨a0, a1⟩, ⟨e0, e1⟩, ⟨r0, r1⟩, hh, f1⟩ hr hst
  | zero l h ihl ihh =>
    intro st b hc a e r f hb hr hst
    have h' : (chk leaf l false ⟨b.al, b.zl, b.rl, b.fl, b.ah, b.zh, 0, b.fh⟩ && chk leaf h true b) = true := hc
    simp only [Bool.and_eq_true] at h'
    rcases hr.eq_or_lt with hh | hh
    · obtain ⟨⟨a0, a1⟩, ⟨e0, e1⟩, ⟨r0, r1⟩, f0, f1⟩ := hb
      exact ihl _ _ h'.1 a e r f ⟨⟨a0, a1⟩, ⟨e0, e1⟩, ⟨r0, by simp [← hh]⟩, f0, f1⟩ hr (by simp)
    · exact ihh _ _ h'.2 a e r f hb hr fun _ => hh

theorem covH_of {t : Tree} {st : Bool} {b : Box} (h : chkH t st b = true) : CovH st b := chk_cover _ t st b h

theorem covL_of {t : Tree} {b : Box} (h : chkL t b = true) : CovL b := by
  intro a ζ r f hb hr
  obtain ⟨_, b', d, h1, h2, _, h4, h5⟩ := chk_cover _ t false b h a ζ r f hb hr (by simp)
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq] at h4
  exact ⟨b', d, h1, h4.1, h2, h4.2, h5⟩

theorem CovH.halve0 {st : Bool} {al zl rl fl ah zh rh fh : ℕ} (m : ℕ) (h₀ : CovH st ⟨al, zl, rl, fl, m, zh, rh, fh⟩)
    (h₁ : CovH st ⟨m, zl, rl, fl, ah, zh, rh, fh⟩) : CovH st ⟨al, zl, rl, fl, ah, zh, rh, fh⟩ := by
  intro a e r f hb hr hst
  obtain ⟨⟨a0, a1⟩, ⟨e0, e1⟩, ⟨r0, r1⟩, f0, f1⟩ := hb
  rcases le_total a ((m : ℝ) / S) with hh | hh
  · exact h₀ a e r f ⟨⟨a0, hh⟩, ⟨e0, e1⟩, ⟨r0, r1⟩, f0, f1⟩ hr hst
  · exact h₁ a e r f ⟨⟨hh, a1⟩, ⟨e0, e1⟩, ⟨r0, r1⟩, f0, f1⟩ hr hst

theorem CovH.halve1 {st : Bool} {al zl rl fl ah zh rh fh : ℕ} (m : ℕ) (h₀ : CovH st ⟨al, zl, rl, fl, ah, m, rh, fh⟩)
    (h₁ : CovH st ⟨al, m, rl, fl, ah, zh, rh, fh⟩) : CovH st ⟨al, zl, rl, fl, ah, zh, rh, fh⟩ := by
  intro a e r f hb hr hst
  obtain ⟨⟨a0, a1⟩, ⟨e0, e1⟩, ⟨r0, r1⟩, f0, f1⟩ := hb
  rcases le_total e ((m : ℝ) / S) with hh | hh
  · exact h₀ a e r f ⟨⟨a0, a1⟩, ⟨e0, hh⟩, ⟨r0, r1⟩, f0, f1⟩ hr hst
  · exact h₁ a e r f ⟨⟨a0, a1⟩, ⟨hh, e1⟩, ⟨r0, r1⟩, f0, f1⟩ hr hst

theorem CovH.halve2 {st : Bool} {al zl rl fl ah zh rh fh : ℕ} (m : ℕ) (h₀ : CovH st ⟨al, zl, rl, fl, ah, zh, m, fh⟩)
    (h₁ : CovH st ⟨al, zl, m, fl, ah, zh, rh, fh⟩) : CovH st ⟨al, zl, rl, fl, ah, zh, rh, fh⟩ := by
  intro a e r f hb hr hst
  obtain ⟨⟨a0, a1⟩, ⟨e0, e1⟩, ⟨r0, r1⟩, f0, f1⟩ := hb
  rcases le_total r ((m : ℝ) / S) with hh | hh
  · exact h₀ a e r f ⟨⟨a0, a1⟩, ⟨e0, e1⟩, ⟨r0, hh⟩, f0, f1⟩ hr hst
  · exact h₁ a e r f ⟨⟨a0, a1⟩, ⟨e0, e1⟩, ⟨hh, r1⟩, f0, f1⟩ hr hst

theorem CovH.halve3 {st : Bool} {al zl rl fl ah zh rh fh : ℕ} (m : ℕ) (h₀ : CovH st ⟨al, zl, rl, fl, ah, zh, rh, m⟩)
    (h₁ : CovH st ⟨al, zl, rl, m, ah, zh, rh, fh⟩) : CovH st ⟨al, zl, rl, fl, ah, zh, rh, fh⟩ := by
  intro a e r f hb hr hst
  obtain ⟨⟨a0, a1⟩, ⟨e0, e1⟩, ⟨r0, r1⟩, f0, f1⟩ := hb
  rcases le_total f ((m : ℝ) / 1024) with hh | hh
  · exact h₀ a e r f ⟨⟨a0, a1⟩, ⟨e0, e1⟩, ⟨r0, r1⟩, f0, hh⟩ hr hst
  · exact h₁ a e r f ⟨⟨a0, a1⟩, ⟨e0, e1⟩, ⟨r0, r1⟩, hh, f1⟩ hr hst

theorem CovL.halve0 {al zl rl fl ah zh rh fh : ℕ} (m : ℕ) (h₀ : CovL ⟨al, zl, rl, fl, m, zh, rh, fh⟩)
    (h₁ : CovL ⟨m, zl, rl, fl, ah, zh, rh, fh⟩) : CovL ⟨al, zl, rl, fl, ah, zh, rh, fh⟩ := by
  intro a e r f hb hr
  obtain ⟨⟨a0, a1⟩, ⟨e0, e1⟩, ⟨r0, r1⟩, f0, f1⟩ := hb
  rcases le_total a ((m : ℝ) / S) with hh | hh
  · exact h₀ a e r f ⟨⟨a0, hh⟩, ⟨e0, e1⟩, ⟨r0, r1⟩, f0, f1⟩ hr
  · exact h₁ a e r f ⟨⟨hh, a1⟩, ⟨e0, e1⟩, ⟨r0, r1⟩, f0, f1⟩ hr

theorem CovL.halve1 {al zl rl fl ah zh rh fh : ℕ} (m : ℕ) (h₀ : CovL ⟨al, zl, rl, fl, ah, m, rh, fh⟩)
    (h₁ : CovL ⟨al, m, rl, fl, ah, zh, rh, fh⟩) : CovL ⟨al, zl, rl, fl, ah, zh, rh, fh⟩ := by
  intro a e r f hb hr
  obtain ⟨⟨a0, a1⟩, ⟨e0, e1⟩, ⟨r0, r1⟩, f0, f1⟩ := hb
  rcases le_total e ((m : ℝ) / S) with hh | hh
  · exact h₀ a e r f ⟨⟨a0, a1⟩, ⟨e0, hh⟩, ⟨r0, r1⟩, f0, f1⟩ hr
  · exact h₁ a e r f ⟨⟨a0, a1⟩, ⟨hh, e1⟩, ⟨r0, r1⟩, f0, f1⟩ hr

theorem CovL.halve2 {al zl rl fl ah zh rh fh : ℕ} (m : ℕ) (h₀ : CovL ⟨al, zl, rl, fl, ah, zh, m, fh⟩)
    (h₁ : CovL ⟨al, zl, m, fl, ah, zh, rh, fh⟩) : CovL ⟨al, zl, rl, fl, ah, zh, rh, fh⟩ := by
  intro a e r f hb hr
  obtain ⟨⟨a0, a1⟩, ⟨e0, e1⟩, ⟨r0, r1⟩, f0, f1⟩ := hb
  rcases le_total r ((m : ℝ) / S) with hh | hh
  · exact h₀ a e r f ⟨⟨a0, a1⟩, ⟨e0, e1⟩, ⟨r0, hh⟩, f0, f1⟩ hr
  · exact h₁ a e r f ⟨⟨a0, a1⟩, ⟨e0, e1⟩, ⟨hh, r1⟩, f0, f1⟩ hr

theorem CovL.halve3 {al zl rl fl ah zh rh fh : ℕ} (m : ℕ) (h₀ : CovL ⟨al, zl, rl, fl, ah, zh, rh, m⟩)
    (h₁ : CovL ⟨al, zl, rl, m, ah, zh, rh, fh⟩) : CovL ⟨al, zl, rl, fl, ah, zh, rh, fh⟩ := by
  intro a e r f hb hr
  obtain ⟨⟨a0, a1⟩, ⟨e0, e1⟩, ⟨r0, r1⟩, f0, f1⟩ := hb
  rcases le_total f ((m : ℝ) / 1024) with hh | hh
  · exact h₀ a e r f ⟨⟨a0, a1⟩, ⟨e0, e1⟩, ⟨r0, r1⟩, f0, hh⟩ hr
  · exact h₁ a e r f ⟨⟨a0, a1⟩, ⟨e0, e1⟩, ⟨r0, r1⟩, hh, f1⟩ hr

theorem CovH.zero {al zl rl fl ah zh rh fh : ℕ} (h₀ : CovH false ⟨al, zl, rl, fl, ah, zh, 0, fh⟩)
    (h₁ : CovH true ⟨al, zl, rl, fl, ah, zh, rh, fh⟩) : CovH false ⟨al, zl, rl, fl, ah, zh, rh, fh⟩ := by
  intro a e r f hb hr _
  rcases hr.eq_or_lt with hh | hh
  · obtain ⟨⟨a0, a1⟩, ⟨e0, e1⟩, ⟨r0, r1⟩, f0, f1⟩ := hb
    exact h₀ a e r f ⟨⟨a0, a1⟩, ⟨e0, e1⟩, ⟨r0, by simp [← hh]⟩, f0, f1⟩ hr (by simp)
  · exact h₁ a e r f hb hr fun _ => hh

end Turan5
