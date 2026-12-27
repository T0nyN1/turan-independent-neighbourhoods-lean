import Turan5.Kernel.Pack
import Turan5.Pats

/-!
# The table of the 56 patterns

Every entry of `pats` is determined by its four numbers of entries; the kernel compares the table with computed values (`chk_pats`).
Hence `form` computes the packed form of a function that depends only on the numbers of the entries (`form_sound`).
-/

namespace Turan5.Kernel

open Finset Checker

/-- The number of the pattern of four atoms with `c1, c2, c3` entries in the atoms `1, 2, 3` (lexicographic order). -/
def idx (c1 c2 c3 : ℕ) : ℕ :=
  (c1 + c2 + c3) * (c1 + c2 + c3 + 1) * (c1 + c2 + c3 + 2) / 6 + (c2 + c3) * (c2 + c3 + 1) / 2 + c3

/-- `1` if a pattern with these numbers of entries is allowed. -/
def okN (c0 _c1 c2 c3 : ℕ) : ℕ := cond (Nat.ble 1 (c2 + c3) && Nat.ble 1 (c0 + c2)) 1 0

/-- The mask of the patterns with given numbers of entries. -/
def mask : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, c0, c1, c2, c3 => cond (Nat.beq (c0 + c1 + c2 + c3) 0) 1 0
  | k + 1, c0, c1, c2, c3 =>
    cond (Nat.ble 1 c0) (mask k (c0 - 1) c1 c2 c3) 0 + cond (Nat.ble 1 c1) (mask k c0 (c1 - 1) c2 c3) 0 * 2 ^ (384 * 4 ^ k) +
      cond (Nat.ble 1 c2) (mask k c0 c1 (c2 - 1) c3) 0 * 2 ^ (384 * 4 ^ k * 2) +
      cond (Nat.ble 1 c3) (mask k c0 c1 c2 (c3 - 1)) 0 * 2 ^ (384 * 4 ^ k * 3)

/-- Comparison of a table with the computed values. -/
def chk : Pats → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | .nil, [] => true
  | .cons ok mB c0 c1 c2 c3 q0 q1 q2 q3 m l, (a0, a1, a2, a3) :: cs =>
    (Nat.beq c0 a0 && Nat.beq c1 a1 && Nat.beq c2 a2 && Nat.beq c3 a3 && Nat.beq ok (okN a0 a1 a2 a3) && Nat.beq mB (a2 + a3) &&
      Nat.beq q0 (cond (Nat.beq a0 0) 0 (idx a1 a2 a3)) && Nat.beq q1 (cond (Nat.beq a1 0) 0 (idx (a1 - 1) a2 a3)) &&
      Nat.beq q2 (cond (Nat.beq a2 0) 0 (idx a1 (a2 - 1) a3)) && Nat.beq q3 (cond (Nat.beq a3 0) 0 (idx a1 a2 (a3 - 1))) &&
      Nat.beq m (mask 5 a0 a1 a2 a3)) && chk l cs
  | _, _ => false

/-- The numbers of entries of the 56 patterns in the order of the table. -/
def cs : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range 6).flatMap fun i => (List.range (i + 1)).flatMap fun j => (List.range (j + 1)).map fun t => (5 - i, i - j, j - t, t)

theorem chk_pats : chk pats cs = true := by decide +kernel

theorem cs_nodup : cs.Nodup := by decide +kernel

theorem mem_cs (c0 c1 c2 c3 : ℕ) (h : c0 + c1 + c2 + c3 = 5) : (c0, c1, c2, c3) ∈ cs := by
  simp only [cs, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  exact ⟨c1 + c2 + c3, by omega, c2 + c3, by omega, c3, by omega, by omega, by omega, by omega, rfl⟩

/-! ### The masks as packed forms -/

/-- The numbers of entries of `x` are `c0, c1, c2, c3`. -/
def Is {k : ℕ} (x : Fin k → Fin 4) (c0 c1 c2 c3 : ℕ) : Prop := cnt x 0 = c0 ∧ cnt x 1 = c1 ∧ cnt x 2 = c2 ∧ cnt x 3 = c3

instance {k : ℕ} (x : Fin k → Fin 4) (c0 c1 c2 c3 : ℕ) : Decidable (Is x c0 c1 c2 c3) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem beq_iff (a b : ℕ) : (Nat.beq a b = true) = (a = b) :=
  propext ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

theorem beq_false (a b : ℕ) (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem rep_step (k : ℕ) (P Q : (Fin k → Fin 4) → Prop) [DecidablePred P] [DecidablePred Q] (c m : ℕ)
    (h0 : c = 0 → ∀ y, ¬P y) (h1 : 1 ≤ c → ∀ y, P y ↔ Q y) (hm : m = rep k fun y => if Q y then 1 else 0) :
    cond (Nat.ble 1 c) m 0 = rep k fun y => if P y then 1 else 0 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp only [h0 rfl, ite_false]
    rw [rep_zero]; rfl
  · rw [Nat.ble_eq_true_of_le hc, hm]
    simp only [h1 hc, Bool.cond_true]

theorem mask_eq (k c0 c1 c2 c3 : ℕ) : mask k c0 c1 c2 c3 = rep k fun x => if Is x c0 c1 c2 c3 then 1 else 0 := by
  induction k generalizing c0 c1 c2 c3 with
  | zero =>
    have h : ∀ j, cnt (Fin.elim0 : Fin 0 → Fin 4) j = 0 := fun j => rfl
    simp only [mask, rep, Is, h]
    rcases Nat.eq_zero_or_pos (c0 + c1 + c2 + c3) with h0 | h0
    · rw [h0, ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right (by omega), beq_false _ _ (by omega : c0 + c1 + c2 + c3 ≠ 0)]; rfl
  | succ k ih =>
    simp only [mask, rep, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
      mul_zero, pow_zero, mul_one]
    congr 1
    · congr 1
      · congr 1
        · refine rep_step k _ (fun y => Is y (c0 - 1) c1 c2 c3) c0 _ (fun h y => ?_) (fun h y => ?_) (ih _ _ _ _) <;>
          · simp only [Is, cnt_cons, Fin.isValue]; simp; omega
        · congr 1
          refine rep_step k _ (fun y => Is y c0 (c1 - 1) c2 c3) c1 _ (fun h y => ?_) (fun h y => ?_) (ih _ _ _ _) <;>
          · simp only [Is, cnt_cons, Fin.isValue]; simp; omega
      · congr 1
        refine rep_step k _ (fun y => Is y c0 c1 (c2 - 1) c3) c2 _ (fun h y => ?_) (fun h y => ?_) (ih _ _ _ _) <;>
        · simp only [Is, cnt_cons, Fin.isValue]; simp; omega
    · congr 1
      refine rep_step k _ (fun y => Is y c0 c1 c2 (c3 - 1)) c3 _ (fun h y => ?_) (fun h y => ?_) (ih _ _ _ _) <;>
      · simp only [Is, cnt_cons, Fin.isValue]; simp; omega

/-! ### The packed form computed by `form` -/

/-- The coefficient of the patterns with the numbers of entries `c`. -/
noncomputable def cf (r : Rows) (w : Mult) (P : ℕ) (c : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  coef 104857600000 100000000000 r w (fld P (Nat.pred (c.2.2.1 + c.2.2.2))) (okN c.1 c.2.1 c.2.2.1 c.2.2.2) c.1 c.2.1 c.2.2.1 c.2.2.2
    (cond (Nat.beq c.1 0) 0 (idx c.2.1 c.2.2.1 c.2.2.2)) (cond (Nat.beq c.2.1 0) 0 (idx (c.2.1 - 1) c.2.2.1 c.2.2.2))
    (cond (Nat.beq c.2.2.1 0) 0 (idx c.2.1 (c.2.2.1 - 1) c.2.2.2)) (cond (Nat.beq c.2.2.2 0) 0 (idx c.2.1 c.2.2.1 (c.2.2.2 - 1)))

theorem form_cons (K Om : ℕ) (r : Rows) (w : Mult) (P ok mB c0 c1 c2 c3 q0 q1 q2 q3 m : ℕ) (l : Pats) (k : ℕ → Bool) :
    form K Om r w P (.cons ok mB c0 c1 c2 c3 q0 q1 q2 q3 m l) k =
      force (coef K Om r w (fld P (Nat.pred mB)) ok c0 c1 c2 c3 q0 q1 q2 q3) fun c =>
        cond (Nat.ble c 1329227995784915872903807060280344576)
          (form K Om r w P l fun T => force (Nat.add (Nat.mul c m) T) k) false := rfl

attribute [local irreducible] mask rep

theorem form_list (r : Rows) (w : Mult) (P : ℕ) (l : Pats) (cs : List (ℕ × ℕ × ℕ × ℕ)) (k : ℕ → Bool)
    (hc : chk l cs = true) (h : form 104857600000 100000000000 r w P l k = true) :
    (∀ c ∈ cs, cf r w P c ≤ 2 ^ 120) ∧ k (cs.map fun c => cf r w P c * mask 5 c.1 c.2.1 c.2.2.1 c.2.2.2).sum = true := by
  induction l generalizing cs k with
  | nil =>
    cases cs with
    | nil => exact ⟨by simp, h⟩
    | cons c cs => simp [chk] at hc
  | cons ok mB c0 c1 c2 c3 q0 q1 q2 q3 m l ih =>
    match cs with
    | [] => simp [chk] at hc
    | (a0, a1, a2, a3) :: cs =>
      simp only [chk, Bool.and_eq_true, beq_iff] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hl⟩ := hc
      rw [form_cons, force_eq] at h
      change cond (Nat.ble (cf r w P (c0, c1, c2, c3)) 1329227995784915872903807060280344576) _ false = true at h
      cases hb : Nat.ble (cf r w P (c0, c1, c2, c3)) 1329227995784915872903807060280344576
      · rw [hb] at h; simp at h
      · rw [hb] at h
        obtain ⟨h1, h2⟩ := ih cs _ hl h
        rw [force_eq] at h2
        refine ⟨fun c hc => ?_, h2⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact (Nat.le_of_ble_eq_true hb).trans (by norm_num)
        · exact h1 c hc

/-- The coefficient of the pattern `x`. -/
noncomputable def cfx (r : Rows) (w : Mult) (P : ℕ) (x : Fin 5 → Fin 4) : ℕ := cf r w P (cnt x 0, cnt x 1, cnt x 2, cnt x 3)

theorem cfx_sym (r : Rows) (w : Mult) (P : ℕ) : Sym (cfx r w P) := fun x y h => by unfold cfx; simp only [h]

theorem sum_cnt {k : ℕ} (x : Fin k → Fin 4) : ∑ j, cnt x j = k := by
  unfold cnt
  rw [Finset.sum_comm]
  simp

theorem cnt_mem (x : Fin 5 → Fin 4) : (cnt x 0, cnt x 1, cnt x 2, cnt x 3) ∈ cs :=
  mem_cs _ _ _ _ (by rw [← Fin.sum_univ_four fun j => cnt x j]; exact sum_cnt x)

theorem rep_list (k : ℕ) {α : Type} (l : List α) (g : α → ℕ) (F : α → (Fin k → Fin 4) → ℕ) :
    (l.map fun c => g c * rep k (F c)).sum = rep k fun x => (l.map fun c => g c * F c x).sum := by
  induction l with
  | nil => simp [rep_zero]
  | cons a l ih => simp only [List.map_cons, List.sum_cons, rep_add, rep_mul, ih]

/-- `form` computes the packed form with the coefficients `cfx`, and all of them are at most `2 ^ 120`. -/
theorem form_sound (l : Pats) (hl : chk l cs = true) (r : Rows) (w : Mult) (P : ℕ) (k : ℕ → Bool)
    (h : form 104857600000 100000000000 r w P l k = true) :
    (∀ x, cfx r w P x ≤ 2 ^ 120) ∧ k (rep 5 (cfx r w P)) = true := by
  obtain ⟨h1, h2⟩ := form_list r w P l cs k hl h
  refine ⟨fun x => h1 _ (cnt_mem x), ?_⟩
  simp only [mask_eq] at h2
  rw [rep_list 5 cs (cf r w P) fun c x => if Is x c.1 c.2.1 c.2.2.1 c.2.2.2 then 1 else 0] at h2
  rw [← h2]
  refine congrArg k (congrArg (rep 5) (funext fun x => ?_))
  rw [← List.sum_toFinset _ cs_nodup, Finset.sum_eq_single_of_mem _ (List.mem_toFinset.2 (cnt_mem x))]
  · rw [ite_eq_left ⟨rfl, rfl, rfl, rfl⟩, mul_one]; rfl
  · rintro ⟨c0, c1, c2, c3⟩ _ hne
    rw [ite_eq_right, mul_zero]
    rintro ⟨h0, h1, h2, h3⟩
    exact hne (by rw [h0, h1, h2, h3])

end Turan5.Kernel
