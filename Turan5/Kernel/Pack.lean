import Turan5.Checker
import Mathlib

/-!
# Packed multilinear forms

A form with `k` arguments is a function `F : (Fin k → Fin 4) → ℕ`; `rep k F` is the natural number with the field
`F x` (384 bits) at the position `Σ x i * 4 ^ (k - 1 - i)`. `con` inserts a vector in the first argument.
-/

namespace Turan5.Kernel

open Finset Checker

/-- The packed form. -/
def rep : (k : ℕ) → ((Fin k → Fin 4) → ℕ) → ℕ
  | 0, F => F Fin.elim0
  | k + 1, F => ∑ j : Fin 4, rep k (fun y => F (Fin.cons j y)) * 2 ^ (384 * 4 ^ k * (j : ℕ))

/-- Insert the vector `v` in the first argument. -/
def ctr {k : ℕ} (v : Fin 4 → ℕ) (F : (Fin (k + 1) → Fin 4) → ℕ) (y : Fin k → Fin 4) : ℕ :=
  ∑ j, v j * F (Fin.cons j y)

/-- The value of the form at `k` vectors. -/
def val (k : ℕ) (F : (Fin k → Fin 4) → ℕ) (v : Fin k → Fin 4 → ℕ) : ℕ := ∑ x, (∏ i, v i (x i)) * F x

theorem rep_lin (k : ℕ) (a : Fin 4 → ℕ) (F : Fin 4 → (Fin k → Fin 4) → ℕ) :
    rep k (fun x => ∑ j, a j * F j x) = ∑ j, a j * rep k (F j) := by
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    simp only [rep, ih, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]

theorem rep_zero (k : ℕ) : rep k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rep, ih]

theorem rep_add (k : ℕ) (F H : (Fin k → Fin 4) → ℕ) : rep k (fun x => F x + H x) = rep k F + rep k H := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rep, ih, add_mul, Finset.sum_add_distrib]

theorem rep_mul (k a : ℕ) (F : (Fin k → Fin 4) → ℕ) : rep k (fun x => a * F x) = a * rep k F := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rep, ih, Finset.mul_sum, mul_assoc]

theorem rep_lt (k : ℕ) (F : (Fin k → Fin 4) → ℕ) (h : ∀ x, F x < 2 ^ 384) : rep k F < 2 ^ (384 * 4 ^ k) := by
  induction k with
  | zero => rw [pow_zero, mul_one]; exact h _
  | succ k ih =>
    have h0 := ih (fun y => F (Fin.cons 0 y)) fun _ => h _
    have h1 := ih (fun y => F (Fin.cons 1 y)) fun _ => h _
    have h2 := ih (fun y => F (Fin.cons 2 y)) fun _ => h _
    have h3 := ih (fun y => F (Fin.cons 3 y)) fun _ => h _
    simp only [rep, Fin.sum_univ_four]
    have e : 2 ^ (384 * 4 ^ (k + 1)) = (2 ^ (384 * 4 ^ k)) ^ 4 := by rw [← pow_mul]; ring_nf
    have e1 : ∀ j : ℕ, 2 ^ (384 * 4 ^ k * j) = (2 ^ (384 * 4 ^ k)) ^ j := fun j => by rw [← pow_mul]
    simp only [e, e1, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
    generalize 2 ^ (384 * 4 ^ k) = m at *
    generalize rep k _ = r0 at *
    generalize rep k _ = r1 at *
    generalize rep k _ = r2 at *
    generalize rep k _ = r3 at *
    have a1 : r1 * m ^ 1 + m ^ 1 ≤ m * m ^ 1 := by nlinarith [Nat.mul_le_mul_right (m ^ 1) h1]
    have a2 : r2 * m ^ 2 + m ^ 2 ≤ m * m ^ 2 := by nlinarith [Nat.mul_le_mul_right (m ^ 2) h2]
    have a3 : r3 * m ^ 3 + m ^ 3 ≤ m * m ^ 3 := by nlinarith [Nat.mul_le_mul_right (m ^ 3) h3]
    have b1 : m * m ^ 1 = m ^ 2 := by ring
    have b2 : m * m ^ 2 = m ^ 3 := by ring
    have b3 : m * m ^ 3 = m ^ 4 := by ring
    rw [pow_zero, mul_one]
    rw [pow_one] at *
    omega

/-- The four quarters of a packed number. -/
theorem con_eq (s : ℕ) (q0 q1 q2 q3 a b c d : ℕ) (h0 : q0 < 2 ^ s) (h1 : q1 < 2 ^ s) (h2 : q2 < 2 ^ s) :
    con s (2 * s) (3 * s) (2 ^ s) (q0 + q1 * 2 ^ s + q2 * 2 ^ (2 * s) + q3 * 2 ^ (3 * s)) a b c d =
      a * q0 + b * q1 + (c * q2 + d * q3) := by
  have hm : 0 < 2 ^ s := by positivity
  have e2 : 2 ^ (2 * s) = 2 ^ s * 2 ^ s := by rw [← pow_add]; ring_nf
  have e3 : 2 ^ (3 * s) = 2 ^ s * 2 ^ s * 2 ^ s := by rw [← pow_add, ← pow_add]; ring_nf
  have k0 : (q0 + q1 * 2 ^ s + q2 * 2 ^ (2 * s) + q3 * 2 ^ (3 * s)) =
      q0 + 2 ^ s * (q1 + 2 ^ s * (q2 + 2 ^ s * q3)) := by rw [e2, e3]; ring
  have d1 : ∀ x, (q0 + 2 ^ s * x) / 2 ^ s = x := fun x => by
    rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt h0, zero_add]
  have d2 : ∀ x, (q1 + 2 ^ s * x) / 2 ^ s = x := fun x => by
    rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt h1, zero_add]
  have d3 : ∀ x, (q2 + 2 ^ s * x) / 2 ^ s = x := fun x => by
    rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt h2, zero_add]
  have f0 : ∀ T, Nat.mod T (2 ^ s) = T % 2 ^ s := fun _ => rfl
  have f1 : ∀ T n, Nat.shiftRight T n = T / 2 ^ n := fun T n => Nat.shiftRight_eq_div_pow T n
  unfold con
  rw [k0]
  simp only [f0, f1]
  have g2 : ∀ x m : ℕ, x / (m * m) = x / m / m := fun x m => (Nat.div_div_eq_div_mul x m m).symm
  have g3 : ∀ x m : ℕ, x / (m * m * m) = x / m / m / m := fun x m => by rw [← Nat.div_div_eq_div_mul, g2]
  rw [e2, e3, g2, g3, d1, d2, d3, Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt h2]
  rfl

/-- `con` is the contraction of the packed form with the vector `v` in the first argument. -/
theorem con_rep (k : ℕ) (F : (Fin (k + 1) → Fin 4) → ℕ) (h : ∀ x, F x < 2 ^ 384) (v : Fin 4 → ℕ) :
    con (384 * 4 ^ k) (2 * (384 * 4 ^ k)) (3 * (384 * 4 ^ k)) (2 ^ (384 * 4 ^ k)) (rep (k + 1) F)
      (v 0) (v 1) (v 2) (v 3) = rep k (ctr v F) := by
  have e : rep k (ctr v F) = ∑ j, v j * rep k (fun y => F (Fin.cons j y)) := rep_lin k v _
  rw [e]
  have := con_eq (384 * 4 ^ k) _ _ _ (rep k fun y => F (Fin.cons 3 y)) (v 0) (v 1) (v 2) (v 3)
    (rep_lt k (fun y => F (Fin.cons 0 y)) fun _ => h _) (rep_lt k (fun y => F (Fin.cons 1 y)) fun _ => h _)
    (rep_lt k (fun y => F (Fin.cons 2 y)) fun _ => h _)
  rw [Fin.sum_univ_four, add_assoc (v 0 * _ + v 1 * _), ← this]
  congr 1
  simp only [rep, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
    mul_zero, pow_zero, mul_one]
  ring_nf

/-! ### Values and symmetry -/

theorem val_succ (k : ℕ) (F : (Fin (k + 1) → Fin 4) → ℕ) (v : Fin (k + 1) → Fin 4 → ℕ) :
    val (k + 1) F v = val k (ctr (v 0) F) (Fin.tail v) := by
  unfold val ctr
  rw [← (Fin.consEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
  ring

/-- How often the atom `j` occurs in `x`. -/
def cnt {k : ℕ} (x : Fin k → Fin 4) (j : Fin 4) : ℕ := ∑ i, if x i = j then 1 else 0

theorem cnt_cons {k : ℕ} (a : Fin 4) (y : Fin k → Fin 4) (j : Fin 4) :
    cnt (Fin.cons a y : Fin (k + 1) → Fin 4) j = (if a = j then 1 else 0) + cnt y j := by
  unfold cnt
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem cnt_perm {k : ℕ} (x : Fin k → Fin 4) (σ : Equiv.Perm (Fin k)) (j : Fin 4) : cnt (x ∘ σ) j = cnt x j :=
  Equiv.sum_comp σ fun i => if x i = j then 1 else 0

/-- `F` depends only on the numbers of the entries. -/
def Sym {k : ℕ} (F : (Fin k → Fin 4) → ℕ) : Prop := ∀ x y, (∀ j, cnt x j = cnt y j) → F x = F y

theorem Sym.ctr {k : ℕ} {F : (Fin (k + 1) → Fin 4) → ℕ} (h : Sym F) (v : Fin 4 → ℕ) : Sym (ctr v F) := by
  intro x y hxy
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h (Fin.cons j x) (Fin.cons j y) fun i => by rw [cnt_cons, cnt_cons, hxy]]

theorem cnt_le {k : ℕ} (x : Fin k → Fin 4) (j : Fin 4) : cnt x j ≤ k := by
  unfold cnt
  calc _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ = k := by simp

/-- Add `t` to the coefficient of the pattern `(0, …, 0)`, the lowest field of the packed form. -/
def bump {k : ℕ} (t : ℕ) (F : (Fin k → Fin 4) → ℕ) (x : Fin k → Fin 4) : ℕ := F x + t * if cnt x 0 = k then 1 else 0

theorem Sym.bump {k : ℕ} {F : (Fin k → Fin 4) → ℕ} (h : Sym F) (t : ℕ) : Sym (bump t F) := fun x y hxy => by
  unfold Kernel.bump
  rw [h x y hxy, hxy 0]

theorem bump_le {k : ℕ} {F : (Fin k → Fin 4) → ℕ} {M : ℕ} (h : ∀ x, F x ≤ M) (t : ℕ) (x : Fin k → Fin 4) :
    bump t F x ≤ M + t := by
  unfold bump
  have := h x
  split_ifs <;> omega

theorem rep_low (k : ℕ) : rep k (fun x => if cnt x 0 = k then 1 else 0) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h0 : ∀ y : Fin k → Fin 4, (cnt (Fin.cons 0 y : Fin (k + 1) → Fin 4) 0 = k + 1) = (cnt y 0 = k) := fun y => by
      rw [cnt_cons, ite_eq_left rfl]; exact propext (by omega)
    have h1 : ∀ (j : Fin 4), j ≠ 0 → ∀ y : Fin k → Fin 4, (cnt (Fin.cons j y : Fin (k + 1) → Fin 4) 0 = k + 1) = False :=
      fun j hj y => by
        have := cnt_le y 0
        rw [cnt_cons, ite_eq_right hj]; exact eq_false (by omega)
    simp only [rep]
    rw [Finset.sum_eq_single_of_mem 0 (mem_univ 0)]
    · simp only [h0, ih, Fin.val_zero, mul_zero, pow_zero, mul_one]
    · intro j _ hj
      simp only [h1 j hj, ite_false, rep_zero, zero_mul]

/-- `salt` changes only the lowest field, by less than `2 ^ 64`. -/
theorem salt_rep (k : ℕ) (F : (Fin k → Fin 4) → ℕ) : ∃ t < 2 ^ 64, salt (rep k F) = rep k (bump t F) := by
  refine ⟨Nat.mod (Nat.shiftRight (rep k F) 128) 18446744073709551616, Nat.mod_lt _ (by norm_num), ?_⟩
  unfold bump
  rw [rep_add, rep_mul, rep_low, mul_one]
  rfl

theorem val_mono (k : ℕ) (F H : (Fin k → Fin 4) → ℕ) (h : ∀ x, F x ≤ H x) (v : Fin k → Fin 4 → ℕ) : val k F v ≤ val k H v :=
  Finset.sum_le_sum fun x _ => Nat.mul_le_mul_left _ (h x)

theorem val_perm {k : ℕ} {F : (Fin k → Fin 4) → ℕ} (h : Sym F) (v : Fin k → Fin 4 → ℕ) (σ : Equiv.Perm (Fin k)) :
    val k F (v ∘ σ) = val k F v := by
  unfold val
  rw [← (Equiv.arrowCongr σ.symm (Equiv.refl (Fin 4))).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : (Equiv.arrowCongr σ.symm (Equiv.refl (Fin 4))) x = x ∘ σ := by ext i; simp [Equiv.arrowCongr]
  rw [e, h (x ∘ σ) x (cnt_perm x σ)]
  congr 1
  exact Equiv.prod_comp σ fun i => v i (x i)

theorem ctr_le {k : ℕ} {F : (Fin (k + 1) → Fin 4) → ℕ} {M D : ℕ} (h : ∀ x, F x ≤ M) (v : Fin 4 → ℕ)
    (hv : ∑ j, v j = D) (y : Fin k → Fin 4) : ctr v F y ≤ D * M := by
  rw [← hv, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (h _)

/-! ### Lists of vectors -/

/-- The vectors of a list. -/
def vl : L → List (Fin 4 → ℕ)
  | .nil => []
  | .cons a b c d l => ![a, b, c, d] :: vl l

/-- The number with the digits `f v` in the base `z`. -/
def pk (z : ℕ) (f : (Fin 4 → ℕ) → ℕ) : List (Fin 4 → ℕ) → ℕ
  | [] => 0
  | v :: vs => f v + z * pk z f vs

theorem packL_eq (z : ℕ) (l : L) (k : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    packL z l k = k (pk z (· 0) (vl l)) (pk z (· 1) (vl l)) (pk z (· 2) (vl l)) (pk z (· 3) (vl l))
      (pk z (fun _ => 1) (vl l)) := by
  induction l generalizing k with
  | nil => rfl
  | cons a b c d l ih =>
    have : packL z (.cons a b c d l) k = packL z l fun x0 x1 x2 x3 o =>
      force (Nat.add a (Nat.mul z x0)) fun x0 => force (Nat.add b (Nat.mul z x1)) fun x1 =>
      force (Nat.add c (Nat.mul z x2)) fun x2 => force (Nat.add d (Nat.mul z x3)) fun x3 =>
      force (Nat.succ (Nat.mul z o)) fun o => k x0 x1 x2 x3 o := rfl
    rw [this, ih]
    simp only [force_eq, vl, pk, Nat.succ_eq_add_one, Nat.add_comm 1]
    rfl

theorem pk_lin (z : ℕ) (vs : List (Fin 4 → ℕ)) (f : Fin 4 → ℕ) :
    pk z (· 0) vs * f 0 + pk z (· 1) vs * f 1 + (pk z (· 2) vs * f 2 + pk z (· 3) vs * f 3) =
      pk z (fun v => ∑ j, v j * f j) vs := by
  induction vs with
  | nil => simp [pk]
  | cons v vs ih => simp only [pk]; rw [← ih, Fin.sum_univ_four]; ring

theorem pk_sub (z A : ℕ) (g : (Fin 4 → ℕ) → ℕ) (vs : List (Fin 4 → ℕ)) (h : ∀ v ∈ vs, g v ≤ A) :
    A * pk z (fun _ => 1) vs - pk z g vs = pk z (fun v => A - g v) vs := by
  have : pk z (fun v => A - g v) vs + pk z g vs = A * pk z (fun _ => 1) vs := by
    induction vs with
    | nil => simp [pk]
    | cons v vs ih =>
      have h1 := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
      have h2 : A - g v + g v = A := Nat.sub_add_cancel (h v List.mem_cons_self)
      simp only [pk]
      calc _ = (A - g v + g v) + z * (pk z (fun v => A - g v) vs + pk z g vs) := by ring
        _ = _ := by rw [h1, h2]; ring
  omega

/-- If the top bits of all digits are set, then all digits are at least `2 ^ n`. -/
theorem land_pk (n : ℕ) (g : (Fin 4 → ℕ) → ℕ) (vs : List (Fin 4 → ℕ)) (h : ∀ v ∈ vs, g v < 2 ^ (n + 1))
    (e : pk (2 ^ (n + 1)) g vs &&& (2 ^ n * pk (2 ^ (n + 1)) (fun _ => 1) vs) =
      2 ^ n * pk (2 ^ (n + 1)) (fun _ => 1) vs) : ∀ v ∈ vs, 2 ^ n ≤ g v := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have hz : 0 < 2 ^ (n + 1) := by positivity
    have hn : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hv := h v List.mem_cons_self
    simp only [pk, mul_add, mul_one] at e
    rw [Nat.mul_left_comm (2 ^ n)] at e
    have e1 := congrArg (· % 2 ^ (n + 1)) e
    have e2 := congrArg (· / 2 ^ (n + 1)) e
    simp only [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hn] at e1
    simp only [Nat.and_div_two_pow, Nat.add_mul_div_left _ _ hz, Nat.div_eq_of_lt hv, Nat.div_eq_of_lt hn,
      zero_add] at e2
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · rw [← e1]; exact Nat.and_le_left
    · exact ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) e2 w hw

set_option exponentiation.threshold 400 in
/-- The test of a linear form. -/
theorem lin_sound (l : L) (B : ℕ) (F : (Fin 1 → Fin 4) → ℕ) (hF : ∀ x, F x < 2 ^ 384)
    (hb : ∀ v ∈ vl l, val 1 F (fun _ => v) < 2 ^ 383)
    (h : lin 384 768 1152 (2 ^ 384) ((2 ^ 383 + B) * pk (2 ^ 384) (fun _ => 1) (vl l))
      (2 ^ 383 * pk (2 ^ 384) (fun _ => 1) (vl l)) (pk (2 ^ 384) (· 0) (vl l)) (pk (2 ^ 384) (· 1) (vl l))
      (pk (2 ^ 384) (· 2) (vl l)) (pk (2 ^ 384) (· 3) (vl l)) (rep 1 F) = true) :
    ∀ v ∈ vl l, val 1 F (fun _ => v) ≤ B := by
  have hval : ∀ v : Fin 4 → ℕ, val 1 F (fun _ => v) = ∑ j, v j * F (Fin.cons j Fin.elim0) := fun v => by
    rw [val_succ]
    simp only [val, ctr, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
  by_cases hB : 2 ^ 383 ≤ B
  · exact fun v hv => (hb v hv).le.trans hB
  have hc := con_rep 0 F hF fun i => pk (2 ^ 384) (· i) (vl l)
  have hr : rep 0 (ctr (fun i => pk (2 ^ 384) (· i) (vl l)) F) =
      pk (2 ^ 384) (fun v => ∑ j, v j * F (Fin.cons j Fin.elim0)) (vl l) := by
    rw [← pk_lin]
    simp only [rep, ctr, Fin.sum_univ_four]
    ring
  rw [hr] at hc
  unfold lin at h
  have h' := Nat.eq_of_beq_eq_true h
  have hc' : con 384 768 1152 (2 ^ 384) (rep 1 F) (pk (2 ^ 384) (· 0) (vl l)) (pk (2 ^ 384) (· 1) (vl l))
      (pk (2 ^ 384) (· 2) (vl l)) (pk (2 ^ 384) (· 3) (vl l)) =
      pk (2 ^ 384) (fun v => ∑ j, v j * F (Fin.cons j Fin.elim0)) (vl l) := hc
  rw [hc'] at h'
  have hle : ∀ v ∈ vl l, ∑ j, v j * F (Fin.cons j Fin.elim0) ≤ 2 ^ 383 + B := fun v hv => by
    rw [← hval]; exact (hb v hv).le.trans (Nat.le_add_right _ _)
  have h2 : pk (2 ^ (383 + 1)) (fun v => 2 ^ 383 + B - ∑ j, v j * F (Fin.cons j Fin.elim0)) (vl l) &&&
      (2 ^ 383 * pk (2 ^ (383 + 1)) (fun _ => 1) (vl l)) = 2 ^ 383 * pk (2 ^ (383 + 1)) (fun _ => 1) (vl l) := by
    rw [← pk_sub _ _ _ _ hle]; exact h'
  have h3 := land_pk 383 _ _ (fun v _ => by
    have : 2 ^ 383 + 2 ^ 383 = 2 ^ (383 + 1) := (two_mul _).symm.trans (pow_succ' 2 383).symm
    omega) h2
  intro v hv
  have h4 := h3 v hv
  have h5 := hle v hv
  rw [hval]
  omega

/-! ### The recursion over the vectors -/

/-- `k` nested loops `lev`, for a form with `k + 1` arguments. -/
noncomputable def levs (base : L → ℕ → Bool) : ℕ → L → ℕ → Bool
  | 0 => base
  | k + 1 => lev (384 * 4 ^ (k + 1)) (2 * (384 * 4 ^ (k + 1))) (3 * (384 * 4 ^ (k + 1))) (2 ^ (384 * 4 ^ (k + 1)))
      (levs base k)

theorem lev_cons (s s2 s3 m : ℕ) (k : L → ℕ → Bool) (a b c d : ℕ) (vs : L) (T : ℕ)
    (h : lev s s2 s3 m k (.cons a b c d vs) T = true) :
    k (.cons a b c d vs) (salt (con s s2 s3 m T a b c d)) = true ∧ lev s s2 s3 m k vs T = true := by
  have e : lev s s2 s3 m k (.cons a b c d vs) T =
      cond (force (salt (con s s2 s3 m T a b c d)) (k (L.cons a b c d vs))) (lev s s2 s3 m k vs T) false := rfl
  rw [e, force_eq] at h
  cases hk : k (.cons a b c d vs) (salt (con s s2 s3 m T a b c d)) <;> simp_all

/-- The vector `v i` is moved to the front. -/
theorem val_front {k : ℕ} {F : (Fin (k + 1) → Fin 4) → ℕ} (h : Sym F) (v : Fin (k + 1) → Fin 4 → ℕ)
    (i : Fin (k + 1)) : val (k + 1) F v = val k (ctr (v i) F) (Fin.tail (v ∘ Equiv.swap 0 i)) := by
  rw [← val_perm h v (Equiv.swap 0 i), val_succ]
  simp

set_option exponentiation.threshold 400 in
/-- Soundness of the nested loops: the bound `B` holds for all `k + 1` vectors of the list `l'`, if the innermost test
gives it for all vectors of `l`. -/
theorem levs_sound (base : L → ℕ → Bool) (l : L) (B D : ℕ) (hD : 2 ≤ D) (hl : ∀ v ∈ vl l, ∑ j, v j = D)
    (hbase : ∀ (l' : L) (F : (Fin 1 → Fin 4) → ℕ), (∀ x, F x < 2 ^ 384) →
      (∀ v ∈ vl l, val 1 F (fun _ => v) < 2 ^ 383) → base l' (rep 1 F) = true →
      ∀ v ∈ vl l, val 1 F (fun _ => v) ≤ B) (k : ℕ) :
    ∀ (M : ℕ) (F : (Fin (k + 1) → Fin 4) → ℕ), Sym F → (∀ x, F x ≤ M) → (M + 2 * 2 ^ 64) * D ^ (k + 1) < 2 ^ 383 →
      ∀ l', (∀ v ∈ vl l', v ∈ vl l) → levs base k l' (rep (k + 1) F) = true →
      ∀ v : Fin (k + 1) → Fin 4 → ℕ, (∀ i, v i ∈ vl l') → val (k + 1) F v ≤ B := by
  have hlt : (2 : ℕ) ^ 383 < 2 ^ 384 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  have hM : ∀ M k : ℕ, (M + 2 * 2 ^ 64) * D ^ (k + 1) < 2 ^ 383 → M < 2 ^ 384 := fun M k h =>
    (((Nat.le_add_right M _).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans_lt h).trans hlt
  induction k with
  | zero =>
    intro M F _ hF hMD l' hl' h v hv
    have e : v = fun _ => v 0 := funext fun i => congrArg v (Fin.ext (by omega))
    rw [e]
    refine hbase l' F (fun x => (hF x).trans_lt (hM M 0 hMD)) (fun w hw => ?_) h (v 0) (hl' _ (hv 0))
    rw [val_succ]
    have h1 := ctr_le hF w (hl w hw) Fin.elim0
    have h2 : val 0 (ctr w F) (Fin.tail fun _ => w) = ctr w F Fin.elim0 := by
      simp only [val, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      congr 1
    rw [h2]
    calc _ ≤ D * M := h1
      _ ≤ (M + 2 * 2 ^ 64) * D ^ (0 + 1) := by rw [zero_add, pow_one, mul_comm]; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      _ < _ := hMD
  | succ k ih =>
    intro M F hS hF hMD l'
    induction l' with
    | nil => intro _ _ v hv; exact absurd (hv 0) (by simp [vl])
    | cons a b c d vs ihl =>
      intro hl' h v hv
      obtain ⟨h1, h2⟩ := lev_cons _ _ _ _ _ _ _ _ _ _ _ h
      by_cases hi : ∃ i, v i = ![a, b, c, d]
      · obtain ⟨i, hi⟩ := hi
        rw [val_front hS v i, hi]
        have hw : ![a, b, c, d] ∈ vl l := hl' _ (by simp [vl])
        obtain ⟨t, ht, hsalt⟩ := salt_rep (k + 1) (ctr ![a, b, c, d] F)
        refine (val_mono _ _ (bump t (ctr ![a, b, c, d] F)) (fun _ => Nat.le_add_right _ _) _).trans ?_
        refine ih (D * M + t) _ ((hS.ctr _).bump t) (bump_le (ctr_le hF _ (hl _ hw)) t) ?_ (.cons a b c d vs) hl' ?_ _ fun j => ?_
        · refine lt_of_le_of_lt ?_ hMD
          rw [pow_succ' D (k + 1), ← mul_assoc]
          refine Nat.mul_le_mul_right _ ?_
          generalize 2 ^ 64 = s at *
          nlinarith [Nat.mul_le_mul_left (2 * s) hD]
        · rw [← hsalt, ← con_rep (k + 1) F (fun x => (hF x).trans_lt (hM M _ hMD))]
          exact h1
        · exact hv _
      · push Not at hi
        refine ihl (fun w hw => hl' w (List.mem_cons_of_mem _ hw)) h2 v fun i => ?_
        exact (List.mem_cons.1 (hv i)).resolve_left (hi i)

theorem mem_sound (a b c d : ℕ) (l : L) (h : mem a b c d l = true) : ![a, b, c, d] ∈ vl l := by
  induction l with
  | nil => exact absurd h Bool.false_ne_true
  | cons a' b' c' d' l ih =>
    have e : mem a b c d (.cons a' b' c' d' l) = cond (Nat.beq d d') (cond (Nat.beq a a') (cond (Nat.beq b b')
      (cond (Nat.beq c c') true (mem a b c d l)) (mem a b c d l)) (mem a b c d l)) (mem a b c d l) := rfl
    rw [e] at h
    cases hd : Nat.beq d d' <;> cases ha : Nat.beq a a' <;> cases hb : Nat.beq b b' <;> cases hc : Nat.beq c c' <;>
      rw [hd, ha, hb, hc] at h <;> try exact List.mem_cons_of_mem _ (ih h)
    rw [Nat.eq_of_beq_eq_true ha, Nat.eq_of_beq_eq_true hb, Nat.eq_of_beq_eq_true hc, Nat.eq_of_beq_eq_true hd]
    exact List.mem_cons_self

/-- `dedup` continues with a list of the same vectors. -/
theorem dedup_eq (l : L) (k : L → Bool) : ∃ l', dedup l k = k l' ∧ ∀ v, v ∈ vl l' ↔ v ∈ vl l := by
  induction l generalizing k with
  | nil => exact ⟨.nil, rfl, fun _ => Iff.rfl⟩
  | cons a b c d l ih =>
    have e : dedup (.cons a b c d l) k = dedup l fun l => cond (mem a b c d l) (k l) (k (L.cons a b c d l)) := rfl
    obtain ⟨l', h1, h2⟩ := ih fun l => cond (mem a b c d l) (k l) (k (L.cons a b c d l))
    rw [e, h1]
    cases hm : mem a b c d l'
    · exact ⟨.cons a b c d l', rfl, fun v => by simp only [vl, List.mem_cons, h2]⟩
    · refine ⟨l', rfl, fun v => ?_⟩
      have := (h2 _).1 (mem_sound a b c d l' hm)
      simp only [vl, List.mem_cons, h2]
      exact ⟨Or.inr, fun h => h.elim (fun h => h ▸ this) id⟩

set_option exponentiation.threshold 100000 in
theorem le5_eq (B : ℕ) (l : L) (T : ℕ) : le5 B l T = dedup l fun l =>
    levs (fun _ => lin 384 768 1152 (2 ^ 384) ((2 ^ 383 + B) * pk (2 ^ 384) (fun _ => 1) (vl l))
      (2 ^ 383 * pk (2 ^ 384) (fun _ => 1) (vl l)) (pk (2 ^ 384) (· 0) (vl l)) (pk (2 ^ 384) (· 1) (vl l))
      (pk (2 ^ 384) (· 2) (vl l)) (pk (2 ^ 384) (· 3) (vl l))) 4 l T := by
  unfold le5
  refine congrArg (dedup l) (funext fun l => ?_)
  rw [force_eq, packL_eq]
  simp only [force_eq]
  rfl

/-- Soundness of the test of a form with five arguments. -/
theorem le5_sound (B D M : ℕ) (hD : 2 ≤ D) (l : L) (hl : ∀ v ∈ vl l, ∑ j, v j = D) (F : (Fin 5 → Fin 4) → ℕ)
    (hS : Sym F) (hF : ∀ x, F x ≤ M) (hM : (M + 2 * 2 ^ 64) * D ^ 5 < 2 ^ 383) (h : le5 B l (rep 5 F) = true)
    (v : Fin 5 → Fin 4 → ℕ) (hv : ∀ i, v i ∈ vl l) : val 5 F v ≤ B := by
  rw [le5_eq] at h
  obtain ⟨l', h1, h2⟩ := dedup_eq l _
  rw [h1] at h
  exact levs_sound _ l' B D hD (fun v hv => hl v ((h2 v).1 hv)) (fun _ G hG hb hh => lin_sound l' B G hG hb hh) 4 M F hS hF hM
    l' (fun _ h => h) h v fun i => (h2 _).2 (hv i)

theorem sums_sound (D : ℕ) (l : L) (h : sums D l = true) : ∀ v ∈ vl l, ∑ j, v j = D := by
  induction l with
  | nil => simp [vl]
  | cons a b c d l ih =>
    have e : sums D (.cons a b c d l) = cond (Nat.beq (Nat.add (Nat.add a b) (Nat.add c d)) D) (sums D l) false := rfl
    rw [e] at h
    cases hb : Nat.beq (Nat.add (Nat.add a b) (Nat.add c d)) D
    · rw [hb] at h; simp at h
    · rw [hb] at h
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · rw [← Nat.eq_of_beq_eq_true hb, Fin.sum_univ_four]
        exact add_assoc (a + b) c d
      · exact ih h v hv

theorem forceL_eq (l : L) (k : L → Bool) : forceL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a b c d l ih =>
    have e : forceL (.cons a b c d l) k = forceL l fun l =>
      force a fun a => force b fun b => force c fun c => force d fun d => k (L.cons a b c d l) := rfl
    rw [e, ih]
    simp only [force_eq]

end Turan5.Kernel
