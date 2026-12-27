import Turan5.Kernel.Table
import Turan5.Middle

/-!
# The computed coefficients and the dual coefficients

`coef_ge`: the natural number `cfx` is at least the coefficient of the dual bound, multiplied by `405 K R` and shifted by `200 K Ω`.
`one_bound`: the resulting bound for one projection on the convex hull of the vectors.
-/

namespace Turan5.Kernel

open Finset Checker

/-- The multipliers `ω` of one projection. -/
noncomputable def omR (w : Mult) (i : Fin 4) : ℝ := (((![w.w0, w.w1, w.w2, w.w3] i : ℕ) : ℝ) - 100000000000) / 1000000000

/-- The multipliers `ξ` of one projection. -/
noncomputable def xiR (w : Mult) (ρ : Fin 3) (γ : Fin 4 → Fin 4) : ℝ :=
  ((fld (![w.x1, w.x2, w.x3] ρ) (idx (cnt γ 1) (cnt γ 2) (cnt γ 3)) : ℕ) : ℝ) / 1000000000

theorem xiR_nonneg (w : Mult) (ρ : Fin 3) (γ : Fin 4 → Fin 4) : 0 ≤ xiR w ρ γ := by unfold xiR; positivity

theorem xiR_perm (w : Mult) (ρ : Fin 3) (γ : Fin 4 → Fin 4) (σ : Equiv.Perm (Fin 4)) : xiR w ρ (γ ∘ σ) = xiR w ρ γ := by
  unfold xiR; simp only [cnt_perm]

/-! ### Sums over the entries of a pattern -/

theorem sum_entries {k : ℕ} (x : Fin k → Fin 4) (f : Fin 4 → ℝ) : ∑ i, f (x i) = ∑ j, (cnt x j : ℝ) * f j := by
  unfold cnt
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

theorem cnt_remove {k : ℕ} (x : Fin (k + 1) → Fin 4) (i : Fin (k + 1)) (j : Fin 4) :
    cnt (i.removeNth x) j = cnt x j - if x i = j then 1 else 0 := by
  have : cnt x j = (if x i = j then 1 else 0) + cnt (i.removeNth x) j := by
    unfold cnt
    rw [Fin.sum_univ_succAbove _ i]
    rfl
  omega

theorem numB_eq (x : Fin 5 → Fin 4) : numB x = cnt x 2 + cnt x 3 := by
  unfold numB cnt
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize x i = a
  revert a; decide

theorem cnt_pos {k : ℕ} {x : Fin k → Fin 4} {i : Fin k} {j : Fin 4} (h : x i = j) : 1 ≤ cnt x j := by
  unfold cnt
  calc 1 = if x i = j then 1 else 0 := by rw [ite_eq_left h]
    _ ≤ _ := Finset.single_le_sum (f := fun i => if x i = j then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem okN_of_allowed {x : Fin 5 → Fin 4} (h : Allowed x) : okN (cnt x 0) (cnt x 1) (cnt x 2) (cnt x 3) = 1 := by
  obtain ⟨⟨i, hi⟩, i', hi'⟩ := h
  have h1 : 1 ≤ cnt x 2 + cnt x 3 := by
    have : x i = 2 ∨ x i = 3 := by generalize x i = a at hi; revert a; decide
    rcases this with h | h
    · exact (cnt_pos h).trans (Nat.le_add_right _ _)
    · exact (cnt_pos h).trans (Nat.le_add_left _ _)
  have h2 : 1 ≤ cnt x 0 + cnt x 2 := by
    rcases hi' with h | h
    · exact (cnt_pos h).trans (Nat.le_add_right _ _)
    · exact (cnt_pos h).trans (Nat.le_add_left _ _)
  unfold okN
  rw [Nat.ble_eq_true_of_le h1, Nat.ble_eq_true_of_le h2]
  rfl

/-! ### One coefficient -/

theorem sub_cast (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  have : a ≤ (a - b) + b := by omega
  have : (a : ℝ) ≤ ((a - b : ℕ) : ℝ) + b := by exact_mod_cast this
  linarith

/-- The computed coefficient in terms of the six sums over the entries. -/
theorem coef_real (K Om : ℕ) (r : Rows) (w : Mult) (p ok c0 c1 c2 c3 q0 q1 q2 q3 : ℕ) (om a1 b1 a2 b2 a3 b3 : ℕ)
    (hom : c0 * w.w0 + c1 * w.w1 + (c2 * w.w2 + c3 * w.w3) = om)
    (ha1 : sA w.x1 c0 c1 q0 q1 = a1) (hb1 : sA w.x1 c2 c3 q2 q3 = b1) (ha2 : sA w.x2 c0 c1 q0 q1 = a2)
    (hb2 : sA w.x2 c2 c3 q2 q3 = b2) (ha3 : sA w.x3 c0 c1 q0 q1 = a3) (hb3 : sA w.x3 c2 c3 q2 q3 = b3) :
    (40 * K * om + 81 * (K * (a1 + b3) + (r.kp * a2 + r.h2 * (a2 + b2) + r.h3 * (a3 + b3))) - 81 * (r.z * (a3 + b3)) : ℝ) +
      81 * ok * max (0 : ℝ) (5 * (K * (p + Om)) - (K * (om + 5 * Om) + K * (a1 + b1 + (b2 + b3)) + (r.kp * a2 + r.km * a3)) : ℝ) ≤
      (coef K Om r w p ok c0 c1 c2 c3 q0 q1 q2 q3 : ℕ) := by
  have e : coef K Om r w p ok c0 c1 c2 c3 q0 q1 q2 q3 =
      (40 * K * om + 81 * (K * (a1 + b3) + (r.kp * a2 + r.h2 * (a2 + b2) + r.h3 * (a3 + b3))) - 81 * (r.z * (a3 + b3))) +
        81 * ok * (5 * (K * (p + Om)) - (K * (om + 5 * Om) + K * (a1 + b1 + (b2 + b3)) + (r.kp * a2 + r.km * a3))) := by
    subst hom ha1 hb1 ha2 hb2 ha3 hb3
    unfold coef
    simp only [force_eq]
    rfl
  rw [e]
  push_cast
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (max_le (Nat.cast_nonneg _) ?_) (by positivity))
  · refine le_trans (le_of_eq ?_) (sub_cast _ _); push_cast; ring
  · refine le_trans (le_of_eq ?_) (sub_cast _ _); push_cast; ring

theorem mul_cond (x c q : ℕ) : c * fld x (cond (Nat.beq c 0) 0 q) = c * fld x q := by
  rcases Nat.eq_zero_or_pos c with rfl | h
  · simp
  · rw [beq_false c 0 (by omega)]; rfl

/-- The value `ξ_{x - j}` of the row `ρ` (packed as in the certificate). -/
def Xf (w : Mult) (x : Fin 5 → Fin 4) (ρ : Fin 3) (j : Fin 4) : ℕ :=
  fld (![w.x1, w.x2, w.x3] ρ) (idx (cnt x 1 - if j = 1 then 1 else 0) (cnt x 2 - if j = 2 then 1 else 0)
    (cnt x 3 - if j = 3 then 1 else 0))

theorem sum_rows (w : Mult) (x : Fin 5 → Fin 4) (f : Fin 4 → ℝ) (g : Fin 3 → Fin 4 → ℝ) :
    ∑ k, (f (x k) + ∑ ρ, g ρ (x k) * xiR w ρ (k.removeNth x)) =
      ∑ j, (cnt x j : ℝ) * (f j + ∑ ρ, g ρ j * ((Xf w x ρ j : ℝ) / 1000000000)) := by
  rw [← sum_entries x fun j => f j + ∑ ρ, g ρ j * ((Xf w x ρ j : ℝ) / 1000000000)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [xiR, cnt_remove, Xf]

theorem sum_alpha (R : Rows) (c W : Fin 4 → ℝ) (X : Fin 3 → Fin 4 → ℝ) (hc : c 0 + c 1 + c 2 + c 3 = 5) :
    5 * (KK : ℝ) * 1000000000 * (1 / 5 * ∑ j, c j * ((W j - 100000000000) / 1000000000 + ∑ ρ, rowα R ρ j * (X ρ j / 1000000000))) =
      KK * (c 0 * W 0 + c 1 * W 1 + (c 2 * W 2 + c 3 * W 3)) - 5 * KK * 100000000000 +
        KK * (c 0 * X 0 0 + c 1 * X 0 1 + (c 2 * X 0 2 + c 3 * X 0 3) + (c 2 * X 1 2 + c 3 * X 1 3 + (c 2 * X 2 2 + c 3 * X 2 3))) +
        (R.kp * (c 0 * X 1 0 + c 1 * X 1 1) + R.km * (c 0 * X 2 0 + c 1 * X 2 1)) := by
  have hK : (KK : ℝ) ≠ 0 := by norm_num [KK]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, rowα, Matrix.cons_val]
  field_simp
  linear_combination (-(KK : ℝ) * 100000000000) * hc

theorem sum_beta (R : Rows) (c W : Fin 4 → ℝ) (X : Fin 3 → Fin 4 → ℝ) (hc : c 0 + c 1 + c 2 + c 3 = 5) :
    405 * (KK : ℝ) * 1000000000 *
        (1 / 5 * ∑ j, c j * (40 / 81 * ((W j - 100000000000) / 1000000000) + ∑ ρ, rowβ R ρ j * (X ρ j / 1000000000))) =
      40 * KK * (c 0 * W 0 + c 1 * W 1 + (c 2 * W 2 + c 3 * W 3)) - 200 * KK * 100000000000 +
        81 * (KK * (c 0 * X 0 0 + c 1 * X 0 1 + (c 2 * X 2 2 + c 3 * X 2 3)) +
          (R.kp * (c 0 * X 1 0 + c 1 * X 1 1) + R.h2 * (c 0 * X 1 0 + c 1 * X 1 1 + (c 2 * X 1 2 + c 3 * X 1 3)) +
            R.h3 * (c 0 * X 2 0 + c 1 * X 2 1 + (c 2 * X 2 2 + c 3 * X 2 3)))) -
        81 * (R.z * (c 0 * X 2 0 + c 1 * X 2 1 + (c 2 * X 2 2 + c 3 * X 2 3))) := by
  have hK : (KK : ℝ) ≠ 0 := by norm_num [KK]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, rowβ, Matrix.cons_val]
  field_simp
  linear_combination (-(KK : ℝ) * 1620000000000000) * hc

/-- The coefficient of the dual bound, multiplied by `405 K R` and shifted by `200 K Ω`, is at most the computed one. -/
theorem coef_ge (R : Rows) (w : Mult) (P : ℕ) (π : ℕ → ℝ) (ε : ℝ)
    (hπ : ∀ j, 1 ≤ j → j ≤ 5 → 1 + ε * π j = ((fld P (j - 1) : ℕ) - 100000000000) / 1000000000) (x : Fin 5 → Fin 4) :
    405 * (KK : ℝ) * 1000000000 * dualCoef (rowα R) (rowβ R) (omR w) (xiR w) π ε x + 200 * (KK : ℝ) * 100000000000 ≤
      (cfx R w P x : ℕ) := by
  have hKK : (KK : ℝ) = 104857600000 := by norm_num [KK]
  have hK0 : (0 : ℝ) < KK := by rw [hKK]; norm_num
  have hsum : cnt x 0 + cnt x 1 + cnt x 2 + cnt x 3 = 5 := by rw [← Fin.sum_univ_four fun j => cnt x j]; exact sum_cnt x
  have hsumR : (cnt x 0 + cnt x 1 + cnt x 2 + cnt x 3 : ℝ) = 5 := by exact_mod_cast hsum
  have hnB := numB_eq x
  let Wf : Fin 4 → ℝ := fun i => ((![w.w0, w.w1, w.w2, w.w3] i : ℕ) : ℝ)
  have ha := sum_alpha R (fun j => (cnt x j : ℝ)) Wf (fun ρ j => (Xf w x ρ j : ℝ)) hsumR
  have hb := sum_beta R (fun j => (cnt x j : ℝ)) Wf (fun ρ j => (Xf w x ρ j : ℝ)) hsumR
  have ha' := sum_rows w x (omR w) (rowα R)
  have hb' := sum_rows w x (fun i => 40 / 81 * omR w i) (rowβ R)
  have hc := coef_real KK 100000000000 R w (fld P (Nat.pred (cnt x 2 + cnt x 3)))
    (okN (cnt x 0) (cnt x 1) (cnt x 2) (cnt x 3)) (cnt x 0) (cnt x 1) (cnt x 2) (cnt x 3)
    (cond (Nat.beq (cnt x 0) 0) 0 (idx (cnt x 1) (cnt x 2) (cnt x 3)))
    (cond (Nat.beq (cnt x 1) 0) 0 (idx (cnt x 1 - 1) (cnt x 2) (cnt x 3)))
    (cond (Nat.beq (cnt x 2) 0) 0 (idx (cnt x 1) (cnt x 2 - 1) (cnt x 3)))
    (cond (Nat.beq (cnt x 3) 0) 0 (idx (cnt x 1) (cnt x 2) (cnt x 3 - 1)))
    (cnt x 0 * w.w0 + cnt x 1 * w.w1 + (cnt x 2 * w.w2 + cnt x 3 * w.w3))
    (cnt x 0 * Xf w x 0 0 + cnt x 1 * Xf w x 0 1) (cnt x 2 * Xf w x 0 2 + cnt x 3 * Xf w x 0 3)
    (cnt x 0 * Xf w x 1 0 + cnt x 1 * Xf w x 1 1) (cnt x 2 * Xf w x 1 2 + cnt x 3 * Xf w x 1 3)
    (cnt x 0 * Xf w x 2 0 + cnt x 1 * Xf w x 2 1) (cnt x 2 * Xf w x 2 2 + cnt x 3 * Xf w x 2 3)
    rfl (congrArg₂ Nat.add (mul_cond _ _ _) (mul_cond _ _ _)) (congrArg₂ Nat.add (mul_cond _ _ _) (mul_cond _ _ _))
    (congrArg₂ Nat.add (mul_cond _ _ _) (mul_cond _ _ _)) (congrArg₂ Nat.add (mul_cond _ _ _) (mul_cond _ _ _))
    (congrArg₂ Nat.add (mul_cond _ _ _) (mul_cond _ _ _)) (congrArg₂ Nat.add (mul_cond _ _ _) (mul_cond _ _ _))
  refine le_trans ?_ hc
  -- the second part of the coefficient
  have hnum : (if Allowed x then
      max 0 (1 + ε * π (numB x) - 1 / 5 * ∑ k, (omR w (x k) + ∑ ρ, rowα R ρ (x k) * xiR w ρ (k.removeNth x))) else 0) ≤
      (okN (cnt x 0) (cnt x 1) (cnt x 2) (cnt x 3) : ℝ) * max 0 (((fld P (Nat.pred (cnt x 2 + cnt x 3)) : ℕ) - 100000000000) / 1000000000 -
          1 / 5 * ∑ k, (omR w (x k) + ∑ ρ, rowα R ρ (x k) * xiR w ρ (k.removeNth x))) := by
    split_ifs with h
    · rw [okN_of_allowed h, Nat.cast_one, one_mul, hπ (numB x), hnB]
      · rfl
      · obtain ⟨i, hi⟩ := h.1
        exact Finset.card_pos.2 ⟨i, by simpa using hi⟩
      · omega
    · positivity
  unfold dualCoef
  have hm := mul_le_mul_of_nonneg_left hnum (by positivity : 0 ≤ 405 * (KK : ℝ) * 1000000000)
  rw [ha'] at hm ⊢
  rw [hb', mul_add]
  have ha2 : ∀ p s : ℝ, 405 * (KK : ℝ) * 1000000000 * (s * max 0 ((p - 100000000000) / 1000000000 -
      1 / 5 * ∑ j, (cnt x j : ℝ) * (omR w j + ∑ ρ, rowα R ρ j * ((Xf w x ρ j : ℝ) / 1000000000)))) =
      81 * s * max 0 (5 * KK * (p - 100000000000) - 5 * (KK : ℝ) * 1000000000 *
        (1 / 5 * ∑ j, (cnt x j : ℝ) * (omR w j + ∑ ρ, rowα R ρ j * ((Xf w x ρ j : ℝ) / 1000000000)))) := fun p s => by
    have : ∀ y : ℝ, max 0 (5 * KK * (p - 100000000000) - 5 * (KK : ℝ) * 1000000000 * y) =
        5 * (KK : ℝ) * 1000000000 * max 0 ((p - 100000000000) / 1000000000 - y) := fun y => by
      rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
      congr 1; ring
    rw [this]; ring
  rw [ha2] at hm
  refine (add_le_add_left (add_le_add_right hm _) _).trans ?_
  have hb2 : (405 * (KK : ℝ) * 1000000000 * (1 / 5 * ∑ j, (cnt x j : ℝ) * (40 / 81 * omR w j +
      ∑ ρ, rowβ R ρ j * ((Xf w x ρ j : ℝ) / 1000000000)))) = _ := hb
  have ha3 : 5 * (KK : ℝ) * 1000000000 * (1 / 5 * ∑ j, (cnt x j : ℝ) * (omR w j +
      ∑ ρ, rowα R ρ j * ((Xf w x ρ j : ℝ) / 1000000000))) = _ := ha
  rw [hb2, ha3]
  refine le_of_eq ?_
  have w0 : Wf 0 = w.w0 := rfl
  have w1 : Wf 1 = w.w1 := rfl
  have w2 : Wf 2 = w.w2 := rfl
  have w3 : Wf 3 = w.w3 := rfl
  rw [w0, w1, w2, w3]
  push_cast
  have hmax : ∀ s t t' : ℝ, t = t' → s * max 0 t = s * max 0 t' := fun s t t' h => by rw [h]
  rw [hmax _ _ _ (by ring : _ = (5 * (KK * (((fld P (Nat.pred (cnt x 2 + cnt x 3)) : ℕ) : ℝ) + 100000000000)) -
    (KK * (cnt x 0 * w.w0 + cnt x 1 * w.w1 + (cnt x 2 * w.w2 + cnt x 3 * w.w3) + 5 * 100000000000) +
      KK * (cnt x 0 * Xf w x 0 0 + cnt x 1 * Xf w x 0 1 + (cnt x 2 * Xf w x 0 2 + cnt x 3 * Xf w x 0 3) +
        (cnt x 2 * Xf w x 1 2 + cnt x 3 * Xf w x 1 3 + (cnt x 2 * Xf w x 2 2 + cnt x 3 * Xf w x 2 3))) +
      (R.kp * (cnt x 0 * Xf w x 1 0 + cnt x 1 * Xf w x 1 1) + R.km * (cnt x 0 * Xf w x 2 0 + cnt x 1 * Xf w x 2 1)))))]
  ring

end Turan5.Kernel
