import PowersFive.Low.Corner.Point

/-!
# From the conditions of a corner region to a certificate

`Reg.Good R v`: all expressions of `R.side` and `R.main` are nonnegative at the box point `v`. Together with `Reg.Pt` this gives a certificate:
* `certS`: type S with `σ ≤ wt`;
* `certE`: type E with the gain `γ`; here `wt = γ₀ (a⁴ b - X⁴ (b - Z))` with `γ ≤ γ₀`, and the multiplier of the type `(4, 0, 0, 1)` has to be at least `γ / 5`.
-/

namespace PowersFive.Low.Corner

open Finset Powers PowersFive.Dual

namespace Reg

/-- All conditions hold at the point `v`. -/
def Good (R : Reg) (v : ℕ → ℝ) : Prop := (∀ e ∈ R.side tyL eyL, 0 ≤ e.re v) ∧ 0 ≤ (R.main tyL eyL).re v

/-- The type with the gain. -/
def e41 : Fin 4 → ℕ := ![4, 0, 0, 1]

/-- The multipliers for the E-form. -/
noncomputable def ed (R : Reg) (v : ℕ → ℝ) (p a γ : ℝ) : ED 2 where
  w := 1
  mu := fun i => (R.mui i).re v
  nu := ![(R.nui 0).re v, (R.nui 1).re v]
  om := ![fun _ => 1, ![3 * (1 - a), 3 * (1 - a), 3 / 2 * a, 3 / 2 * a]]
  x := fun τ => (R.xi (ix τ)).re v
  wc := fun _ => 0
  y := fun τ => (R.yi (ix τ)).re v
  V := fun τ => ![(R.VA (ix τ)).re v, (R.VA (ix τ)).re v, (R.VB (ix τ)).re v, (R.VB (ix τ)).re v]
  P := fun τ => p * (R.cls (τ 1) (τ 2) (τ 3)).re v
  s := fun ε => if ε ∈ etys then (R.sE (toEy ε)).re v - (if ε = e41 then γ / 5 else 0) else 0

variable {R : Reg} {v : ℕ → ℝ} {g p a k ze th : ℝ}

theorem Good.con0 (h : R.Good v) {e : Ex} (he : e ∈ R.con0) : 0 ≤ e.re v := h.1 e (List.mem_append_left _ he)

theorem Good.conT (h : R.Good v) {τ : Fin 4 → ℕ} (hτ : τ ∈ tys) {e : Ex} (he : e ∈ R.conT (toTy τ)) : 0 ≤ e.re v :=
  h.1 e (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨toTy τ, by rw [tyL_eq]; exact List.mem_map_of_mem hτ, he⟩)))

theorem Good.conE (h : R.Good v) {ε : Fin 4 → ℕ} (hε : ε ∈ etys) {e : Ex} (he : e ∈ R.conE (toEy ε)) : 0 ≤ e.re v :=
  h.1 e (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨toEy ε, by rw [eyL_eq]; exact List.mem_map_of_mem hε, he⟩)))

theorem Good.mu (h : R.Good v) (i : Fin 4) : 0 ≤ (R.mui i).re v ∧ (R.mui i).re v ≤ 1000 := by
  have h1 : ∀ i : Fin 4, R.mui i ∈ R.con0 := fun i => by fin_cases i <;> simp [Reg.con0]
  have h2 : ∀ i : Fin 4, c 1000 1 - R.mui i ∈ R.con0 := fun i => by fin_cases i <;> simp [Reg.con0]
  have h3 := h.con0 (h2 i)
  simp only [re_sub, re_c] at h3
  norm_num at h3
  exact ⟨h.con0 (h1 i), by linarith⟩

theorem cof_re (τ : Fin 4 → ℕ) : (R.cof (τ 0) (τ 1) (τ 2) (τ 3)).re v = 1 + ∑ i : Fin 4, (R.mui i).re v * τ i := by
  rw [Fin.sum_univ_four]; simp [Reg.cof]; ring

/-- The linear bounds. -/
theorem V_ok (hP : R.Pt v g p a k ze th) (h : R.Good v) {τ : Fin 4 → ℕ} (hτ : τ ∈ tys) {c : Fin 4 → ℝ}
    (hc : Point a k (a - th * (ze * (1 - a))) (ze * (1 - a)) [] τ c) :
    (1 + ∑ i : Fin 4, (R.mui i).re v * τ i) * (∑ i, c i) ^ p ≤ g * ((R.VA (ix τ)).re v * (c 0 + c 1) + (R.VB (ix τ)).re v * (c 2 + c 3)) := by
  have hs : 0 ≤ ∑ i, c i := sum_nonneg fun i _ => hc.nonneg i
  have g0 := hP.g0
  have hco : 0 < 1 + ∑ i : Fin 4, (R.mui i).re v * τ i := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => mul_nonneg (h.mu i).1 (Nat.cast_nonneg _))
  have hcl := hP.cls_ok hc
  have hpw : (∑ i, c i) ^ p = (∑ i, c i) ^ (p - 1) * ∑ i, c i := by
    rcases hs.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by linarith [hP.hp]), mul_zero]
    · rw [Real.rpow_sub_one h0.ne', div_mul_cancel₀ _ h0.ne']
  -- types with a class bound
  have simple : ∀ {VA VB : ℝ}, c 0 + c 1 = 0 ∨ (1 + ∑ i : Fin 4, (R.mui i).re v * τ i) * (R.cls (τ 1) (τ 2) (τ 3)).re v ≤ VA →
      (1 + ∑ i : Fin 4, (R.mui i).re v * τ i) * (R.cls (τ 1) (τ 2) (τ 3)).re v ≤ VB →
      (1 + ∑ i : Fin 4, (R.mui i).re v * τ i) * (∑ i, c i) ^ p ≤ g * (VA * (c 0 + c 1) + VB * (c 2 + c 3)) := fun {VA VB} hA hB => by
    have c01 : 0 ≤ c 0 + c 1 := add_nonneg (hc.nonneg 0) (hc.nonneg 1)
    have c23 : 0 ≤ c 2 + c 3 := add_nonneg (hc.nonneg 2) (hc.nonneg 3)
    have e : ∑ i, c i = (c 0 + c 1) + (c 2 + c 3) := by rw [Fin.sum_univ_four]; ring
    calc _ = (1 + ∑ i : Fin 4, (R.mui i).re v * τ i) * ((∑ i, c i) ^ (p - 1) * ∑ i, c i) := by rw [hpw]
      _ ≤ (1 + ∑ i : Fin 4, (R.mui i).re v * τ i) * ((g * (R.cls (τ 1) (τ 2) (τ 3)).re v) * ∑ i, c i) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcl hs) hco.le
      _ = g * (((1 + ∑ i : Fin 4, (R.mui i).re v * τ i) * (R.cls (τ 1) (τ 2) (τ 3)).re v) * (c 0 + c 1) +
            ((1 + ∑ i : Fin 4, (R.mui i).re v * τ i) * (R.cls (τ 1) (τ 2) (τ 3)).re v) * (c 2 + c 3)) := by rw [e]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ (mul_le_mul_of_nonneg_right hB c23)) g0.le
        rcases hA with h0 | hA
        · rw [h0, mul_zero, mul_zero]
        · exact mul_le_mul_of_nonneg_right hA c01
  have hT := fun e he => h.conT hτ (e := e) he
  simp only [Reg.conT, toTy] at hT
  by_cases hA : Nat.beq (τ 2 + τ 3) 0 = true
  · rw [hA] at hT
    have h1 := hT (R.VB (ix τ) - R.cof (τ 0) (τ 1) (τ 2) (τ 3) * R.cls (τ 1) (τ 2) (τ 3)) (by simp)
    rw [re_sub, re_mul, cof_re] at h1
    have h2 := Nat.eq_of_beq_eq_true hA
    obtain ⟨z0, z1⟩ := hc.inA ⟨by omega, by omega⟩
    exact simple (Or.inl (by rw [z0, z1, add_zero])) (by linarith)
  · rw [Bool.not_eq_true] at hA
    rw [hA] at hT
    by_cases hN : Nat.beq (τ 1 + τ 3) 0 = true
    · rw [hN] at hT
      have h1 := hT (R.VA (ix τ) - R.cof (τ 0) (τ 1) (τ 2) (τ 3) * R.cls (τ 1) (τ 2) (τ 3)) (by simp)
      have h2 := hT (R.VB (ix τ) - R.cof (τ 0) (τ 1) (τ 2) (τ 3) * R.cls (τ 1) (τ 2) (τ 3)) (by simp)
      rw [re_sub, re_mul, cof_re] at h1 h2
      exact simple (Or.inr (by linarith)) (by linarith)
    · rw [Bool.not_eq_true] at hN
      rw [hN] at hT
      have h1 := hT (R.VB (ix τ) - R.cof (τ 0) (τ 1) (τ 2) (τ 3) * R.B) (by simp)
      have h2 := hT ((R.VA (ix τ) * R.e + R.VB (ix τ) * R.b) * R.vh - R.cof (τ 0) (τ 1) (τ 2) (τ 3) * R.vn * R.ein) (by simp)
      have h3 := hT (R.VA (ix τ) * (R.a - R.r) + R.VB (ix τ) * R.r - R.cof (τ 0) (τ 1) (τ 2) (τ 3) * R.A * R.a) (by simp)
      have h4 := hT (R.VA (ix τ) - R.VB (ix τ)) (by simp)
      simp only [re_sub, re_mul, re_add, cof_re, hP.ea, hP.eb] at h1 h2 h3 h4
      have r0 := h.con0 (e := R.e) (by simp [Reg.con0])
      have r1 := h.con0 (e := R.r) (by simp [Reg.con0])
      have r2 := h.con0 (e := R.b - R.r) (by simp [Reg.con0])
      rw [re_sub, hP.eb] at r2
      have l2 := hc.le 2; have l3 := hc.le 3
      simp only [atoms, Matrix.cons_val] at l2 l3
      have key := hP.line_real r0 r1 (by linarith) hco (VA := (R.VA (ix τ)).re v) (VB := (R.VB (ix τ)).re v) (x := c 0 + c 1) (y := c 2 + c 3) (by linarith) (by linarith) (by linarith) (by linarith)
        (add_nonneg (hc.nonneg 0) (hc.nonneg 1)) (add_nonneg (hc.nonneg 2) (hc.nonneg 3)) (by linarith)
        (by have := hc.sum; rw [Fin.sum_univ_four] at this; linarith) (by have := hc.sel; linarith)
      rw [Fin.sum_univ_four (f := c), show c 0 + c 1 + c 2 + c 3 = c 0 + c 1 + (c 2 + c 3) by ring]
      exact key

/-- The coefficient of an edge type without the gain. -/
theorem cf5_re (hP : R.Pt v g p a k ze th) (ε : Fin 4 → ℕ) (γ : ℝ) : (R.ed v p a γ).cf 0 k 0 ε = (R.cf5 (toEy ε)).re v := by
  have sd : ∀ (t1 t2 t3 j n : ℕ) (V mu sd : Ex), (R.side5 t1 t2 t3 (if n = 0 then 0 else j) V mu sd n).re v =
      n * (V.re v + p * (R.cls t1 t2 t3).re v * mu.re v - (R.xi j).re v - (R.yi j).re v * sd.re v) := fun t1 t2 t3 j n V mu sd => by
    by_cases hn : n = 0
    · subst hn; simp [Reg.side5]
    · have hb : Nat.beq n 0 = false := by
        rcases hb : Nat.beq n 0 with _ | _
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) hn
      rw [Reg.side5, hb, ite_eq_right hn]
      simp only [Bool.cond_false, re_mul, re_sub, re_add, re_c, re_o1, hP.eq]
      push_cast; ring
  have V0 : ∀ (n j : ℕ) (W : ℕ → Ex), (n : ℝ) * (W (if n = 0 then 0 else j)).re v = n * (W j).re v := fun n j W => by
    by_cases hn : n = 0
    · subst hn; simp
    · rw [ite_eq_right hn]
  have hW : (R.ed v p a γ).W ε = (R.nui 0).re v + (R.nui 1).re v * ((3 * (1 - a)) ^ (ε 0 + ε 1) * (3 / 2 * a) ^ (ε 2 + ε 3)) := by
    simp only [ED.W, ed, Fin.sum_univ_two, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, mul_one, pow_add]
    ring
  have hr : (R.cf5 (toEy ε)).re v =
      ((ε 0 : ℝ) * ((R.VA (if ε 0 = 0 then 0 else ix (pred ε 0))).re v + p * (R.cls (ε 1) (ε 2) (ε 3)).re v * (R.mui 0).re v - (R.xi (ix (pred ε 0))).re v -
          (R.yi (ix (pred ε 0))).re v * k) +
        ε 1 * ((R.VA (if ε 1 = 0 then 0 else ix (pred ε 1))).re v + p * (R.cls (ε 1 - 1) (ε 2) (ε 3)).re v * (R.mui 1).re v - (R.xi (ix (pred ε 1))).re v -
          (R.yi (ix (pred ε 1))).re v * k) +
        (ε 2 * ((R.VB (if ε 2 = 0 then 0 else ix (pred ε 2))).re v + p * (R.cls (ε 1) (ε 2 - 1) (ε 3)).re v * (R.mui 2).re v - (R.xi (ix (pred ε 2))).re v -
          (R.yi (ix (pred ε 2))).re v * 1) +
        ε 3 * ((R.VB (if ε 3 = 0 then 0 else ix (pred ε 3))).re v + p * (R.cls (ε 1) (ε 2) (ε 3 - 1)).re v * (R.mui 3).re v - (R.xi (ix (pred ε 3))).re v -
          (R.yi (ix (pred ε 3))).re v * 1))) -
      5 * ((R.nui 0).re v + (R.nui 1).re v * ((3 * (1 - a)) ^ (ε 0 + ε 1) * (3 / 2 * a) ^ (ε 2 + ε 3))) := by
    simp only [Reg.cf5, toEy, re_sub, re_add, re_mul, re_pw, re_c, re_o1, hP.eb, hP.ea, hP.ek, sd]
    push_cast
    norm_num
  rw [hr, ED.cf, hW, Fin.sum_univ_four]
  congr 1
  have g0 : ∀ τ i, gm 0 τ i = 0 := fun τ i => by unfold gm; split_ifs <;> rfl
  have a0 := V0 (ε 0) (ix (pred ε 0)) R.VA
  have a1 := V0 (ε 1) (ix (pred ε 1)) R.VA
  have a2 := V0 (ε 2) (ix (pred ε 2)) R.VB
  have a3 := V0 (ε 3) (ix (pred ε 3)) R.VB
  have p0 : pred ε 0 1 = ε 1 ∧ pred ε 0 2 = ε 2 ∧ pred ε 0 3 = ε 3 := by simp [pred]
  have p1 : pred ε 1 1 = ε 1 - 1 ∧ pred ε 1 2 = ε 2 ∧ pred ε 1 3 = ε 3 := by simp [pred]
  have p2 : pred ε 2 1 = ε 1 ∧ pred ε 2 2 = ε 2 - 1 ∧ pred ε 2 3 = ε 3 := by simp [pred]
  have p3 : pred ε 3 1 = ε 1 ∧ pred ε 3 2 = ε 2 ∧ pred ε 3 3 = ε 3 - 1 := by simp [pred]
  have d0 : ∀ i : Fin 4, PowersFive.Dual.side k i = ![k, k, 1, 1] i := fun i => by fin_cases i <;> simp [PowersFive.Dual.side]
  simp only [ed, g0, d0, p0, p1, p2, p3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_mul, sub_zero, Fin.val_zero, Fin.val_one,
    show ((2 : Fin 4) : ℕ) = 2 from rfl, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  norm_num
  linear_combination -a0 - a1 - a2 - a3

theorem cf_le (hP : R.Pt v g p a k ze th) (h : R.Good v) {γ : ℝ} (hγ : 0 ≤ γ) {ε : Fin 4 → ℕ} (hε : ε ∈ etys) :
    (R.ed v p a γ).cf γ k 0 ε ≤ 5 * (R.ed v p a γ).s ε := by
  have h1 := h.conE hε (e := c 5 1 * R.sE (toEy ε) - R.cf5 (toEy ε)) (by simp [Reg.conE])
  simp only [re_sub, re_mul, re_c, ← cf5_re hP ε γ] at h1
  have h2 : (R.ed v p a γ).cf γ k 0 ε = (R.ed v p a γ).cf 0 k 0 ε - ∑ i, (ε i : ℝ) * gm γ (pred ε i) i := by
    have g0 : ∀ τ i, gm 0 τ i = 0 := fun τ i => by unfold gm; split_ifs <;> rfl
    simp only [ED.cf, g0, Fin.sum_univ_four]; ring
  have hs : (R.ed v p a γ).s ε = (R.sE (toEy ε)).re v - (if ε = e41 then γ / 5 else 0) := by simp only [ed]; rw [ite_eq_left hε]
  have h3 : 5 * (if ε = e41 then γ / 5 else 0) ≤ ∑ i, (ε i : ℝ) * gm γ (pred ε i) i := by
    by_cases he : ε = e41
    · subst he
      rw [ite_eq_left rfl]
      have : gm γ (pred e41 3) 3 = γ := by unfold gm; exact ite_eq_left ⟨by constructor <;> simp [pred, e41], Or.inr rfl⟩
      have h30 : ∀ i, 0 ≤ ((e41 i : ℕ) : ℝ) * gm γ (pred e41 i) i := fun i => mul_nonneg (Nat.cast_nonneg _) (by unfold gm; split_ifs <;> linarith)
      have := single_le_sum (f := fun i => ((e41 i : ℕ) : ℝ) * gm γ (pred e41 i) i) (fun i _ => h30 i) (mem_univ 3)
      simp only [‹gm γ (pred e41 3) 3 = γ›] at this
      have e : ((e41 3 : ℕ) : ℝ) = 1 := by simp [e41]
      rw [e] at this; linarith
    · rw [ite_eq_right he, mul_zero]
      exact sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (by unfold gm; split_ifs <;> linarith)
  rw [h2, hs]
  norm_num at h1
  linarith

/-- The conditions of the E-form. -/
theorem ok (hP : R.Pt v g p a k ze th) (h : R.Good v) {γ : ℝ} (hγ : 0 ≤ γ) (hs : 0 < γ → γ / 5 ≤ (R.sE (toEy e41)).re v) :
    (R.ed v p a γ).OK 1000 g γ p a k (a - th * (ze * (1 - a))) (ze * (1 - a)) [] 0 (1 - a) := by
  have b0 := hP.b0; have ha := hP.ha
  refine ⟨by simp [ed], by simp [ed], fun i => (h.mu i).1, fun i => (h.mu i).2, ?_, ?_, ?_, fun τ _ => le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact h.con0 (e := R.nui 0) (by simp [Reg.con0])
    · exact h.con0 (e := R.nui 1) (by simp [Reg.con0])
  · intro i j; fin_cases i <;> fin_cases j <;> simp [ed] <;> linarith
  · intro τ hτ; exact h.conT hτ (e := R.xi (ix τ)) (by simp [Reg.conT, toTy])
  · intro τ hτ; exact h.conT hτ (e := R.yi (ix τ)) (by simp [Reg.conT, toTy])
  · intro ε
    simp only [ed]
    by_cases hε : ε ∈ etys
    · rw [ite_eq_left hε]
      have h1 := h.conE hε (e := R.sE (toEy ε)) (by simp [Reg.conE])
      by_cases he : ε = e41
      · subst he; rw [ite_eq_left rfl]
        rcases hγ.eq_or_lt with h0 | h0
        · rw [← h0]; simpa using h1
        · linarith [hs h0]
      · rw [ite_eq_right he]; simpa using h1
    · rw [ite_eq_right hε]
  · intro τ _ c hc
    have l2 := hc.le 2; have l3 := hc.le 3
    simp only [atoms, Matrix.cons_val] at l2 l3
    rw [zero_mul, zero_add]; linarith
  · intro τ hτ c hc
    have := V_ok hP h hτ hc
    simp only [ed, Fin.sum_univ_four (f := fun i => ![(R.VA (ix τ)).re v, (R.VA (ix τ)).re v, (R.VB (ix τ)).re v, (R.VB (ix τ)).re v] i * c i)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show ∀ A B : ℝ, A * c 0 + A * c 1 + B * c 2 + B * c 3 = A * (c 0 + c 1) + B * (c 2 + c 3) from fun A B => by ring]
    exact this
  · intro τ _ c hc
    have := mul_le_mul_of_nonneg_left (hP.cls_ok hc) (show 0 ≤ p by linarith [hP.hp])
    simp only [ed]; linarith
  · intro ε hε ho
    exact cf_le hP h hγ (by rw [etys_eq, List.mem_filter]; exact ⟨hε, by simpa using ho⟩)

/-- The linear forms of the two half planes. -/
def ls (k : ℝ) : Fin 4 → ℝ := ![k, 0, 1, 0]
def lc : Fin 4 → ℝ := ![0, 0, 1, 1]

theorem sum_in (u : Fin 4 → ℝ) (γ : ℝ) : (tys.map fun τ => (mult τ : ℝ) * (∏ i, u i ^ τ i) * ∑ i, gm γ τ i * u i).sum = γ * (u 2 + u 3) * (u 0 + u 1) ^ 4 := by
  simp only [tys, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.prod_univ_four, Fin.sum_univ_four, gm, inA, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mult, Nat.factorial]
  norm_num
  ring

/-- The final inequality. -/
theorem fin_eq (hP : R.Pt v g p a k ze th) (γ : ℝ) :
    (fty.map fun ε => (multE ε : ℝ) * (∏ i, atoms a (a - th * (ze * (1 - a))) (ze * (1 - a)) i ^ ε i) * ((R.ed v p a γ).sl γ (R.T.re v) p (ls k) lc ε / 5)).sum =
      (R.main tyL eyL).re v + R.wt.re v - γ * (a ^ 4 * (1 - a) - R.X.re v ^ 4 * R.u3.re v) := by
  set u := atoms a (a - th * (ze * (1 - a))) (ze * (1 - a)) with hu
  have hu1 : ∑ i, u i = 1 := by rw [Fin.sum_univ_four]; simp [hu, atoms]
  have ue : ∀ i, u i = ![R.X.re v, R.u1.re v, R.Z.re v, R.u3.re v] i := hP.at0
  have u0 : u 0 = R.X.re v := ue 0
  have u1 : u 1 = R.u1.re v := ue 1
  have u2 : u 2 = R.Z.re v := ue 2
  have u3 : u 3 = R.u3.re v := ue 3
  have hA : ∑ i, onA i * u i = a := by rw [Fin.sum_univ_four]; simp [hu, atoms, onA]
  have hS : ∑ i, ls k i * u i = R.h.re v := by rw [Fin.sum_univ_four, hP.rh]; simp [hu, atoms, ls]
  rw [← final (R.ed v p a γ) hu1, hA, hS]
  have mon : ∀ τ : Fin 4 → ℕ, (R.mon (τ 0) (τ 1) (τ 2) (τ 3)).re v = ∏ i, u i ^ τ i := fun τ => by
    rw [Fin.prod_univ_four, u0, u1, u2, u3]; simp only [Reg.mon, re_mul, re_pw]; ring
  -- the sum over the 4-types
  have s4 : ((tyL.map R.m4).map (Ex.re v)).sum = (tys.map fun τ => (mult τ : ℝ) * (∏ i, u i ^ τ i) * ((R.xi (ix τ)).re v * a + (R.yi (ix τ)).re v * R.h.re v)).sum := by
    rw [tyL_eq, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun τ _ => ?_
    simp only [Function.comp, Reg.m4, toTy, re_mul, re_add, re_c, mon, hP.ea, Nat.cast_one, div_one]
    ring
  -- the sum over the edge types
  have s5 : ((eyL.map R.m5).map (Ex.re v)).sum = (etys.map fun ε => (multE ε : ℝ) * (∏ i, u i ^ ε i) * (R.sE (toEy ε)).re v).sum := by
    rw [eyL_eq, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun ε _ => ?_
    have := mon ε
    simp only [Function.comp, Reg.m5, re_mul, re_c]
    rw [show R.mon (toEy ε).t0 (toEy ε).t1 (toEy ε).t2 (toEy ε).t3 = R.mon (ε 0) (ε 1) (ε 2) (ε 3) from rfl, this, show (toEy ε).m = multE ε from rfl]
    push_cast; ring
  have s6 : (tys.map fun τ => (mult τ : ℝ) * (∏ i, u i ^ τ i) * ∑ i, (if occ (succ τ i) then (R.ed v p a γ).s (succ τ i) else 0) * u i).sum =
      (etys.map fun ε => (multE ε : ℝ) * (∏ i, u i ^ ε i) * (R.sE (toEy ε)).re v).sum - γ * (u 0 ^ 4 * u 3) := by
    rw [lift u fun τ i => if occ (succ τ i) then (R.ed v p a γ).s (succ τ i) else 0]
    have e1 : (fty.map fun ε => (multE ε : ℝ) * (∏ i, u i ^ ε i) * ((∑ i, (ε i : ℝ) * (if occ (succ (pred ε i) i) then (R.ed v p a γ).s (succ (pred ε i) i) else 0)) / 5)) =
        fty.map fun ε => if occ ε then (multE ε : ℝ) * (∏ i, u i ^ ε i) * (R.ed v p a γ).s ε else 0 := by
      refine List.map_congr_left fun ε hε => ?_
      rw [sum_occ hε]
      split_ifs <;> ring
    have e2 : ∀ l : List (Fin 4 → ℕ), (l.map fun ε => if occ ε then (multE ε : ℝ) * (∏ i, u i ^ ε i) * (R.ed v p a γ).s ε else 0).sum =
        ((l.filter fun ε => occ ε).map fun ε => (multE ε : ℝ) * (∏ i, u i ^ ε i) * (R.ed v p a γ).s ε).sum := fun l => by
      induction l with
      | nil => rfl
      | cons x l ih =>
        by_cases hx : occ x
        · rw [List.filter_cons_of_pos (by simpa using hx), List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, ite_eq_left hx]
        · rw [List.filter_cons_of_neg (by simpa using hx), List.map_cons, List.sum_cons, ih, ite_eq_right hx, zero_add]
    rw [e1, e2, ← etys_eq]
    have e3 : (etys.map fun ε => (multE ε : ℝ) * (∏ i, u i ^ ε i) * (R.sE (toEy ε)).re v) =
        etys.map fun ε => (multE ε : ℝ) * (∏ i, u i ^ ε i) * (R.ed v p a γ).s ε + (if ε = e41 then γ * (u 0 ^ 4 * u 3) else 0) := by
      refine List.map_congr_left fun ε hε => ?_
      simp only [ed]; rw [ite_eq_left hε]
      by_cases he : ε = e41
      · subst he
        have h5 : multE e41 = 5 := by decide
        rw [ite_eq_left rfl, ite_eq_left rfl, h5, Fin.prod_univ_four]
        simp only [e41, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        push_cast; ring
      · rw [ite_eq_right he, ite_eq_right he, sub_zero, add_zero]
    have e4 : (etys.map fun ε => if ε = e41 then γ * (u 0 ^ 4 * u 3) else 0).sum = γ * (u 0 ^ 4 * u 3) := by
      have hd : etys.Nodup := by decide +kernel
      have hm : e41 ∈ etys := by decide +kernel
      rw [← List.sum_toFinset _ hd, sum_ite_eq' , ite_eq_left (List.mem_toFinset.2 hm)]
    rw [e3, List.sum_map_add, e4, add_sub_cancel_right]
  have s7 := sum_in u γ
  have split : (tys.map fun τ => (mult τ : ℝ) * (∏ i, u i ^ τ i) * ((R.ed v p a γ).x τ * a + (R.ed v p a γ).wc τ * (∑ i, lc i * u i) + (R.ed v p a γ).y τ * R.h.re v +
        ∑ i, gm γ τ i * u i + ∑ i, (if occ (succ τ i) then (R.ed v p a γ).s (succ τ i) else 0) * u i)).sum =
      (tys.map fun τ => (mult τ : ℝ) * (∏ i, u i ^ τ i) * ((R.xi (ix τ)).re v * a + (R.yi (ix τ)).re v * R.h.re v)).sum +
        (tys.map fun τ => (mult τ : ℝ) * (∏ i, u i ^ τ i) * ∑ i, gm γ τ i * u i).sum +
        (tys.map fun τ => (mult τ : ℝ) * (∏ i, u i ^ τ i) * ∑ i, (if occ (succ τ i) then (R.ed v p a γ).s (succ τ i) else 0) * u i).sum := by
    rw [← List.sum_map_add, ← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun τ _ => ?_
    simp only [ed]; ring
  rw [split, s7, s6, ← s4, ← s5]
  have m1 : ∑ i, (R.ed v p a γ).mu i * u i = R.mm.re v := by
    rw [Fin.sum_univ_four, u0, u1, u2, u3]; simp only [ed, Reg.mm, re_add, re_mul]; norm_num; ring
  have m2 : ∑ j, (R.ed v p a γ).nu j * (∑ i, (R.ed v p a γ).om j i * u i) ^ 5 = (R.nui 0).re v + (R.nui 1).re v * R.om.re v ^ 5 := by
    have o1 : ∑ i, (R.ed v p a γ).om 0 i * u i = 1 := by rw [← hu1]; exact sum_congr rfl fun i _ => by simp [ed]
    have o2 : ∑ i, (R.ed v p a γ).om 1 i * u i = R.om.re v := by
      rw [Fin.sum_univ_four]; simp only [ed, hu, atoms, Reg.om, re_mul, re_c, hP.ea, hP.eb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
    rw [Fin.sum_univ_two, o1, o2]; simp [ed]
  rw [m1, m2, Reg.main]
  simp only [re_sub, re_add, re_mul, re_o1, re_c, re_sumE, re_pw, hP.eq, ← u0, ← u3]
  have u01 : u 0 + u 1 = a := by simp [hu, atoms]
  have u23 : u 2 + u 3 = 1 - a := by simp [hu, atoms]
  rw [u01, u23, show (R.ed v p a γ).w = 1 from rfl]
  push_cast; ring

variable {σ : ℝ}

theorem side_ls (a k X Z : ℝ) : ∑ i, ls k i * atoms a X Z i = k * X + Z := by rw [Fin.sum_univ_four]; simp [atoms, ls]
theorem side_lc (a X Z : ℝ) : ∑ i, lc i * atoms a X Z i = 1 - a := by rw [Fin.sum_univ_four]; simp [atoms, lc]

/-- Type S. -/
theorem certS (hP : R.Pt v g p a k ze th) (h : R.Good v) (hσ : σ ≤ R.wt.re v) : CertS 1000 σ p a k (a - th * (ze * (1 - a))) (ze * (1 - a)) [] := by
  have hX : 0 ≤ R.X.re v := h.con0 (by simp [Reg.con0])
  rw [hP.rX] at hX
  have b0 := hP.b0
  have hz := mul_nonneg hP.hze b0.le
  refine (ok hP h le_rfl fun h => absurd h (lt_irrefl _)).certS' hP.hg hP.hp hP.T hX (sub_le_self _ (mul_nonneg (by linarith [hP.hth]) hz)) hz
    (mul_le_of_le_one_left b0.le hP.hze1) (side_ls _ _ _ _) (side_lc _ _ _) ?_
  have := h.2
  rw [fin_eq hP]; linarith

/-- Type E. -/
theorem certE (hP : R.Pt v g p a k ze th) (h : R.Good v) {γ γ₀ δ : ℝ} (hγ : 0 ≤ γ) (hγ₀ : γ ≤ γ₀) (hδ : δ ≤ 1)
    (hw : R.wt.re v = γ₀ * (a ^ 4 * (1 - a) - R.X.re v ^ 4 * R.u3.re v)) (hs : γ / 5 ≤ (R.sE (toEy e41)).re v) :
    Cert 1000 σ δ γ p a k (a - th * (ze * (1 - a))) (ze * (1 - a)) [] := by
  have hX' : 0 ≤ R.X.re v := h.con0 (by simp [Reg.con0])
  have hX := hX'
  rw [hP.rX] at hX
  have b0 := hP.b0
  have hz := mul_nonneg hP.hze b0.le
  have hXa : a - th * (ze * (1 - a)) ≤ a := sub_le_self _ (mul_nonneg (by linarith [hP.hth]) hz)
  have hzb := mul_le_of_le_one_left b0.le hP.hze1
  refine (ok hP h hγ fun _ => hs).certE hP.hg hP.hp hP.T hX hXa hz hzb hδ (side_ls _ _ _ _) (side_lc _ _ _) ?_
  have h1 := h.2
  have h2 : 0 ≤ a ^ 4 * (1 - a) - R.X.re v ^ 4 * R.u3.re v := by
    rw [hP.rX, hP.ru3, sub_nonneg]
    exact mul_le_mul (pow_le_pow_left₀ hX hXa 4) (by linarith) (by linarith) (by positivity)
  have h3 := mul_le_mul_of_nonneg_right hγ₀ h2
  rw [fin_eq hP, hw]; linarith

end Reg

end PowersFive.Low.Corner
