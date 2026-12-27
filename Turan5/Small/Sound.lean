import Turan5.Small.Check
import Turan5.Proj

/-!
# The checker of Lemma 3.12 is sound

`Leaf.form_le`: if `L.check = true`, the form with the dual coefficients of `L` is at most `40 / 81 - 1 / 2000` on the
convex hull of the vertices of `L`. The multipliers `ω` have absolute value at most `10` (`Leaf.om_le`).
-/

namespace Turan5.Small

open Finset

/-- The coordinates of a vector. -/
def V4.get (v : V4) : Fin 4 → ℕ := ![v.a, v.b, v.c, v.d]

/-! ### Tables and forms -/

/-- The table of a function. -/
def tab : (n : ℕ) → ((Fin n → Fin 4) → ℕ) → Ten n
  | 0, f => f Fin.elim0
  | n + 1, f => (tab n fun x => f (Fin.cons 0 x), tab n fun x => f (Fin.cons 1 x),
      tab n fun x => f (Fin.cons 2 x), tab n fun x => f (Fin.cons 3 x))

theorem comb_tab (v : V4) : ∀ (n : ℕ) (f g h k : (Fin n → Fin 4) → ℕ),
    comb n v (tab n f) (tab n g) (tab n h) (tab n k) =
      tab n fun x => v.a * f x + v.b * g x + (v.c * h x + v.d * k x)
  | 0, _, _, _, _ => rfl
  | n + 1, f, g, h, k => by
    simp only [comb, tab]
    rw [comb_tab v n, comb_tab v n, comb_tab v n, comb_tab v n]

/-- Split off the first entry, for natural numbers. -/
theorem sum_cons_nat {k : ℕ} (F : (Fin (k + 1) → Fin 4) → ℕ) :
    ∑ x : Fin (k + 1) → Fin 4, F x = ∑ t : Fin k → Fin 4, ∑ v, F (Fin.cons v t) := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 4) _ _ fun p => rfl).symm

/-- The test `chk` bounds the form at all tuples of vectors of the list. -/
theorem chk_sound (vs : List V4) (B : ℕ) : ∀ (n : ℕ) (f : (Fin n → Fin 4) → ℕ), chk vs B n (tab n f) = true →
    ∀ p : Fin n → V4, (∀ i, p i ∈ vs) → ∑ x : Fin n → Fin 4, (∏ i, (p i).get (x i)) * f x < B
  | 0, f, h, p, _ => by
    simp only [chk, tab, Nat.blt_eq] at h
    simpa [Subsingleton.elim _ (Fin.elim0 : Fin 0 → Fin 4)] using h
  | n + 1, f, h, p, hp => by
    simp only [chk, tab, List.all_eq_true] at h
    have h0 := h (p 0) (hp 0)
    rw [comb_tab] at h0
    have h1 := chk_sound vs B n _ h0 (fun i => p i.succ) fun i => hp i.succ
    refine lt_of_eq_of_lt ?_ h1
    rw [sum_cons_nat]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_four, V4.get]
    simp
    ring

/-! ### Counting entries -/

/-- The number of entries `i` of a pattern. -/
def cnt {n : ℕ} (x : Fin n → Fin 4) (i : Fin 4) : ℕ := (univ.filter fun k => x k = i).card

theorem cnt_cons {n : ℕ} (j : Fin 4) (x : Fin n → Fin 4) (i : Fin 4) :
    cnt (Fin.cons j x : Fin (n + 1) → Fin 4) i = (if j = i then 1 else 0) + cnt x i := by
  unfold cnt
  rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
  simp

theorem tabC_eq (val : ℕ → ℕ → ℕ → ℕ → ℕ) : ∀ (n c0 c1 c2 c3 : ℕ), tabC val n c0 c1 c2 c3 =
    tab n fun x => val (c0 + cnt x 0) (c1 + cnt x 1) (c2 + cnt x 2) (c3 + cnt x 3)
  | 0, c0, c1, c2, c3 => by simp [tabC, tab, cnt]; rfl
  | n + 1, c0, c1, c2, c3 => by
    simp only [tabC, tab]
    rw [tabC_eq val n, tabC_eq val n, tabC_eq val n, tabC_eq val n]
    simp only [cnt_cons]
    simp [Nat.succ_eq_add_one, add_assoc]
    rfl

/-- A sum over the entries of a pattern. -/
theorem sum_entries {n : ℕ} (x : Fin n → Fin 4) (g : Fin 4 → ℝ) : ∑ k, g (x k) = ∑ i, (cnt x i : ℝ) * g i := by
  unfold cnt
  rw [← Finset.sum_fiberwise univ x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2], Finset.sum_const, nsmul_eq_mul]

/-! ### The dual coefficients -/

/-- The digit of an atom in the number of the field of a quadruple. -/
def dig : Fin 4 → ℕ := ![0, 1, 5, 25]

/-- The rows: `x + y ≤ a'` and `κ x + y ≤ κ x' + y'`. -/
def al (κ : ℝ) : Fin 2 → Fin 4 → ℝ := ![![1, 1, 1, 1], ![κ, κ, 1, 1]]
def be (κ : ℝ) : Fin 2 → Fin 4 → ℝ := ![![1, 1, 0, 0], ![0, κ, 0, 1]]

noncomputable def Leaf.om (L : Leaf) (i : Fin 4) : ℝ := ((L.w.get i : ℝ) - 100000000) / 10000000
noncomputable def Leaf.xi (L : Leaf) (ρ : Fin 2) (γ : Fin 4 → Fin 4) : ℝ :=
  (fld ((![L.x1, L.x2] : Fin 2 → ℕ) ρ) (∑ j, dig (γ j)) : ℝ) / 10000000

/-- The dual coefficients of the leaf. -/
noncomputable def Leaf.coef (L : Leaf) : (Fin 5 → Fin 4) → ℝ :=
  dualCoef (al (L.k / 1000)) (be (L.k / 1000)) L.om L.xi (fun _ => 0) 1

theorem Leaf.xi_nonneg (L : Leaf) (ρ : Fin 2) (γ : Fin 4 → Fin 4) : 0 ≤ L.xi ρ γ := by
  unfold xi; positivity

theorem Leaf.xi_symm (L : Leaf) (ρ : Fin 2) (γ : Fin 4 → Fin 4) (σ : Equiv.Perm (Fin 4)) :
    L.xi ρ (γ ∘ σ) = L.xi ρ γ := by
  unfold xi
  simp only [Function.comp]
  rw [Equiv.sum_comp σ fun j => dig (γ j)]

/-- The number of the field of a pattern without the entry `k`. -/
theorem sum_dig_removeNth (x : Fin 5 → Fin 4) (k : Fin 5) :
    ∑ j, dig (k.removeNth x j) = (cnt x 1 + (5 * cnt x 2 + 25 * cnt x 3)) - dig (x k) := by
  have h1 : ∑ j, dig (x j) = cnt x 1 + (5 * cnt x 2 + 25 * cnt x 3) := by
    have := sum_entries x fun i => (dig i : ℝ)
    have h2 : ((∑ j, dig (x j) : ℕ) : ℝ) = ((cnt x 1 + (5 * cnt x 2 + 25 * cnt x 3) : ℕ) : ℝ) := by
      push_cast
      rw [this]
      simp [Fin.sum_univ_four, dig]
      ring
    exact_mod_cast h2
  rw [← h1, Fin.sum_univ_succAbove _ k, Nat.add_sub_cancel_left]
  rfl

theorem allowed_iff (x : Fin 5 → Fin 4) :
    Allowed x ↔ (0 < cnt x 2 + cnt x 3 ∧ 0 < cnt x 0 + cnt x 2) := by
  have h : ∀ i, 0 < cnt x i ↔ ∃ k, x k = i := by
    intro i
    unfold cnt
    rw [Finset.card_pos]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, (mem_filter.1 hk).2⟩, fun ⟨k, hk⟩ => ⟨k, mem_filter.2 ⟨mem_univ _, hk⟩⟩⟩
  have h' : ∀ i j, 0 < cnt x i + cnt x j ↔ ∃ k, x k = i ∨ x k = j := by
    intro i j
    rw [Nat.add_pos_iff_pos_or_pos, h, h, exists_or]
  unfold Allowed
  rw [h', h']
  have : ∀ i : Fin 4, 2 ≤ i ↔ i = 2 ∨ i = 3 := by decide
  simp only [this]

/-- Truncated subtraction. -/
theorem cast_tsub_eq (a b : ℕ) : ((a - b : ℕ) : ℝ) = max 0 ((a : ℝ) - b) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, max_eq_right]; exact sub_nonneg.2 (by exact_mod_cast h)
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_left]; exact sub_nonpos.2 (by exact_mod_cast h)

/-- The integers of the checker are the dual coefficients. -/
theorem Leaf.coef_eq (L : Leaf) (x : Fin 5 → Fin 4) :
    L.coef x = ((L.val (cnt x 0) (cnt x 1) (cnt x 2) (cnt x 3) : ℝ) - 20000000000000) / 4050000000000 := by
  unfold Leaf.coef dualCoef
  have e1 : ∀ (g : Fin 4 → ℝ) (b : Fin 2 → Fin 4 → ℝ),
      ∑ k, (g (x k) + ∑ ρ, b ρ (x k) * L.xi ρ (k.removeNth x)) =
      ∑ i, (cnt x i : ℝ) * (g i + ∑ ρ, b ρ i * ((fld ((![L.x1, L.x2] : Fin 2 → ℕ) ρ)
        ((cnt x 1 + (5 * cnt x 2 + 25 * cnt x 3)) - dig i) : ℝ) / 10000000)) := by
    intro g b
    rw [← sum_entries x fun i => g i + ∑ ρ, b ρ i * ((fld ((![L.x1, L.x2] : Fin 2 → ℕ) ρ)
        ((cnt x 1 + (5 * cnt x 2 + 25 * cnt x 3)) - dig i) : ℝ) / 10000000)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Leaf.xi, sum_dig_removeNth]
  rw [e1 (fun i => 40 / 81 * L.om i) (be (L.k / 1000)), e1 L.om (al (L.k / 1000))]
  simp only [allowed_iff]
  unfold Leaf.val
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Fin.sum_univ_four, Fin.sum_univ_two, al, be, dig, Leaf.om, V4.get,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.sub_zero]
  have hs : (cnt x 0 : ℝ) + cnt x 1 + cnt x 2 + cnt x 3 = 5 := by
    have := sum_entries x fun _ => 1
    simp only [Fin.sum_univ_four, Fin.sum_univ_five, mul_one] at this
    rw [← this]; norm_num
  clear e1
  revert hs
  generalize cnt x 0 = c0
  generalize cnt x 1 = c1
  generalize cnt x 2 = c2
  generalize cnt x 3 = c3
  intro hs
  generalize fld L.x1 (c1 + (5 * c2 + 25 * c3)) = y0
  generalize fld L.x1 (c1 + (5 * c2 + 25 * c3) - 1) = y1
  generalize fld L.x1 (c1 + (5 * c2 + 25 * c3) - 5) = y2
  generalize fld L.x1 (c1 + (5 * c2 + 25 * c3) - 25) = y3
  generalize fld L.x2 (c1 + (5 * c2 + 25 * c3)) = z0
  generalize fld L.x2 (c1 + (5 * c2 + 25 * c3) - 1) = z1
  generalize fld L.x2 (c1 + (5 * c2 + 25 * c3) - 5) = z2
  generalize fld L.x2 (c1 + (5 * c2 + 25 * c3) - 25) = z3
  have hc : (cond (and (Nat.blt 0 (c2 + c3)) (Nat.blt 0 (c0 + c2))) 81 0 : ℕ) =
      if 0 < c2 + c3 ∧ 0 < c0 + c2 then 81 else 0 := by
    have h : ∀ n, Nat.blt 0 n = decide (0 < n) := fun n => by
      rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]
    rw [h, h, ← Bool.decide_and, Bool.cond_decide]
  have hm : ∀ X Y : ℝ, X = Y / 50000000000 → max 0 X = max 0 Y / 50000000000 := by
    rintro X Y rfl
    rcases le_total 0 Y with h | h
    · rw [max_eq_right h, max_eq_right (by positivity)]
    · rw [max_eq_left h, max_eq_left (div_nonpos_of_nonpos_of_nonneg h (by norm_num)), zero_div]
  rw [hc]
  split_ifs with hok
  · rw [hm _ (((550000000000 : ℕ) : ℝ) - ((1000 * (c0 * L.w.a + c1 * L.w.b + (c2 * L.w.c + c3 * L.w.d) +
        (c0 * y0 + c1 * y1 + (c2 * y2 + c3 * y3)) + (c2 * z2 + c3 * z3)) + L.k * (c0 * z0 + c1 * z1) : ℕ) : ℝ))]
    · simp only [Nat.cast_add, Nat.cast_mul, cast_tsub_eq]
      push_cast
      linear_combination (-80 / 81) * hs
    · push_cast
      linear_combination 2 * hs
  · push_cast
    linear_combination (-80 / 81) * hs

/-! ### The bound on the convex hull -/

/-- The vertices of the simplex. -/
def Leaf.verts (L : Leaf) : Set (Fin 4 → ℝ) := {v | ∃ p ∈ L.vs, v = fun i => (p.get i : ℝ) / L.s}

/-- The parts of the test. -/
theorem Leaf.check_iff (L : Leaf) (h : L.check = true) : (0 < L.s ∧ L.small = true) ∧
    (∀ v ∈ L.vs, v.a + v.b + (v.c + v.d) = L.s) ∧
    chk L.vs (21997975000000 * L.s ^ 5) 5
      (tab 5 fun x => L.val (cnt x 0) (cnt x 1) (cnt x 2) (cnt x 3)) = true := by
  have h1 := tabC_eq L.val 5 0 0 0 0
  unfold Leaf.check at h
  rw [h1] at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at h
  obtain ⟨hs, hv, hc⟩ := h
  refine ⟨hs, fun v hv' => Nat.eq_of_beq_eq_true (hv v hv'), ?_⟩
  simp only [Nat.zero_add] at hc
  exact hc

/-- The multipliers `ω` are bounded. -/
theorem Leaf.om_le (L : Leaf) (h : L.check = true) (i : Fin 4) : |L.om i| ≤ 10 := by
  have hw := (L.check_iff h).1.2
  simp only [Leaf.small, Bool.and_eq_true, Nat.ble_eq] at hw
  have h1 : L.w.get i ≤ 200000000 := by
    fin_cases i
    exacts [hw.1.1, hw.1.2, hw.2.1, hw.2.2]
  have h2 : (L.w.get i : ℝ) ≤ 200000000 := by exact_mod_cast h1
  have h3 : (0 : ℝ) ≤ L.w.get i := Nat.cast_nonneg _
  unfold Leaf.om
  rw [abs_le, div_le_iff₀ (by norm_num), le_div_iff₀ (by norm_num)]
  constructor <;> linarith

/-- If the test succeeds, the form is at most `40 / 81 - 1 / 2000` on the convex hull of the vertices. -/
theorem Leaf.form_le (L : Leaf) (h : L.check = true) {u : Fin 4 → ℝ} (hu : u ∈ convexHull ℝ L.verts) :
    formVal L.coef u ≤ 40 / 81 - 1 / 2000 := by
  have hs := (L.check_iff h).1.1
  have hv := (L.check_iff h).2.1
  have hS : (0 : ℝ) < L.s := by exact_mod_cast hs
  refine convexBound L.coef L.verts _ u hu fun v hvv => ?_
  choose p hp hpv using hvv
  have h1 := chk_sound L.vs _ 5 _ (L.check_iff h).2.2 p hp
  have h2 : (∑ x : Fin 5 → Fin 4, (∏ i, ((p i).get (x i) : ℝ)) *
      (L.val (cnt x 0) (cnt x 1) (cnt x 2) (cnt x 3) : ℝ)) ≤ 21997975000000 * (L.s : ℝ) ^ 5 := by
    exact_mod_cast h1.le
  have h3 : ∑ x : Fin 5 → Fin 4, ∏ i, ((p i).get (x i) : ℝ) = (L.s : ℝ) ^ 5 := by
    have := (Finset.prod_univ_sum (fun _ : Fin 5 => (univ : Finset (Fin 4)))
      (fun i j => ((p i).get j : ℝ))).symm
    rw [Fintype.piFinset_univ] at this
    rw [this]
    have h4 : ∀ i, ∑ j, ((p i).get j : ℝ) = L.s := by
      intro i
      rw [← hv (p i) (hp i)]
      simp only [Fin.sum_univ_four, V4.get, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      push_cast; ring
    simp [h4]
  have h5 : ∑ x : Fin 5 → Fin 4, (∏ i, v i (x i)) * L.coef x =
      ((∑ x : Fin 5 → Fin 4, (∏ i, ((p i).get (x i) : ℝ)) *
        (L.val (cnt x 0) (cnt x 1) (cnt x 2) (cnt x 3) : ℝ)) - 20000000000000 * (L.s : ℝ) ^ 5) /
        (4050000000000 * (L.s : ℝ) ^ 5) := by
    rw [← h3, Finset.mul_sum, ← Finset.sum_sub_distrib, h3, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Leaf.coef_eq]
    simp only [hpv, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    field_simp
  rw [h5, div_le_iff₀ (by positivity)]
  linarith only [h2]

end Turan5.Small
