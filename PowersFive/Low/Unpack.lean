import PowersFive.Low.Quint

/-!
# Numbers as packed families of polynomials

`eval pk1 (pack p)` is the number with the coefficients of the polynomials `p ε` as digits; `unp n` is the family with the digits of `n`.
-/

namespace PowersFive.Low

open Finset PowersFive.Dual MvPolynomial Kron Turan5.Checker

/-- The base. -/
abbrev bt : ℕ := 2 ^ (319 + 1)

/-- Box of degrees in `θ, α` and the index of the type. -/
def D1 : Fin 4 → ℕ := ![3, 2, 56, 1]

theorem stride1 : stride D1 = ![1, 3, 6, 336] := by
  funext i; fin_cases i <;> rfl

/-- The point for the packed families. -/
def pk1 : Fin 4 → ℕ := fun i => bt ^ stride D1 i

theorem pk1_zero : pk1 0 = Leaf.pt 0 := by rw [pk1, Leaf.pt, stride1, Leaf.stride2']; rfl
theorem pk1_one : pk1 1 = Leaf.pt 1 := by rw [pk1, Leaf.pt, stride1, Leaf.stride2']; rfl
theorem pk1_two : pk1 2 = bt ^ 6 := by rw [pk1, stride1]; rfl

/-- The families that occur. -/
abbrev Fam := (Fin 4 → ℕ) → MvPolynomial (Fin 4) ℕ

def Deg (p : Fam) : Prop := ∀ ε ∈ fty, DegLe ![2, 1, 0, 0] (p ε)

theorem DegLe.flat {P : MvPolynomial (Fin 4) ℕ} (h : DegLe ![2, 1, 0, 0] P) : Flat P := fun _ hm =>
  ⟨Nat.le_zero.1 ((monomial_le_degreeOf 2 hm).trans (h 2)), Nat.le_zero.1 ((monomial_le_degreeOf 3 hm).trans (h 3))⟩

theorem Deg.flat {p : Fam} (h : Deg p) : ∀ ε ∈ fty, Flat (p ε) := fun ε hε => (h ε hε).flat

theorem eval_flat {P : MvPolynomial (Fin 4) ℕ} (h : Flat P) {x y : Fin 4 → ℕ} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : eval x P = eval y P := by
  rw [eval_eq', eval_eq']
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨e2, e3⟩ := h m hm
  rw [Fin.prod_univ_four, Fin.prod_univ_four, e2, e3, h0, h1]
  simp

theorem eval_pack (x : Fin 4 → ℕ) (p : Fam) : eval x (pack p) = ∑ ε ∈ fty.toFinset, eval x (p ε) * x 2 ^ idx ε := by
  rw [pack_eq, map_sum]
  simp only [map_mul, map_pow, eval_X]

theorem inBox_pack {p : Fam} (h : Deg p) : InBox D1 (pack p) := by
  rw [pack_eq]
  refine DegLe.inBox (d := ![2, 1, 55, 0]) (DegLe.sum fun ε hε => ?_) fun i => by fin_cases i <;> simp [D1]
  have hε := List.mem_toFinset.1 hε
  have h1 : DegLe ![0, 0, 1, 0] (X 2 : MvPolynomial (Fin 4) ℕ) := DegLe.X (by simp)
  have h2 := idx_lt ε hε
  exact ((h ε hε).mul (h1.pow (idx ε))).mono fun i => by fin_cases i <;> simp; omega

/-- Bounds for the coefficients of the packed polynomial. -/
theorem coeff_pack_lt {p : Fam} (h : Deg p) {B : ℕ} (hB : 0 < B) (hp : ∀ ε ∈ fty, ∀ m, (p ε).coeff m < B) (m : Fin 4 →₀ ℕ) : (pack p).coeff m < B := by
  by_cases hm : ∃ ε ∈ fty, idx ε = m 2
  · obtain ⟨ε, hε, he⟩ := hm
    have e : m = m.erase 2 + Finsupp.single 2 (idx ε) := by rw [he, Finsupp.erase_add_single]
    rw [e, coeff_pack h.flat hε (Finsupp.erase_same)]
    exact hp ε hε _
  · have : (pack p).coeff m = 0 := by
      rw [pack_eq, coeff_sum]
      refine sum_eq_zero fun ε hε => ?_
      have hε := List.mem_toFinset.1 hε
      rw [X_pow_eq_monomial, coeff_mul_monomial']
      split_ifs with hle
      · rw [mul_one]
        by_contra hc
        have h1 := (h.flat ε hε _ (mem_support_iff.2 hc)).1
        have h2 := hle 2
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same] at h1 h2
        exact hm ⟨ε, hε, by omega⟩
      · rfl
    omega

/-- The digitwise comparison of packed families. -/
theorem fam_le {p q : Fam} (hp : Deg p) (hq : Deg q) (h1 : ∀ ε ∈ fty, ∀ m, (p ε).coeff m < 2 ^ 319) (h2 : ∀ ε ∈ fty, ∀ m, (q ε).coeff m < 2 ^ 319)
    (h : dle top1 (eval pk1 (pack p)) (eval pk1 (pack q)) = true) {ε : Fin 4 → ℕ} (hε : ε ∈ fty) : ∀ m ∈ (p ε).support, (p ε).coeff m ≤ (q ε).coeff m := by
  have ht : top1 = num (2 ^ (319 + 1)) (fun _ => 2 ^ 319) (size D1) := by
    rw [show size D1 = 336 by decide]
    unfold top1
    have h := Leaf.topk 336 107520 (by norm_num)
    convert h using 1
  have h3 := Nat.eq_of_beq_eq_true h
  rw [ht] at h3
  exact slice_le hp.flat hq.flat (coeff_le' (inBox_pack hp) (inBox_pack hq) (coeff_pack_lt hp (by positivity) h1) (coeff_pack_lt hq (by positivity) h2) h3) hε

/-- Equal numbers come from equal families. -/
theorem fam_eq {p q : Fam} (hp : Deg p) (hq : Deg q) (h1 : ∀ ε ∈ fty, ∀ m, (p ε).coeff m < bt) (h2 : ∀ ε ∈ fty, ∀ m, (q ε).coeff m < bt)
    (h : eval pk1 (pack p) = eval pk1 (pack q)) {ε : Fin 4 → ℕ} (hε : ε ∈ fty) : p ε = q ε :=
  slice_eq hp.flat hq.flat (eq_of_eval (by positivity) (inBox_pack hp) (inBox_pack hq) (coeff_pack_lt hp (by positivity) h1)
    (coeff_pack_lt hq (by positivity) h2) h) hε

theorem num_lt {t : ℕ} (_ : 0 < t) : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ j < n, f j < t) → num t f n < t ^ n := by
  intro n
  induction n with
  | zero => intro f _; simp [num]
  | succ n ih =>
    intro f h
    rw [num_succ, pow_succ']
    exact radix_lt (h 0 (by omega)) (ih _ fun j hj => h _ (by omega))

theorem fam_lt {p : Fam} (hp : Deg p) (h1 : ∀ ε ∈ fty, ∀ m, (p ε).coeff m < bt) : eval pk1 (pack p) < bt ^ 336 := by
  have := num_lt (by positivity) (size D1) _ fun j _ => dig_lt (inBox_pack hp) (B := bt) (by positivity) (coeff_pack_lt hp (by positivity) h1) j
  rw [← eval_kron (inBox_pack hp)] at this
  exact this

/-! ## The digits of a number as a family -/

/-- The polynomial with six given coefficients. -/
noncomputable def six (c : ℕ → ℕ) : MvPolynomial (Fin 4) ℕ := C (c 0) + C (c 1) * X 0 + C (c 2) * X 0 ^ 2 + (C (c 3) + C (c 4) * X 0 + C (c 5) * X 0 ^ 2) * X 1

/-- The family with the digits of `n`. -/
noncomputable def unp (n : ℕ) : Fam := fun ε => six fun j => dg bt n (6 * idx ε + j)

theorem degLe_six (c : ℕ → ℕ) : DegLe ![2, 1, 0, 0] (six c) := by
  have h0 : DegLe ![1, 0, 0, 0] (X 0 : MvPolynomial (Fin 4) ℕ) := DegLe.X (by simp)
  have h1 : DegLe ![0, 1, 0, 0] (X 1 : MvPolynomial (Fin 4) ℕ) := DegLe.X (by simp)
  have h2 : ∀ a b c : ℕ, DegLe ![2, 0, 0, 0] (C a + C b * X 0 + C c * X 0 ^ 2) := fun a b c =>
    ((DegLe.C _ _).add (((DegLe.C 0 b).mul h0).mono fun i => by fin_cases i <;> simp)).add (((DegLe.C 0 c).mul (h0.pow 2)).mono fun i => by fin_cases i <;> simp)
  exact ((h2 _ _ _).mono fun i => by fin_cases i <;> simp).add (((h2 _ _ _).mul h1).mono fun i => by fin_cases i <;> simp)

theorem deg_unp (n : ℕ) : Deg (unp n) := fun _ _ => degLe_six _

theorem eval_six (c : ℕ → ℕ) (x : Fin 4 → ℕ) (h : x 1 = x 0 ^ 3) : eval x (six c) = num (x 0) c 6 := by
  simp only [six, map_add, map_mul, map_pow, eval_C, eval_X, h, num, sum_range_succ, sum_range_zero]
  ring

theorem coeff_six_lt {c : ℕ → ℕ} {B : ℕ} (hB : 0 < B) (h : ∀ j < 6, c j < B) (m : Fin 4 →₀ ℕ) : (six c).coeff m < B := by
  have hb : InBox ![3, 2, 1, 1] (six c) := (degLe_six c).inBox fun i => by fin_cases i <;> simp
  by_cases hm : ∀ i, m i < (![3, 2, 1, 1] : Fin 4 → ℕ) i
  · -- the coefficient is one of the digits
    obtain ⟨t, ht⟩ : ∃ t : ℕ, ∀ j < 6, c j < t ∧ ∀ m, (six c).coeff m < t :=
      ⟨eval (fun _ => 1) (six c) + c 0 + c 1 + c 2 + c 3 + c 4 + c 5 + 1, fun j hj =>
        ⟨by interval_cases j <;> omega, fun m => coeff_lt (by omega) m⟩⟩
    have e : num t (dig ![3, 2, 1, 1] (six c)) 6 = num t c 6 := by
      have h1 := eval_kron hb t
      rw [eval_six c _ (by simp [stride])] at h1
      have h2 : t ^ stride ![3, 2, 1, 1] 0 = t := by simp [stride]
      rw [h2] at h1
      exact h1.symm
    have h3 := num_inj 6 _ _ (fun j hj => dig_lt hb (lt_of_le_of_lt (Nat.zero_le _) (ht 0 (by norm_num)).1) (ht 0 (by norm_num)).2 j) (fun j hj => (ht j hj).1) e
    have h4 := h3 _ (pos_lt hm)
    rw [dig_pos hb hm] at h4
    rw [h4]; exact h _ (pos_lt hm)
  · rw [notMem_support_iff.1 fun h' => hm (hb m h')]; exact hB

theorem sum_idx (G : ℕ → ℕ) : ∑ ε ∈ fty.toFinset, G (idx ε) = ∑ i ∈ range 56, G i := by
  have h : fty.map idx = List.range 56 := by decide +kernel
  rw [List.sum_toFinset _ fty_nodup, ← Function.comp_def, ← List.map_map, h]
  rfl

theorem sum_blocks (F : ℕ → ℕ) : ∀ n, ∑ i ∈ range n, ∑ j ∈ range 6, F (6 * i + j) = ∑ k ∈ range (6 * n), F k := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]

theorem eval_unp (c : ℕ → ℕ) : eval pk1 (pack fun ε => six fun j => c (6 * idx ε + j)) = num bt c 336 := by
  rw [eval_pack]
  have h0 : pk1 0 = bt := by rw [pk1, stride1]; exact pow_one _
  have h1 : pk1 1 = pk1 0 ^ 3 := by rw [h0, pk1, stride1]; simp
  have h2 : ∀ ε, eval pk1 (six fun j => c (6 * idx ε + j)) * pk1 2 ^ idx ε = (fun i => ∑ j ∈ range 6, c (6 * i + j) * bt ^ (6 * i + j)) (idx ε) := fun ε => by
    rw [eval_six _ _ h1, h0, pk1_two, num, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_add, pow_mul]; ring
  rw [sum_congr rfl fun ε _ => h2 ε]
  refine (sum_idx fun i => ∑ j ∈ range 6, c (6 * i + j) * bt ^ (6 * i + j)).trans ?_
  rw [sum_blocks (fun k => c k * bt ^ k)]
  rfl

theorem pack_unp {n : ℕ} (h : n < bt ^ 336) : eval pk1 (pack (unp n)) = n := by
  unfold unp
  rw [eval_unp, num_dg, Nat.mod_eq_of_lt h]

/-- The test for the top bits. -/
theorem unp_lt {n : ℕ} (h : n < bt ^ 336) (hl : Nat.land n top1 = 0) : ∀ ε ∈ fty, ∀ m, (unp n ε).coeff m < 2 ^ 319 := by
  intro ε hε
  have ht : top1 = num (2 ^ (319 + 1)) (fun _ => 2 ^ 319) 336 := by
    unfold top1
    have h := Leaf.topk 336 107520 (by norm_num)
    convert h using 1
  have h1 : n = num (2 ^ (319 + 1)) (dg bt n) 336 := by rw [num_dg, Nat.mod_eq_of_lt h]
  rw [ht, h1] at hl
  have h2 := land_zero 319 336 (dg bt n) (fun j _ => Nat.mod_lt _ (by positivity)) hl
  have h3 := idx_lt ε hε
  exact coeff_six_lt (by positivity) fun j hj => h2 _ (by omega)

/-- The digits that belong to one type. -/
theorem unp_block (n : ℕ) (ε : Fin 4 → ℕ) : Nat.mod (Nat.shiftRight n (Nat.mul 1920 (idx ε))) (Nat.pow 2 1920) = eval Leaf.pt (unp n ε) := by
  have h0 : Leaf.pt 0 = bt := by rw [Leaf.pt, Leaf.stride2']; exact pow_one _
  have h1 : Leaf.pt 1 = Leaf.pt 0 ^ 3 := by rw [h0, Leaf.pt, Leaf.stride2']; simp
  have h2 : Nat.shiftRight n (Nat.mul 1920 (idx ε)) = n / bt ^ (6 * idx ε) := by
    rw [← pow_mul]
    exact (Nat.shiftRight_eq_div_pow n _).trans (by congr 2; rw [Nat.mul_eq]; ring)
  have h3 : ∀ j, dg bt n (6 * idx ε + j) = dg bt (n / bt ^ (6 * idx ε)) j := fun j => by
    rw [dg, dg, Nat.div_div_eq_div_mul, ← pow_add]
  unfold unp
  rw [eval_six _ _ h1, h0, h2]
  simp only [h3]
  have h4 : bt ^ 6 = Nat.pow 2 1920 := (pow_mul 2 (319 + 1) 6).symm.trans (congrArg (fun e => 2 ^ e) (by norm_num : (319 + 1) * 6 = 1920))
  rw [num_dg, h4]
  generalize Nat.pow 2 1920 = x
  rfl

end PowersFive.Low
