import Turan5.Kernel.Coef

/-!
# Soundness of the kernel computation (`TestSound`)

`one_bound`: a passed test of one packed form bounds the dual form on the convex hull of the vectors.
`testSound`: the two bounds together are smaller than `80 / 81 * (1 - 1 / 10 ^ 8)`, and `|ω_i| ≤ 100`; `ConvexBound` (Lemma 3.10) is a hypothesis here.
The empty list needs no special treatment: its convex hull is empty.
-/

namespace Turan5

open Finset Checker Kernel

namespace Kernel

theorem mem_vecs (D : ℕ) (l : L) (v : Fin 4 → ℝ) (h : v ∈ vecs D l) : ∃ n ∈ vl l, v = fun j => (n j : ℝ) / D := by
  induction l with
  | nil => exact absurd h (Set.notMem_empty v)
  | cons a b c d l ih =>
    rcases h with h | h
    · refine ⟨![a, b, c, d], List.mem_cons_self, ?_⟩
      rw [h]
      funext j
      fin_cases j <;> rfl
    · obtain ⟨n, hn, e⟩ := ih h
      exact ⟨n, List.mem_cons_of_mem _ hn, e⟩

/-- The bound for one projection. -/
theorem one_bound (hconv : ConvexBound) (R : Rows) (w : Mult) (P B D : ℕ) (l : L) (π : ℕ → ℝ) (ε : ℝ) (hD : 2 ≤ D)
    (hDb : (2 ^ 120 + 2 * 2 ^ 64) * D ^ 5 < 2 ^ 383)
    (hπ : ∀ j, 1 ≤ j → j ≤ 5 → 1 + ε * π j = ((fld P (j - 1) : ℕ) - 100000000000) / 1000000000)
    (hl : sums D l = true) (hF : ∀ x, cfx R w P x ≤ 2 ^ 120) (h5 : le5 B l (rep 5 (cfx R w P)) = true)
    (u : Fin 4 → ℝ) (hu : u ∈ convexHull ℝ (vecs D l)) :
    formVal (dualCoef (rowα R) (rowβ R) (omR w) (xiR w) π ε) u ≤
      ((B : ℝ) / D ^ 5 - 200 * KK * 100000000000) / (405 * KK * 1000000000) := by
  have hK0 : (0 : ℝ) < KK := by norm_num [KK]
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (Nat.zero_lt_two.trans_le hD)
  refine hconv _ _ _ u hu fun v hv => ?_
  choose n hn hvn using fun i => mem_vecs D l (v i) (hv i)
  have hsum := sums_sound D l hl
  have hval := le5_sound B D (2 ^ 120) hD l hsum (cfx R w P) (cfx_sym R w P) hF hDb h5 n hn
  have hp : ∀ x : Fin 5 → Fin 4, ∏ i, v i (x i) = ((∏ i, n i (x i) : ℕ) : ℝ) / D ^ 5 := fun x => by
    rw [Finset.prod_congr rfl fun i _ => congrFun (hvn i) (x i), Finset.prod_div_distrib]
    simp
  have h1 : ∑ x : Fin 5 → Fin 4, ∏ i, v i (x i) = 1 := by
    have : ∑ x : Fin 5 → Fin 4, ∏ i, n i (x i) = D ^ 5 := by
      rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum, Finset.prod_congr rfl fun i _ => hsum _ (hn i)]
      simp
    simp only [hp]
    rw [← Finset.sum_div, ← Nat.cast_sum, this]
    push_cast
    exact div_self (by positivity)
  have hpos : (0 : ℝ) < 405 * KK * 1000000000 := by positivity
  rw [le_div_iff₀ hpos, le_sub_iff_add_le]
  calc (∑ x : Fin 5 → Fin 4, (∏ i, v i (x i)) * dualCoef (rowα R) (rowβ R) (omR w) (xiR w) π ε x) * (405 * KK * 1000000000) +
        200 * KK * 100000000000
      = ∑ x : Fin 5 → Fin 4, (∏ i, v i (x i)) *
          (405 * (KK : ℝ) * 1000000000 * dualCoef (rowα R) (rowβ R) (omR w) (xiR w) π ε x + 200 * (KK : ℝ) * 100000000000) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul]
        rw [Finset.sum_mul]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => by ring) rfl
    _ ≤ ∑ x : Fin 5 → Fin 4, (∏ i, v i (x i)) * (cfx R w P x : ℕ) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (coef_ge R w P π ε hπ x) (by rw [hp]; positivity)
    _ = ((val 5 (cfx R w P) n : ℕ) : ℝ) / D ^ 5 := by
        unfold val
        rw [Nat.cast_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ => by rw [hp, Nat.cast_mul]; ring
    _ ≤ (B : ℝ) / D ^ 5 := by gcongr

/-- The test `okMult` gives `|ω_i| ≤ 100`. -/
theorem omR_abs (w : Mult) (h : okMult w = true) (i : Fin 4) : |omR w i| ≤ 100 := by
  unfold okMult at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
  have hw : ![w.w0, w.w1, w.w2, w.w3] i ≤ 200000000000 := by
    fin_cases i
    exacts [Nat.le_of_ble_eq_true h0, Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3]
  have hw' : ((![w.w0, w.w1, w.w2, w.w3] i : ℕ) : ℝ) ≤ 200000000000 := by exact_mod_cast hw
  have hn : (0 : ℝ) ≤ ((![w.w0, w.w1, w.w2, w.w3] i : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold omR
  rw [abs_le]
  constructor <;> linarith

end Kernel

set_option exponentiation.threshold 400 in
/-- Soundness of the test, for `pats`. -/
theorem testSound (hconv : ConvexBound) : TestSound := by
  intro R d l₀ l₁ ht hok
  -- the parts of the test
  unfold test at ht
  rw [forceL_eq, forceL_eq] at ht
  have cond_t : ∀ a b : Bool, cond a b false = true → a = true ∧ b = true := by decide
  obtain ⟨hs0, ht⟩ := cond_t _ _ ht
  obtain ⟨hs1, ht⟩ := cond_t _ _ ht
  obtain ⟨hF0, ht⟩ := form_sound pats chk_pats R d.w0 d.P0 _ ht
  obtain ⟨h50, ht⟩ := cond_t _ _ ht
  obtain ⟨hF1, h51⟩ := form_sound pats chk_pats R d.w1 d.P1 _ ht
  -- the conditions on the data
  unfold okData at hok
  simp only [Bool.and_eq_true, beq_iff] at hok
  obtain ⟨⟨hm0, hm1⟩, ⟨c0, c1, c2, c3, c4⟩, hB⟩ := hok
  have hP : ∀ j, 1 ≤ j → j ≤ 5 → fld d.P0 (j - 1) + fld d.P1 (j - 1) = 202000000000 := fun j h1 h2 => by
    interval_cases j
    exacts [c0, c1, c2, c3, c4]
  have hB' : d.B0 * 1024 ^ 5 + d.B1 < 400 * (KK * 100999999990) * (1024 * KK) ^ 5 := Nat.le_of_ble_eq_true hB
  refine ⟨![omR d.w0, omR d.w1], ![xiR d.w0, xiR d.w1], fun j => ((fld d.P0 (j - 1) : ℕ) - 101000000000) / 1000000000,
    fun s i => ?_, fun s ρ γ => ?_, fun s ρ γ σ => ?_, fun u₀ hu₀ u₁ hu₁ => ?_⟩
  · fin_cases s
    exacts [omR_abs _ hm0 i, omR_abs _ hm1 i]
  · fin_cases s <;> exact xiR_nonneg _ ρ γ
  · fin_cases s <;> exact xiR_perm _ ρ γ σ
  have b0 := one_bound hconv R d.w0 d.P0 d.B0 KK l₀ (fun j => ((fld d.P0 (j - 1) : ℕ) - 101000000000) / 1000000000) 1
    (by norm_num [KK]) (by norm_num [KK]) (fun j _ _ => by ring) hs0 hF0 h50 u₀ hu₀
  have b1 := one_bound hconv R d.w1 d.P1 d.B1 (1024 * KK) l₁ (fun j => ((fld d.P0 (j - 1) : ℕ) - 101000000000) / 1000000000) (-1)
    (by norm_num [KK]) (by norm_num [KK]) (fun j h1 h2 => by
      have : ((fld d.P0 (j - 1) : ℕ) : ℝ) + (fld d.P1 (j - 1) : ℕ) = 202000000000 := by exact_mod_cast hP j h1 h2
      linear_combination (-1 / 1000000000) * this) hs1 hF1 h51 u₁ hu₁
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize formVal _ u₀ = X at b0 ⊢
  generalize formVal _ u₁ = Y at b1 ⊢
  refine lt_of_le_of_lt (add_le_add b0 b1) ?_
  have hK0 : (0 : ℝ) < KK := by norm_num [KK]
  have hBR : (d.B0 : ℝ) * 1024 ^ 5 + d.B1 < 400 * (KK * 100999999990) * (1024 * KK) ^ 5 := by exact_mod_cast hB'
  have h2 : (d.B0 : ℝ) / KK ^ 5 + d.B1 / ((1024 * KK : ℕ) : ℝ) ^ 5 < 400 * (KK * 100999999990) := by
    have e : (d.B0 : ℝ) / KK ^ 5 + d.B1 / ((1024 * KK : ℕ) : ℝ) ^ 5 = (d.B0 * 1024 ^ 5 + d.B1) / (1024 * KK) ^ 5 := by
      push_cast; field_simp
    rw [e, div_lt_iff₀ (by positivity)]
    exact hBR
  have hpos : (0 : ℝ) < 405 * KK * 1000000000 := by positivity
  rw [← add_div, div_lt_iff₀ hpos]
  linarith

end Turan5
