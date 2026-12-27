import PowersFive.Low.Loop
import PowersFive.Low.Kron

/-!
# From sums over types of 4-tuples to types of 5-tuples, and the slices of a packed comparison
-/

namespace PowersFive.Low

open Finset PowersFive.Dual MvPolynomial Kron

section
variable {R : Type*} [CommSemiring R]

/-- The sum of `g` over the pairs `(τ, i)` with `succ τ i = ε`, with the number of orders of `τ`. -/
def hat (g : (Fin 4 → ℕ) → Fin 4 → R) (ε : Fin 4 → ℕ) : R := ∑ i, if ε i = 0 then 0 else (mult (pred ε i) : R) * g (pred ε i) i

theorem lift_shift (g : (Fin 4 → ℕ) → Fin 4 → R) (b : (Fin 4 → ℕ) → R) :
    (tys.map fun τ => (mult τ : R) * ∑ i, g τ i * b (succ τ i)).sum = (fty.map fun ε => hat g ε * b ε).sum := by
  have hv : ∀ τ : Fin 4 → ℕ, τ = ![τ 0, τ 1, τ 2, τ 3] := fun τ => by funext j; fin_cases j <;> rfl
  have hg : ∀ ε i, g (pred ε i) i = g ![pred ε i 0, pred ε i 1, pred ε i 2, pred ε i 3] i := fun ε i => congrArg (fun τ => g τ i) (hv _)
  have hb : ∀ τ i, b (succ τ i) = b ![succ τ i 0, succ τ i 1, succ τ i 2, succ τ i 3] := fun τ i => congrArg b (hv _)
  simp only [hat, tys, fty, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.sum_univ_four, hg, hb]
  simp only [pred, succ, mult, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.factorial]
  norm_num
  ring

theorem hat_map {S : Type*} [CommSemiring S] (φ : R →+* S) (g : (Fin 4 → ℕ) → Fin 4 → R) (ε : Fin 4 → ℕ) :
    φ (hat g ε) = hat (fun τ i => φ (g τ i)) ε := by
  unfold hat
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  split_ifs
  · exact map_zero φ
  · rw [map_mul, map_natCast]

end

theorem multE_eq : ∀ ε ∈ fty, ∀ i, ε i ≠ 0 → multE ε * ε i = 5 * mult (pred ε i) := by decide +kernel

/-- `hat` in terms of the multiplicity of `ε`. -/
theorem hat_real (g : (Fin 4 → ℕ) → Fin 4 → ℝ) {ε : Fin 4 → ℕ} (h : ε ∈ fty) : hat g ε = multE ε * ((∑ i, (ε i : ℝ) * g (pred ε i) i) / 5) := by
  unfold hat
  rw [sum_div, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h0
  · simp [h0]
  · have : (multE ε : ℝ) * ε i = 5 * mult (pred ε i) := by exact_mod_cast multE_eq ε h i h0
    linear_combination (-(g (pred ε i) i) / 5) * this

theorem perm_tys : (tyG ++ (tyA ++ (tyN ++ tyU))).Perm tys := by decide +kernel

theorem idx_lt : ∀ ε ∈ fty, idx ε < 56 := by decide +kernel

theorem idx_inj : ∀ ε ∈ fty, ∀ ε' ∈ fty, idx ε = idx ε' → ε = ε' := fun _ h _ _ e => (List.idxOf_inj h).1 e

/-! ## Slices -/

/-- Only the first two variables occur. -/
def Flat (P : MvPolynomial (Fin 4) ℕ) : Prop := ∀ m ∈ P.support, m 2 = 0 ∧ m 3 = 0

/-- The packed family. -/
noncomputable def pack (p : (Fin 4 → ℕ) → MvPolynomial (Fin 4) ℕ) : MvPolynomial (Fin 4) ℕ := (fty.map fun ε => p ε * X 2 ^ idx ε).sum

theorem pack_eq (p : (Fin 4 → ℕ) → MvPolynomial (Fin 4) ℕ) : pack p = ∑ ε ∈ fty.toFinset, p ε * X 2 ^ idx ε := (List.sum_toFinset _ fty_nodup).symm

theorem pack_add (p q : (Fin 4 → ℕ) → MvPolynomial (Fin 4) ℕ) : pack (fun ε => p ε + q ε) = pack p + pack q := by
  simp only [pack_eq, add_mul, sum_add_distrib]

theorem pack_mul (c : MvPolynomial (Fin 4) ℕ) (p : (Fin 4 → ℕ) → MvPolynomial (Fin 4) ℕ) : pack (fun ε => c * p ε) = c * pack p := by
  simp only [pack_eq, mul_sum, mul_assoc]

/-- The coefficients of the packed family are those of its members. -/
theorem coeff_pack {p : (Fin 4 → ℕ) → MvPolynomial (Fin 4) ℕ} (hp : ∀ ε ∈ fty, Flat (p ε)) {ε : Fin 4 → ℕ} (hε : ε ∈ fty) {m : Fin 4 →₀ ℕ} (hm : m 2 = 0) :
    (pack p).coeff (m + Finsupp.single 2 (idx ε)) = (p ε).coeff m := by
  rw [pack_eq, coeff_sum, sum_eq_single_of_mem ε (List.mem_toFinset.2 hε)]
  · rw [X_pow_eq_monomial, coeff_mul_monomial, mul_one]
  · intro ε' hε' hne
    have hε' := List.mem_toFinset.1 hε'
    rw [X_pow_eq_monomial, coeff_mul_monomial']
    split_ifs with hle
    · rw [mul_one]
      by_contra hc
      have h1 := (hp ε' hε' _ (mem_support_iff.2 hc)).1
      have h2 := hle 2
      simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, Finsupp.single_eq_same, hm, zero_add] at h1 h2
      exact hne (idx_inj ε' hε' ε hε (by omega))
    · rfl

theorem slice_le {p q : (Fin 4 → ℕ) → MvPolynomial (Fin 4) ℕ} (hp : ∀ ε ∈ fty, Flat (p ε)) (hq : ∀ ε ∈ fty, Flat (q ε))
    (h : ∀ m ∈ (pack p).support, (pack p).coeff m ≤ (pack q).coeff m) {ε : Fin 4 → ℕ} (hε : ε ∈ fty) : ∀ m ∈ (p ε).support, (p ε).coeff m ≤ (q ε).coeff m := by
  intro m hm
  have h2 := (hp ε hε m hm).1
  rw [← coeff_pack hp hε h2, ← coeff_pack hq hε h2]
  refine h _ (mem_support_iff.2 ?_)
  rw [coeff_pack hp hε h2]
  exact mem_support_iff.1 hm

theorem slice_eq {p q : (Fin 4 → ℕ) → MvPolynomial (Fin 4) ℕ} (hp : ∀ ε ∈ fty, Flat (p ε)) (hq : ∀ ε ∈ fty, Flat (q ε)) (h : pack p = pack q)
    {ε : Fin 4 → ℕ} (hε : ε ∈ fty) : p ε = q ε := by
  ext m
  by_cases h2 : m 2 = 0
  · rw [← coeff_pack hp hε h2, ← coeff_pack hq hε h2, h]
  · rw [notMem_support_iff.1 fun h' => h2 (hp ε hε m h').1, notMem_support_iff.1 fun h' => h2 (hq ε hε m h').1]

end PowersFive.Low
