import PowersFive.Dual

/-!
# Certificates with one inequality for each edge type (E-form)

The multipliers `z` for `c i ≤ u i` in part Dual are taken from one number `s ε ≥ 0` for each edge type `ε`. Then the final inequality is one form of degree
five in the weights `u` of the atoms, `Σ_ε multE ε * u ^ ε * (slack of ε) ≥ σ`, over all 56 types of 5-tuples; the slack `ED.sl` is linear in the
multipliers, and nothing else has to be expanded.

**What a consumer supplies, at one point `(p, a, X, Z)`:** an `ED` (multipliers, linear bounds `V`, `P` for the powers) with
* `ED.OK`: signs, the bound `K`, the bounds `V` and `P` for the powers on the polytope `Point`, in units of `g` (`g = 1` or `g = a ^ (p - 1)`), one more half
  plane `kc x + y ≤ hc` (take `kc = k`, `hc = k X + Z` if there is none), and `cf ε ≤ 5 s ε` for the edge types;
* a target `T` with `T g ≤ L(p)`;
* the linear forms `ls`, `lc` with `ls · u = k X + Z` and `lc · u = hc`;
* the final inequality `σ ≤ Σ_ε multE ε * u ^ ε * (sl ε / 5)`.

**What comes out:** `ED.OK.certS` (type S, `γ = 0`, `σ > 0`) and `ED.OK.certE` (type E, `σ = 0`, gain `γ > 0`). Nothing is assumed about `p` except `1 ≤ p`.
-/

namespace PowersFive.Low

open Finset Powers PowersFive.Dual

/-- All 56 types of 5-tuples. -/
def fty : List (Fin 4 → ℕ) :=
  [![0, 0, 0, 5], ![0, 0, 1, 4], ![0, 0, 2, 3], ![0, 0, 3, 2], ![0, 0, 4, 1], ![0, 0, 5, 0], ![0, 1, 0, 4], ![0, 1, 1, 3], ![0, 1, 2, 2], ![0, 1, 3, 1],
    ![0, 1, 4, 0], ![0, 2, 0, 3], ![0, 2, 1, 2], ![0, 2, 2, 1], ![0, 2, 3, 0], ![0, 3, 0, 2], ![0, 3, 1, 1], ![0, 3, 2, 0], ![0, 4, 0, 1],
    ![0, 4, 1, 0], ![0, 5, 0, 0], ![1, 0, 0, 4], ![1, 0, 1, 3], ![1, 0, 2, 2], ![1, 0, 3, 1], ![1, 0, 4, 0], ![1, 1, 0, 3], ![1, 1, 1, 2], ![1, 1, 2, 1],
    ![1, 1, 3, 0], ![1, 2, 0, 2], ![1, 2, 1, 1], ![1, 2, 2, 0], ![1, 3, 0, 1], ![1, 3, 1, 0], ![1, 4, 0, 0], ![2, 0, 0, 3], ![2, 0, 1, 2], ![2, 0, 2, 1],
    ![2, 0, 3, 0], ![2, 1, 0, 2], ![2, 1, 1, 1], ![2, 1, 2, 0], ![2, 2, 0, 1], ![2, 2, 1, 0], ![2, 3, 0, 0], ![3, 0, 0, 2], ![3, 0, 1, 1], ![3, 0, 2, 0],
    ![3, 1, 0, 1], ![3, 1, 1, 0], ![3, 2, 0, 0], ![4, 0, 0, 1], ![4, 0, 1, 0], ![4, 1, 0, 0], ![5, 0, 0, 0]]

/-- Occurs as an edge: neither inside `A` nor inside `N(S)`. -/
def occ (ε : Fin 4 → ℕ) : Prop := ¬ inA ε ∧ ¬ inN ε

instance : DecidablePred occ := fun ε => inferInstanceAs (Decidable (¬ inA ε ∧ ¬ inN ε))

/-- The number of orders of a type of 5-tuples. -/
def multE (ε : Fin 4 → ℕ) : ℕ := 120 / ((ε 0).factorial * (ε 1).factorial * (ε 2).factorial * (ε 3).factorial)

theorem etys_eq : etys = fty.filter fun ε => occ ε := by decide +kernel

theorem occ_of_mem {ε : Fin 4 → ℕ} (h : ε ∈ etys) : occ ε := by
  rw [etys_eq, List.mem_filter] at h
  simpa using h.2

theorem mem_fty_of_mem {ε : Fin 4 → ℕ} (h : ε ∈ etys) : ε ∈ fty := by
  rw [etys_eq, List.mem_filter] at h
  exact h.1

/-- One more entry in the atom `i`. -/
def succ (τ : Fin 4 → ℕ) (i : Fin 4) : Fin 4 → ℕ := fun j => if j = i then τ j + 1 else τ j

theorem succ_pred {ε : Fin 4 → ℕ} {i : Fin 4} (h : ε i ≠ 0) : succ (pred ε i) i = ε := by
  funext j; unfold succ pred; split_ifs with h1
  · subst h1; omega
  · rfl

/-- The sum over the types of 4-tuples with one more entry is a sum over the types of 5-tuples. -/
theorem lift (u : Fin 4 → ℝ) (g : (Fin 4 → ℕ) → Fin 4 → ℝ) :
    (tys.map fun τ => (mult τ : ℝ) * (∏ i, u i ^ τ i) * ∑ i, g τ i * u i).sum =
      (fty.map fun ε => (multE ε : ℝ) * (∏ i, u i ^ ε i) * ((∑ i, (ε i : ℝ) * g (pred ε i) i) / 5)).sum := by
  have hg : ∀ τ i, g τ i = g ![τ 0, τ 1, τ 2, τ 3] i := fun τ i => by
    congr 1; funext j; fin_cases j <;> rfl
  have hp : ∀ ε i, g (pred ε i) i = g ![pred ε i 0, pred ε i 1, pred ε i 2, pred ε i 3] i := fun ε i => hg _ i
  simp only [tys, fty, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.prod_univ_four, Fin.sum_univ_four, hp]
  simp only [pred, mult, multE, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.factorial]
  norm_num
  ring

/-- The sum of all weights of 5-tuples. -/
theorem sum_fty (v : Fin 4 → ℝ) : (fty.map fun ε => (multE ε : ℝ) * ∏ i, v i ^ ε i).sum = (∑ i, v i) ^ 5 := by
  simp only [fty, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.prod_univ_four, Fin.sum_univ_four, multE, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Nat.factorial]
  norm_num
  ring

theorem sum_tys (v : Fin 4 → ℝ) : (tys.map fun ε => (mult ε : ℝ) * ∏ i, v i ^ ε i).sum = (∑ i, v i) ^ 4 := by
  simp only [tys, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.prod_univ_four, Fin.sum_univ_four, mult, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Nat.factorial]
  norm_num
  ring

theorem sum_eq_five : ∀ ε ∈ fty, ∑ i, ε i = 5 := by decide +kernel

/-! ## The E-form -/

/-- `1` for the atoms in `A`. -/
def onA (i : Fin 4) : ℝ := if i = 0 ∨ i = 1 then 1 else 0

/-- The coefficients of the gain: `γ` for the types in `A` and the atoms outside of `A`. -/
def gm (γ : ℝ) (τ : Fin 4 → ℕ) (i : Fin 4) : ℝ := if inA τ ∧ (i = 2 ∨ i = 3) then γ else 0

/-- The multipliers. `V τ i` is the coefficient of `c i` in a linear bound for `coef τ * s ^ p`, and `P τ` a bound for `p * s ^ (p - 1)`. -/
structure ED (N : ℕ) where
  w : ℝ
  mu : Fin 4 → ℝ
  nu : Fin N → ℝ
  om : Fin N → Fin 4 → ℝ
  x : (Fin 4 → ℕ) → ℝ
  wc : (Fin 4 → ℕ) → ℝ
  y : (Fin 4 → ℕ) → ℝ
  V : (Fin 4 → ℕ) → Fin 4 → ℝ
  P : (Fin 4 → ℕ) → ℝ
  s : (Fin 4 → ℕ) → ℝ

namespace ED

variable {N : ℕ}

/-- `Σ_k nu_k Π_i om_k i ^ ε i`. -/
noncomputable def W (E : ED N) (ε : Fin 4 → ℕ) : ℝ := ∑ k, E.nu k * ∏ i, E.om k i ^ ε i

/-- Five times the coefficient of an edge of type `ε`. -/
noncomputable def cf (E : ED N) (γ k kc : ℝ) (ε : Fin 4 → ℕ) : ℝ :=
  ∑ i, (ε i : ℝ) * (E.V (pred ε i) i + E.P (pred ε i) * E.mu i - E.x (pred ε i) - E.wc (pred ε i) * side kc i - E.y (pred ε i) * side k i -
    gm γ (pred ε i) i) - 5 * E.W ε

/-- Five times the coefficient from the right sides of the constraints. -/
noncomputable def rw' (E : ED N) (γ : ℝ) (ls lc : Fin 4 → ℝ) (ε : Fin 4 → ℕ) : ℝ :=
  ∑ i, (ε i : ℝ) * (E.x (pred ε i) * onA i + E.wc (pred ε i) * lc i + E.y (pred ε i) * ls i + gm γ (pred ε i) i)

/-- Five times the slack of `ε`. -/
noncomputable def sl (E : ED N) (γ T p : ℝ) (ls lc : Fin 4 → ℝ) (ε : Fin 4 → ℕ) : ℝ :=
  5 * (T * E.w) + T * (4 + p) * ∑ i, (ε i : ℝ) * E.mu i - E.rw' γ ls lc ε - 5 * (40 / 81 * E.W ε) - 5 * (if occ ε then E.s ε else 0)

end ED

theorem prod_pred (v : Fin 4 → ℝ) (ε : Fin 4 → ℕ) (i : Fin 4) : (ε i : ℝ) * ((∏ j, v j ^ pred ε i j) * v i) = ε i * ∏ j, v j ^ ε j := by
  by_cases h : ε i = 0
  · simp [h]
  · congr 1
    rw [← mul_prod_erase univ (fun j => v j ^ ε j) (mem_univ i), ← mul_prod_erase univ (fun j => v j ^ pred ε i j) (mem_univ i)]
    have h1 : ∏ j ∈ univ.erase i, v j ^ pred ε i j = ∏ j ∈ univ.erase i, v j ^ ε j :=
      prod_congr rfl fun j hj => by unfold pred; rw [ite_eq_right (ne_of_mem_erase hj)]
    have h2 : v i ^ ε i = v i ^ pred ε i i * v i := by
      unfold pred; rw [ite_eq_left rfl, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]
    rw [h1, h2]; ring

variable {N : ℕ}

theorem W_pred (E : ED N) (ε : Fin 4 → ℕ) (i : Fin 4) :
    (ε i : ℝ) * ∑ k, E.nu k * (∏ j, E.om k j ^ pred ε i j) * E.om k i = ε i * E.W ε := by
  unfold ED.W
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have := prod_pred (E.om k) ε i
  linear_combination E.nu k * this

theorem fty_nodup : fty.Nodup := by decide +kernel

theorem sum_fin (f : (Fin 4 → ℕ) → ℝ) : (fty.map f).sum = ∑ ε ∈ fty.toFinset, f ε := (List.sum_toFinset f fty_nodup).symm

theorem sum_occ {E : ED N} {ε : Fin 4 → ℕ} (h : ε ∈ fty) :
    ∑ i, (ε i : ℝ) * (if occ (succ (pred ε i) i) then E.s (succ (pred ε i) i) else 0) = 5 * (if occ ε then E.s ε else 0) := by
  have h1 : ∀ i, (ε i : ℝ) * (if occ (succ (pred ε i) i) then E.s (succ (pred ε i) i) else 0) = ε i * (if occ ε then E.s ε else 0) := fun i => by
    by_cases h0 : ε i = 0
    · simp [h0]
    · rw [succ_pred h0]
  rw [sum_congr rfl fun i _ => h1 i, ← sum_mul]
  congr 1
  exact_mod_cast sum_eq_five ε h

/-- The final inequality: the difference of the two sides of (D) in terms of the slacks of the 5-types. -/
theorem final (E : ED N) {u ls lc : Fin 4 → ℝ} (hu : ∑ i, u i = 1) (γ T p : ℝ) :
    T * (E.w + (4 + p) * ∑ i, E.mu i * u i) -
      ((tys.map fun τ => (mult τ : ℝ) * (∏ i, u i ^ τ i) * (E.x τ * (∑ i, onA i * u i) + E.wc τ * (∑ i, lc i * u i) + E.y τ * (∑ i, ls i * u i) +
        ∑ i, gm γ τ i * u i + ∑ i, (if occ (succ τ i) then E.s (succ τ i) else 0) * u i)).sum + 40 / 81 * ∑ k, E.nu k * (∑ i, E.om k i * u i) ^ 5) =
      (fty.map fun ε => (multE ε : ℝ) * (∏ i, u i ^ ε i) * (E.sl γ T p ls lc ε / 5)).sum := by
  have e1 : (1 : ℝ) = ∑ ε ∈ fty.toFinset, (multE ε : ℝ) * ∏ i, u i ^ ε i := by rw [← sum_fin, sum_fty, hu, one_pow]
  have e2 : ∑ i, E.mu i * u i = ∑ ε ∈ fty.toFinset, (multE ε : ℝ) * (∏ i, u i ^ ε i) * ((∑ i, (ε i : ℝ) * E.mu i) / 5) := by
    rw [← sum_fin, ← lift u fun _ i => E.mu i, List.sum_map_mul_right, sum_tys, hu, one_pow, one_mul]
  have e3 : ∑ k, E.nu k * (∑ i, E.om k i * u i) ^ 5 = ∑ ε ∈ fty.toFinset, (multE ε : ℝ) * (∏ i, u i ^ ε i) * E.W ε := by
    have : ∀ k, (∑ i, E.om k i * u i) ^ 5 = ∑ ε ∈ fty.toFinset, (multE ε : ℝ) * ∏ i, (E.om k i * u i) ^ ε i := fun k => by rw [← sum_fin, sum_fty]
    simp only [this, ED.W, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun ε _ => sum_congr rfl fun k _ => ?_
    simp only [mul_pow, prod_mul_distrib]
    ring
  have e4 : (tys.map fun τ => (mult τ : ℝ) * (∏ i, u i ^ τ i) * (E.x τ * (∑ i, onA i * u i) + E.wc τ * (∑ i, lc i * u i) + E.y τ * (∑ i, ls i * u i) +
        ∑ i, gm γ τ i * u i + ∑ i, (if occ (succ τ i) then E.s (succ τ i) else 0) * u i)).sum =
      ∑ ε ∈ fty.toFinset, (multE ε : ℝ) * (∏ i, u i ^ ε i) * ((E.rw' γ ls lc ε + 5 * (if occ ε then E.s ε else 0)) / 5) := by
    rw [← sum_fin]
    have h1 : ∀ τ, E.x τ * (∑ i, onA i * u i) + E.wc τ * (∑ i, lc i * u i) + E.y τ * (∑ i, ls i * u i) +
        ∑ i, gm γ τ i * u i + ∑ i, (if occ (succ τ i) then E.s (succ τ i) else 0) * u i =
        ∑ i, (E.x τ * onA i + E.wc τ * lc i + E.y τ * ls i + gm γ τ i + (if occ (succ τ i) then E.s (succ τ i) else 0)) * u i := fun τ => by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    simp only [h1]
    rw [lift u fun τ i => E.x τ * onA i + E.wc τ * lc i + E.y τ * ls i + gm γ τ i + (if occ (succ τ i) then E.s (succ τ i) else 0)]
    congr 1
    refine List.map_congr_left fun ε hε => ?_
    rw [← sum_occ hε, ED.rw', ← sum_add_distrib]
    congr 2
    exact sum_congr rfl fun i _ => by ring
  have e5 : T * E.w = ∑ ε ∈ fty.toFinset, (multE ε : ℝ) * (∏ i, u i ^ ε i) * (T * E.w) := by rw [← sum_mul, ← e1, one_mul]
  rw [e4, e3, sum_fin, mul_add, e5, e2, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun ε _ => ?_
  unfold ED.sl
  ring

/-- What has to be checked at one point. `kc x + y ≤ hc` is one more half plane, `g` the unit for the powers, `γ` the gain. -/
structure ED.OK (E : ED N) (K g γ p a k X Z : ℝ) (H : List (ℝ × ℝ)) (kc hc : ℝ) : Prop where
  w : 0 ≤ E.w
  w_le : E.w ≤ K
  mu : ∀ i, 0 ≤ E.mu i
  mu_le : ∀ i, E.mu i ≤ K
  nu : ∀ k, 0 ≤ E.nu k
  om : ∀ k i, 0 ≤ E.om k i
  x : ∀ τ ∈ tys, 0 ≤ E.x τ
  wc : ∀ τ ∈ tys, 0 ≤ E.wc τ
  y : ∀ τ ∈ tys, 0 ≤ E.y τ
  s : ∀ ε, 0 ≤ E.s ε
  cap : ∀ τ ∈ tys, ∀ c, Point a k X Z H τ c → kc * (c 0 + c 1) + c 2 + c 3 ≤ hc
  V : ∀ τ ∈ tys, ∀ c, Point a k X Z H τ c → (E.w + ∑ i, E.mu i * τ i) * (∑ i, c i) ^ p ≤ g * ∑ i, E.V τ i * c i
  P : ∀ τ ∈ tys, ∀ c, Point a k X Z H τ c → p * (∑ i, c i) ^ (p - 1) ≤ g * E.P τ
  cf : ∀ ε ∈ fty, occ ε → E.cf γ k kc ε ≤ 5 * E.s ε

/-- The E-form gives valid multipliers; the two sides of (D) differ by the form of the slacks. -/
theorem ED.OK.valid {E : ED N} {K g γ p a k X Z kc hc : ℝ} {H : List (ℝ × ℝ)} (h : E.OK K g γ p a k X Z H kc hc) (hg : 0 < g)
    (hX : 0 ≤ X) (hXa : X ≤ a) (hZ : 0 ≤ Z) (hZb : Z ≤ 1 - a) {ls lc : Fin 4 → ℝ}
    (hls : ∑ i, ls i * atoms a X Z i = k * X + Z) (hlc : ∑ i, lc i * atoms a X Z i = hc) (T : ℝ) :
    ∃ D : Mult N, D.Bdd K ∧ Valid D g p a k X Z H γ ∧ D.den p a X Z = E.w + (4 + p) * ∑ i, E.mu i * atoms a X Z i ∧
      T * D.den p a X Z - D.rhs a X Z = (fty.map fun ε => (multE ε : ℝ) * (∏ i, atoms a X Z i ^ ε i) * (E.sl γ T p ls lc ε / 5)).sum := by
  have hu0 := atoms_nonneg hX hXa hZ hZb
  have hu : ∑ i, atoms a X Z i = 1 := by rw [Fin.sum_univ_four]; simp [atoms]
  have hA : ∑ i, onA i * atoms a X Z i = a := by rw [Fin.sum_univ_four]; simp [atoms, onA]
  let z : (Fin 4 → ℕ) → Fin 4 → ℝ := fun τ i => if occ (succ τ i) then E.s (succ τ i) else 0
  have hz : ∀ τ i, 0 ≤ z τ i := fun τ i => by simp only [z]; split_ifs; exacts [h.s _, le_rfl]
  let ex : (Fin 4 → ℕ) → Fin 4 → ℝ := fun τ i => E.V τ i + E.P τ * E.mu i - E.x τ - E.wc τ * side kc i - E.y τ * side k i - gm γ τ i
  let om' : (Fin 4 → ℕ) → Fin 4 → ℝ := fun τ i => ∑ k, E.nu k * (∏ j, E.om k j ^ τ j) * E.om k i
  let D : Mult N := ⟨E.w, E.mu, E.nu, E.om, fun τ i => z τ i - ex τ i + om' τ i,
    fun τ => E.x τ * a + E.wc τ * hc + E.y τ * (k * X + Z) + ∑ i, gm γ τ i * atoms a X Z i + ∑ i, z τ i * atoms a X Z i⟩
  have hB : D.Bdd K := ⟨by rw [abs_of_nonneg h.w]; exact h.w_le, fun i => by rw [abs_of_nonneg (h.mu i)]; exact h.mu_le i⟩
  have hden : D.den p a X Z = E.w + (4 + p) * ∑ i, E.mu i * atoms a X Z i := rfl
  refine ⟨D, hB, ⟨h.nu, h.om, ?_, ?_⟩, hden, ?_⟩
  · intro ε hε
    have h1 := h.cf ε (mem_fty_of_mem hε) (occ_of_mem hε)
    have h2 := sum_occ (E := E) (mem_fty_of_mem hε)
    rw [ite_eq_left (occ_of_mem hε)] at h2
    have h3 : ∑ i, (ε i : ℝ) * om' (pred ε i) i = 5 * E.W ε := by
      rw [sum_congr rfl fun i _ => W_pred E ε i, ← sum_mul]
      congr 1
      exact_mod_cast sum_eq_five ε (mem_fty_of_mem hε)
    have h4 : ∑ i, (ε i : ℝ) * D.Lam (pred ε i) i = 5 * E.s ε - E.cf γ k kc ε := by
      rw [← h2, ED.cf, ← h3, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by simp only [D, z, ex]; ring
    rw [h4]; linarith
  · intro τ hτ c hc
    have h1 := h.V τ hτ c hc
    have h2 := h.P τ hτ c hc
    have h3 := h.cap τ hτ c hc
    have hc0 := hc.nonneg
    have h4 : 0 ≤ ∑ i, E.mu i * c i := sum_nonneg fun i _ => mul_nonneg (h.mu i) (hc0 i)
    have h5 : ((E.w + ∑ i, E.mu i * τ i) * (∑ i, c i) ^ p + p * (∑ i, c i) ^ (p - 1) * ∑ i, E.mu i * c i) / g ≤
        ∑ i, E.V τ i * c i + E.P τ * ∑ i, E.mu i * c i := by
      rw [div_le_iff₀ hg]
      have := mul_le_mul_of_nonneg_right h2 h4
      linarith
    have h6 : ∑ i, z τ i * c i ≤ ∑ i, z τ i * atoms a X Z i := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc.le i) (hz τ i)
    have hgm : ∑ i, gm γ τ i * atoms a X Z i - ∑ i, gm γ τ i * c i = gain γ a τ c := by
      by_cases hA' : inA τ
      · simp [gm, gain, hA', Fin.sum_univ_four, atoms]; ring
      · simp [gm, gain, hA']
    have h7 : D.val g p τ c = ((E.w + ∑ i, E.mu i * τ i) * (∑ i, c i) ^ p + p * (∑ i, c i) ^ (p - 1) * ∑ i, E.mu i * c i) / g +
        ∑ i, (z τ i - ex τ i) * c i := by
      rw [Mult.val, Mult.coef]
      congr 1
      exact sum_congr rfl fun i _ => by simp only [Mult.lin, D, om']; ring
    have h8 : ∑ i, (z τ i - ex τ i) * c i = ∑ i, z τ i * c i - ∑ i, E.V τ i * c i - E.P τ * ∑ i, E.mu i * c i + E.x τ * ∑ i, c i +
        E.wc τ * (kc * (c 0 + c 1) + c 2 + c 3) + E.y τ * (k * (c 0 + c 1) + c 2 + c 3) + ∑ i, gm γ τ i * c i := by
      simp only [Fin.sum_univ_four, ex, side]
      norm_num
      ring
    have h9 := mul_le_mul_of_nonneg_left hc.sum (h.x τ hτ)
    have h10 := mul_le_mul_of_nonneg_left h3 (h.wc τ hτ)
    have h11 := mul_le_mul_of_nonneg_left hc.sel (h.y τ hτ)
    rw [h7, h8, ← hgm]
    simp only [D]
    linarith
  · have := final E hu (ls := ls) (lc := lc) γ T p
    rw [hA, hls, hlc] at this
    rw [hden, ← this]
    rfl

/-- The E-form gives a certificate of type S. -/
theorem ED.OK.certS' {E : ED N} {K g p a k X Z kc hc : ℝ} {H : List (ℝ × ℝ)} (h : E.OK K g 0 p a k X Z H kc hc) {T σ : ℝ} (hg : 1 / 32 ≤ g)
    (hp : 1 ≤ p) (hT : T * g ≤ 24 * lam 5 p) (hX : 0 ≤ X) (hXa : X ≤ a) (hZ : 0 ≤ Z) (hZb : Z ≤ 1 - a) {ls lc : Fin 4 → ℝ}
    (hls : ∑ i, ls i * atoms a X Z i = k * X + Z) (hlc : ∑ i, lc i * atoms a X Z i = hc)
    (hfin : σ ≤ (fty.map fun ε => (multE ε : ℝ) * (∏ i, atoms a X Z i ^ ε i) * (E.sl 0 T p ls lc ε / 5)).sum) : CertS K σ p a k X Z H := by
  obtain ⟨D, hB, hV, hden, hD⟩ := h.valid (by linarith) hX hXa hZ hZb hls hlc T
  refine ⟨N, D, g, T, hg, hT, hB, hV, ?_, by linarith⟩
  rw [hden]
  exact add_nonneg h.w (mul_nonneg (by linarith) (sum_nonneg fun i _ => mul_nonneg (h.mu i) (atoms_nonneg hX hXa hZ hZb i)))

/-- The same as one of the two types. -/
theorem ED.OK.certS {E : ED N} {K g p a k X Z kc hc : ℝ} {H : List (ℝ × ℝ)} (h : E.OK K g 0 p a k X Z H kc hc) {T σ δ γ : ℝ} (hg : 1 / 32 ≤ g)
    (hp : 1 ≤ p) (hT : T * g ≤ 24 * lam 5 p) (hX : 0 ≤ X) (hXa : X ≤ a) (hZ : 0 ≤ Z) (hZb : Z ≤ 1 - a) {ls lc : Fin 4 → ℝ}
    (hls : ∑ i, ls i * atoms a X Z i = k * X + Z) (hlc : ∑ i, lc i * atoms a X Z i = hc)
    (hfin : σ ≤ (fty.map fun ε => (multE ε : ℝ) * (∏ i, atoms a X Z i ^ ε i) * (E.sl 0 T p ls lc ε / 5)).sum) : Cert K σ δ γ p a k X Z H :=
  Or.inl (h.certS' hg hp hT hX hXa hZ hZb hls hlc hfin)

/-- The E-form gives a certificate of type E. -/
theorem ED.OK.certE {E : ED N} {K g γ p a k X Z kc hc : ℝ} {H : List (ℝ × ℝ)} (h : E.OK K g γ p a k X Z H kc hc) {T σ δ : ℝ} (hg : 1 / 32 ≤ g)
    (hp : 1 ≤ p) (hT : T * g ≤ 24 * lam 5 p) (hX : 0 ≤ X) (hXa : X ≤ a) (hZ : 0 ≤ Z) (hZb : Z ≤ 1 - a) (hδ : δ ≤ E.w) {ls lc : Fin 4 → ℝ}
    (hls : ∑ i, ls i * atoms a X Z i = k * X + Z) (hlc : ∑ i, lc i * atoms a X Z i = hc)
    (hfin : 0 ≤ (fty.map fun ε => (multE ε : ℝ) * (∏ i, atoms a X Z i ^ ε i) * (E.sl γ T p ls lc ε / 5)).sum) : Cert K σ δ γ p a k X Z H := by
  obtain ⟨D, hB, hV, hden, hD⟩ := h.valid (by linarith) hX hXa hZ hZb hls hlc T
  refine Or.inr ⟨N, D, g, T, hg, hT, hB, hV, ?_, by linarith⟩
  rw [hden]
  have := mul_nonneg (show 0 ≤ 4 + p by linarith) (sum_nonneg fun i (_ : i ∈ univ) => mul_nonneg (h.mu i) (atoms_nonneg hX hXa hZ hZb i))
  linarith

end PowersFive.Low
