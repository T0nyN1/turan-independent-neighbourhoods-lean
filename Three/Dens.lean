import Three.Steps
import Three.Dens.Classify
import Three.Dens.Value

/-!
# The density theorem of Füredi, Pikhurko and Simonovits for weighted 3-graphs

A flag algebra certificate on six vertices with two types.  For six independent random vertices with the distribution `x`, the
expectation of `phiR` is at least `D` times the weighted edge density (`sum_q1`, `sum_q2`), and the sum of `phiR` over the orderings
of any six vertices is at most `720 D * 4 / 9` (`sample_bound`).
-/

set_option linter.unusedSectionVars false

namespace Three
open Finset

namespace Dens
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edge indicator of `G`. -/
def ind (G : ThreeGraph V) (i j k : V) : ℕ := if ({i, j, k} : Finset V) ∈ G.edges then 1 else 0

theorem ind_eq_one (G : ThreeGraph V) (i j k : V) : ind G i j k = 1 ↔ ({i, j, k} : Finset V) ∈ G.edges := by
  unfold ind; split_ifs with h <;> simp [h]

theorem ind_irr (G : ThreeGraph V) (i k : V) : ind G i i k = 0 := by
  unfold ind
  rw [ite_eq_right]
  intro h
  have h1 := G.card_eq_three _ h
  rw [Finset.insert_eq_of_mem (mem_insert_self i {k})] at h1
  have := Finset.card_le_two (a := i) (b := k)
  omega

theorem ind_good (G : ThreeGraph V) (hG : G.Free) : Good (ind G) where
  le_one := fun i j k => by unfold ind; split_ifs <;> simp
  s12 := fun i j k => by unfold ind; rw [Finset.insert_comm]
  s23 := fun i j k => by unfold ind; rw [Finset.pair_comm j k]
  irr := ind_irr G
  free := fun x y a b c ha hb hc => by
    have hxy : x ≠ y := by rintro rfl; rw [ind_irr] at ha; exact absurd ha (by norm_num)
    rw [ind_eq_one] at ha hb hc
    unfold ind
    rw [ite_eq_right]
    intro h
    refine hG x y hxy _ h fun v hv => ?_
    simp only [mem_insert, mem_singleton] at hv
    rw [ThreeGraph.nbhd, mem_filter]
    rcases hv with rfl | rfl | rfl
    · exact ⟨mem_univ _, ha⟩
    · exact ⟨mem_univ _, hb⟩
    · exact ⟨mem_univ _, hc⟩

/-- The certificate for the `3`-graph spanned by one sample, summed over the `720` orderings. -/
theorem sample_bound (G : ThreeGraph V) (hG : G.Free) (X : Fin 6 → V) :
    ∑ t ∈ P6, phiR (ind G) (X (t 0)) (X (t 1)) (X (t 2)) (X (t 3)) (X (t 4)) (X (t 5)) ≤ 320 * D := by
  have hβ : Good (fun i j k : Fin 6 => ind G (X i) (X j) (X k)) := (ind_good G hG).comp X
  obtain ⟨r, hr, σ, hσ⟩ := classify hβ
  have hfun : (fun i j k : Fin 6 => ind G (X i) (X j) (X k))
      = fun i j k => (fun a b c : Fin 6 => bit (rep6 r) a b c) (σ i) (σ j) (σ k) := by
    funext i j k; exact hσ i j k
  have e1 : ∑ t ∈ P6, phiR (ind G) (X (t 0)) (X (t 1)) (X (t 2)) (X (t 3)) (X (t 4)) (X (t 5))
      = ∑ t ∈ P6, phiR (fun i j k : Fin 6 => ind G (X i) (X j) (X k)) (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) := rfl
  rw [e1, hfun]
  refine le_of_eq_of_le ?_ (class_bound hr)
  exact sum_P6_comp σ fun t => phiR (fun a b c : Fin 6 => bit (rep6 r) a b c) (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)

/-- The part of the matrix for the type with two vertices is nonnegative. -/
theorem sum_q1 {β : V → V → V → ℕ} (hβ : ∀ i j k, β i j k ≤ 1) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, x a * x b * x c * x d * x e * x f * QR T1 16 (c1 β a b c d) (c1 β a b e f) := by
  refine sum_nonneg fun a _ => sum_nonneg fun b _ => ?_
  have h := psd_sum psd1_ok (univ : Finset (V × V)) (fun p => x p.1 * x p.2) (fun p => c1 β a b p.1 p.2) fun p => c1_lt hβ _ _ _ _
  simp only [Fintype.sum_prod_type] at h
  refine le_of_le_of_eq (mul_nonneg (mul_nonneg (hx a) (hx b)) h) ?_
  simp only [mul_sum]
  exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => sum_congr rfl fun e _ => sum_congr rfl fun f _ => by ring

/-- The part of the matrix for the type with four vertices is nonnegative. -/
theorem sum_q2 {β : V → V → V → ℕ} (hβ : ∀ i j k, β i j k ≤ 1) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, x a * x b * x c * x d * x e * x f *
      (if c1 β a b c d = 3 then QR T2 64 (c2 β a b c d e) (c2 β a b c d f) else 0) := by
  refine sum_nonneg fun a _ => sum_nonneg fun b _ => sum_nonneg fun c _ => sum_nonneg fun d _ => ?_
  by_cases h : c1 β a b c d = 3
  · simp only [h, ↓reduceIte]
    have h := psd_sum psd2_ok (univ : Finset V) x (fun p => c2 β a b c d p) fun p => c2_lt hβ _ _ _ _ _
    refine le_of_le_of_eq (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hx a) (hx b)) (hx c)) (hx d)) h) ?_
    simp only [mul_sum]
    exact sum_congr rfl fun e _ => sum_congr rfl fun f _ => by ring
  · simp [h]

/-- The weighted number of edges. -/
theorem sum_obj {x : V → ℝ} (h1 : ∑ i, x i = 1) (g : V → V → V → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, x a * x b * x c * x d * x e * x f * g a b c = ∑ a, ∑ b, ∑ c, x a * x b * x c * g a b c := by
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  have h : ∀ d e f, x a * x b * x c * x d * x e * x f * g a b c = x a * x b * x c * g a b c * x d * x e * x f := fun d e f => by ring
  simp only [h, ← mul_sum, h1, mul_one]

theorem hinge_zero (G : ThreeGraph V) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (G.S x fun t => max (t - 0) 0) = ∑ a, ∑ b, ∑ c, x a * x b * x c * (ind G a b c : ℝ) := by
  unfold ThreeGraph.S
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split_ifs with h
  · subst h; simp [ind_irr]
  · have hw : 0 ≤ G.w x a b := sum_nonneg fun v _ => hx v
    change x a * x b * max (G.w x a b - 0) 0 = _
    rw [sub_zero, max_eq_left hw, ThreeGraph.w, ThreeGraph.nbhd, sum_filter, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    unfold ind; split_ifs <;> simp

/-- The density theorem for the weighted number of edges. -/
theorem density_sum (G : ThreeGraph V) (hG : G.Free) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (h1 : ∑ i, x i = 1) :
    ∑ a, ∑ b, ∑ c, x a * x b * x c * (ind G a b c : ℝ) ≤ 4 / 9 := by
  have hβ := (ind_good G hG).le_one
  let W : (Fin 6 → V) → ℝ := fun X => ∏ i, x (X i)
  let F : (Fin 6 → V) → ℝ := fun X => W X * phiR (ind G) (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)
  have hD : (0 : ℝ) < D := by have : 0 < D := by decide +kernel
                              exact_mod_cast this
  -- the expectation is at least `D` times the density
  have hS1 : D * ∑ a, ∑ b, ∑ c, x a * x b * x c * (ind G a b c : ℝ) ≤ ∑ X, F X := by
    have h0 : ∑ X, F X = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, x a * x b * x c * x d * x e * x f * phiR (ind G) a b c d e f := by
      rw [← sum_fin6 fun a b c d e f => x a * x b * x c * x d * x e * x f * phiR (ind G) a b c d e f]
      exact sum_congr rfl fun X _ => by simp only [F, W, Fin.prod_univ_six]
    have h2 := sum_q1 hβ hx
    have h3 := sum_q2 hβ hx
    have h4 := sum_obj h1 fun a b c => D * (ind G a b c : ℝ)
    simp only [phiR, mul_add, sum_add_distrib] at h0
    rw [h0, h4]
    have h5 : ∑ a, ∑ b, ∑ c, x a * x b * x c * (D * (ind G a b c : ℝ)) = D * ∑ a, ∑ b, ∑ c, x a * x b * x c * (ind G a b c : ℝ) := by
      simp only [mul_sum]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring
    rw [h5]
    linarith
  -- symmetrisation over the orderings
  have hWt : ∀ t ∈ P6, ∀ X, W (X ∘ t) = W X := by
    intro t ht X
    let e : Fin 6 ≃ Fin 6 := Equiv.ofBijective t (Finite.injective_iff_bijective.1 (mem_filter.1 ht).2)
    exact e.prod_comp fun i => x (X i)
  have hS2 : 720 * ∑ X, F X = ∑ X : Fin 6 → V, W X * ∑ t ∈ P6, phiR (ind G) (X (t 0)) (X (t 1)) (X (t 2)) (X (t 3)) (X (t 4)) (X (t 5)) := by
    have h2 : ∀ t ∈ P6, ∑ X : Fin 6 → V, F (X ∘ t) = ∑ X, F X := fun t ht => sum_comp_inj (mem_filter.1 ht).2 F
    have h3 : ∑ X : Fin 6 → V, W X * ∑ t ∈ P6, phiR (ind G) (X (t 0)) (X (t 1)) (X (t 2)) (X (t 3)) (X (t 4)) (X (t 5))
        = ∑ X : Fin 6 → V, ∑ t ∈ P6, F (X ∘ t) := by
      refine sum_congr rfl fun X _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun t ht => ?_
      simp only [F, hWt t ht X, Function.comp_apply]
    rw [h3, sum_comm, sum_congr rfl h2, sum_P6_const, nsmul_eq_mul]
    norm_num
  have hW0 : ∀ X, 0 ≤ W X := fun X => prod_nonneg fun i _ => hx _
  have hW1 : ∑ X, W X = 1 := by
    have h := Finset.prod_univ_sum (fun _ : Fin 6 => (univ : Finset V)) fun _ v => x v
    rw [Fintype.piFinset_univ] at h
    rw [show ∑ X, W X = ∑ X : Fin 6 → V, ∏ i, x (X i) from rfl, ← h, h1, prod_const_one]
  have hS3 : ∑ X : Fin 6 → V, W X * ∑ t ∈ P6, phiR (ind G) (X (t 0)) (X (t 1)) (X (t 2)) (X (t 3)) (X (t 4)) (X (t 5)) ≤ 320 * D := by
    calc _ ≤ ∑ X : Fin 6 → V, W X * (320 * D) := sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (sample_bound G hG X) (hW0 X)
      _ = 320 * D := by rw [← sum_mul, hW1, one_mul]
  have h9 : D * (∑ a, ∑ b, ∑ c, x a * x b * x c * (ind G a b c : ℝ)) ≤ D * (4 / 9) := by linarith
  exact le_of_mul_le_mul_left h9 hD

end Dens

/-- The density theorem of Füredi, Pikhurko and Simonovits for weighted 3-graphs. -/
theorem density : Density := by
  intro V _ _ G x hG hx
  unfold ThreeGraph.hinge
  rw [Dens.hinge_zero G hx.nonneg]
  exact Dens.density_sum G hG hx.nonneg hx.sum_one

end Three
