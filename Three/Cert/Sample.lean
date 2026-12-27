import Three.Defs
import Three.Cert.Masks

/-!
# Sampling five vertices of a weighted 3-graph

`E x f` is the expectation of `f` for five independent random vertices with the distribution `x`. `box_bound` is the inequality that a
successful check of a box gives for a weighted `3`-graph.
-/

set_option linter.unusedSectionVars false

namespace Three.Cert
open Finset

/-! ### Cubic forms -/

/-- The value of the cubic form with the coefficients `f 0, …, f 3`. -/
noncomputable def ev (P Q : ℝ) (f : ℕ → ℤ) : ℝ := f 0 * P ^ 3 + f 1 * P ^ 2 * Q + f 2 * P * Q ^ 2 + f 3 * Q ^ 3

theorem ev_mono {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) {f g : ℕ → ℤ} (h : ∀ c < 4, f c ≤ g c) : ev P Q f ≤ ev P Q g := by
  unfold ev
  have h0 : (f 0 : ℝ) ≤ g 0 := by exact_mod_cast h 0 (by norm_num)
  have h1 : (f 1 : ℝ) ≤ g 1 := by exact_mod_cast h 1 (by norm_num)
  have h2 : (f 2 : ℝ) ≤ g 2 := by exact_mod_cast h 2 (by norm_num)
  have h3 : (f 3 : ℝ) ≤ g 3 := by exact_mod_cast h 3 (by norm_num)
  gcongr

theorem ev_sum {P Q : ℝ} {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℤ) : ∑ i ∈ s, ev P Q (f i) = ev P Q fun c => ∑ i ∈ s, f i c := by
  unfold ev
  push_cast
  simp only [Finset.sum_add_distrib, Finset.sum_mul]

theorem ev_el2 {P Q : ℝ} (h : P + Q = 1) (a b c : ℤ) : ev P Q (el2 a b c) = a * P ^ 2 + b * P * Q + c * Q ^ 2 := by
  have h0 : el2 a b c 0 = a := rfl
  have h1 : el2 a b c 1 = a + b := rfl
  have h2 : el2 a b c 2 = b + c := rfl
  have h3 : el2 a b c 3 = c := rfl
  obtain rfl : Q = 1 - P := by linarith
  rw [ev, h0, h1, h2, h3]; push_cast; ring

/-! ### Rows -/

theorem nthZ_nil (n : ℕ) : nthZ [] n = 0 := rfl
theorem nthZ_zero (a : ℤ) (l : List ℤ) : nthZ (a :: l) 0 = a := rfl
theorem nthZ_succ (a : ℤ) (l : List ℤ) (n : ℕ) : nthZ (a :: l) (n + 1) = nthZ l n := rfl
theorem nth_nil (n : ℕ) : nth [] n = [] := rfl
theorem nth_zero (a : List ℤ) (l : List (List ℤ)) : nth (a :: l) 0 = a := rfl
theorem nth_succ (a : List ℤ) (l : List (List ℤ)) (n : ℕ) : nth (a :: l) (n + 1) = nth l n := rfl

theorem dot_eq (x y : List ℤ) (N : ℕ) (h : x.length ≤ N) : (dot x y : ℝ) = ∑ k ∈ range N, (nthZ x k : ℝ) * nthZ y k := by
  induction x generalizing y N with
  | nil =>
    have : dot [] y = 0 := rfl
    simp [this, nthZ_nil]
  | cons a x ih =>
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by simp only [List.length_cons] at h; omega⟩
    cases y with
    | nil =>
      have : dot (a :: x) [] = 0 := rfl
      simp [this, nthZ_nil]
    | cons b y =>
      have : dot (a :: x) (b :: y) = a * b + dot x y := rfl
      rw [this, Finset.sum_range_succ', nthZ_zero, nthZ_zero]
      simp only [nthZ_succ]
      push_cast
      rw [ih y N (by simpa using h)]; ring

theorem len_bdd (l : List (List ℤ)) : ∃ N, ∀ n, (nth l n).length ≤ N := by
  induction l with
  | nil => exact ⟨0, fun n => by simp [nth_nil]⟩
  | cons a l ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨max a.length N, fun n => ?_⟩
    cases n with
    | zero => rw [nth_zero]; exact le_max_left _ _
    | succ n => rw [nth_succ]; exact le_trans (hN n) (le_max_right _ _)

/-- The value of row `r` in column `k`. -/
noncomputable def row (R0 R1 : List (List ℤ)) (P Q : ℝ) (k r : ℕ) : ℝ := nthZ (nth R0 r) k * P + nthZ (nth R1 r) k * Q

theorem ev_quad {P Q : ℝ} (h : P + Q = 1) (R0 R1 : List (List ℤ)) :
    ∃ N, ∀ r q, ev P Q (quad R0 R1 r q) = ∑ k ∈ range N, row R0 R1 P Q k r * row R0 R1 P Q k q := by
  obtain ⟨N0, h0⟩ := len_bdd R0
  obtain ⟨N1, h1⟩ := len_bdd R1
  refine ⟨max N0 N1, fun r q => ?_⟩
  have e : quad R0 R1 r q = el2 (dot (nth R0 r) (nth R0 q)) (dot (nth R0 r) (nth R1 q) + dot (nth R1 r) (nth R0 q))
    (dot (nth R1 r) (nth R1 q)) := rfl
  rw [e, ev_el2 h]
  push_cast
  rw [dot_eq _ _ (max N0 N1) (le_trans (h0 _) (le_max_left _ _)), dot_eq _ _ (max N0 N1) (le_trans (h0 _) (le_max_left _ _)),
    dot_eq _ _ (max N0 N1) (le_trans (h1 _) (le_max_right _ _)), dot_eq _ _ (max N0 N1) (le_trans (h1 _) (le_max_right _ _))]
  simp only [Finset.sum_mul, add_mul, ← Finset.sum_add_distrib, row]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-! ### Expectation -/

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The expectation of `f` for five independent random vertices with the distribution `x`. -/
noncomputable def E (x : V → ℝ) (f : V → V → V → V → V → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, x i * x j * x k * x l * x p * f i j k l p

theorem E_mono {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) {f g : V → V → V → V → V → ℝ} (h : ∀ i j k l p, f i j k l p ≤ g i j k l p) :
    E x f ≤ E x g := by
  unfold E
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
    Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h i j k l p) ?_
  have := hx i; have := hx j; have := hx k; have := hx l; have := hx p; positivity

theorem E_add (x : V → ℝ) (f g : V → V → V → V → V → ℝ) :
    E x (fun i j k l p => f i j k l p + g i j k l p) = E x f + E x g := by
  simp only [E, mul_add, Finset.sum_add_distrib]

theorem E_eq (x : V → ℝ) (f : V → V → V → V → V → ℝ) :
    E x f = ∑ X : Fin 5 → V, (∏ i, x (X i)) * f (X 0) (X 1) (X 2) (X 3) (X 4) := by
  simp only [Fin.prod_univ_five]
  exact (sum_fin5 fun i j k l p => x i * x j * x k * x l * x p * f i j k l p).symm

/-- The expectation does not change if the sum over all orderings is taken. -/
theorem E_orderings (x : V → ℝ) (f : V → V → V → V → V → ℝ) :
    120 * E x f = ∑ X : Fin 5 → V, (∏ i, x (X i)) * ∑ t ∈ P5, f (X (t 0)) (X (t 1)) (X (t 2)) (X (t 3)) (X (t 4)) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ t ∈ P5, ∑ X : Fin 5 → V, (∏ i, x (X i)) * f (X (t 0)) (X (t 1)) (X (t 2)) (X (t 3)) (X (t 4)) = E x f := by
    intro t ht
    have ht : Function.Injective t := (Finset.mem_filter.1 ht).2
    rw [E_eq]
    refine Eq.trans (Finset.sum_congr rfl fun X _ => ?_)
      (sum_comp_inj ht fun X => (∏ i, x (X i)) * f (X 0) (X 1) (X 2) (X 3) (X 4))
    rw [← (Finite.injective_iff_bijective.1 ht).prod_comp fun i => x (X i)]
    rfl
  rw [Finset.sum_congr rfl this, sum_P5_const, nsmul_eq_mul]; norm_num

/-- Sums of squares, one common vertex. -/
theorem E_sq1 {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (N : ℕ) (g : ℕ → V → V → V → ℝ) :
    0 ≤ E x fun i j k l p => ∑ n ∈ range N, g n i j k * g n i l p := by
  unfold E
  refine Finset.sum_nonneg fun i _ => ?_
  have : ∑ j, ∑ k, ∑ l, ∑ p, x i * x j * x k * x l * x p * ∑ n ∈ range N, g n i j k * g n i l p
      = ∑ n ∈ range N, x i * ((∑ j, ∑ k, x j * x k * g n i j k) * ∑ l, ∑ p, x l * x p * g n i l p) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    symm
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [this]
  exact Finset.sum_nonneg fun n _ => mul_nonneg (hx i) (mul_self_nonneg _)

/-- Sums of squares, three common vertices. -/
theorem E_sq3 {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (N : ℕ) (g : ℕ → V → V → V → V → ℝ) :
    0 ≤ E x fun i j k l p => ∑ n ∈ range N, g n i j k l * g n i j k p := by
  unfold E
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_
  have : ∑ l, ∑ p, x i * x j * x k * x l * x p * ∑ n ∈ range N, g n i j k l * g n i j k p
      = ∑ n ∈ range N, x i * x j * x k * ((∑ l, x l * g n i j k l) * ∑ p, x p * g n i j k p) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    symm
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [this]
  exact Finset.sum_nonneg fun n _ => mul_nonneg (mul_nonneg (mul_nonneg (hx i) (hx j)) (hx k)) (mul_self_nonneg _)

/-! ### The indicators of a 3-graph and of a set -/

/-- The edge indicator of `G`. -/
def ind (G : ThreeGraph V) (i j k : V) : ℕ := if ({i, j, k} : Finset V) ∈ G.edges then 1 else 0

/-- The colour of `v`: `0` in `A`, `1` outside. -/
def kap (A : Finset V) (v : V) : ℕ := if v ∈ A then 0 else 1

theorem ind_eq_one {G : ThreeGraph V} {i j k : V} : ind G i j k = 1 ↔ ({i, j, k} : Finset V) ∈ G.edges := by
  unfold ind; split_ifs with h <;> simp [h]

theorem kap_le (A : Finset V) (v : V) : kap A v ≤ 1 := by unfold kap; split_ifs <;> simp

theorem not_edge_diag (G : ThreeGraph V) (i k : V) : ({i, i, k} : Finset V) ∉ G.edges := fun h => by
  have := G.card_eq_three _ h
  have h2 : ({i, i, k} : Finset V).card ≤ 2 := by rw [Finset.insert_eq_of_mem (by simp)]; exact Finset.card_le_two
  omega

theorem ind_good {G : ThreeGraph V} (hG : G.Free) : Good (ind G) where
  le_one := fun i j k => by unfold ind; split_ifs <;> simp
  s12 := fun i j k => by unfold ind; rw [Finset.insert_comm]
  s23 := fun i j k => by unfold ind; rw [Finset.pair_comm]
  irr := fun i k => by unfold ind; rw [ite_eq_right (not_edge_diag G i k)]
  free := fun x y a b c ha hb hc => by
    rw [ind_eq_one] at ha hb hc
    unfold ind
    rw [ite_eq_right]
    intro h
    have hxy : x ≠ y := by rintro rfl; exact not_edge_diag G _ _ ha
    refine hG x y hxy _ h ?_
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    simp only [ThreeGraph.nbhd, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hv with rfl | rfl | rfl <;> assumption

theorem w_eq (G : ThreeGraph V) (x : V → ℝ) (i j : V) : G.w x i j = ∑ v, x v * ind G i j v := by
  unfold ThreeGraph.w ThreeGraph.nbhd ind
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

theorem w_diag (G : ThreeGraph V) (x : V → ℝ) (i : V) : G.w x i i = 0 := by
  rw [w_eq]
  refine Finset.sum_eq_zero fun v _ => ?_
  unfold ind; rw [ite_eq_right (not_edge_diag G i v)]; simp

/-! ### The number of sampled vertices in `A` -/

theorem step_A {x : V → ℝ} (hx : IsWeight x) {A : Finset V} {a : ℝ} (hA : ∑ i ∈ A, x i = a) (h : ℕ → ℝ) (n : ℕ) :
    ∑ v, x v * h (n + (1 - kap A v)) = a * h (n + 1) + (1 - a) * h n := by
  have e : ∀ v, x v * h (n + (1 - kap A v)) = (if v ∈ A then x v else 0) * h (n + 1) + (x v - if v ∈ A then x v else 0) * h n := by
    intro v; unfold kap; split_ifs <;> simp
  simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, hx.sum_one]
  rw [Finset.sum_ite_mem, Finset.univ_inter, hA]

/-- The distribution of the number of sampled vertices in `A`. -/
theorem E_binom {x : V → ℝ} (hx : IsWeight x) {A : Finset V} {a : ℝ} (hA : ∑ i ∈ A, x i = a) (h : ℕ → ℝ) :
    E x (fun i j k l p => h ((1 - kap A i) + (1 - kap A j) + (1 - kap A k) + (1 - kap A l) + (1 - kap A p)))
      = (1 - a) ^ 5 * h 0 + 5 * a * (1 - a) ^ 4 * h 1 + 10 * a ^ 2 * (1 - a) ^ 3 * h 2 + 10 * a ^ 3 * (1 - a) ^ 2 * h 3
        + 5 * a ^ 4 * (1 - a) * h 4 + a ^ 5 * h 5 := by
  have s := step_A hx hA
  unfold E
  simp only [mul_assoc, ← Finset.mul_sum, s]
  have s2 := fun n => s (fun m => a * h (m + 1) + (1 - a) * h m) n
  simp only [s2]
  have s3 := fun n => s (fun m => a * (a * h (m + 1 + 1) + (1 - a) * h (m + 1)) + (1 - a) * (a * h (m + 1) + (1 - a) * h m)) n
  simp only [s3]
  have s4 := fun n => s (fun m => a * (a * (a * h (m + 1 + 1 + 1) + (1 - a) * h (m + 1 + 1)) + (1 - a) * (a * h (m + 1 + 1) + (1 - a) * h (m + 1)))
    + (1 - a) * (a * (a * h (m + 1 + 1) + (1 - a) * h (m + 1)) + (1 - a) * (a * h (m + 1) + (1 - a) * h m))) n
  simp only [s4]
  have s5 := s (fun m => a * (a * (a * (a * h (m + 1 + 1 + 1 + 1) + (1 - a) * h (m + 1 + 1 + 1)) + (1 - a) * (a * h (m + 1 + 1 + 1) + (1 - a) * h (m + 1 + 1)))
    + (1 - a) * (a * (a * h (m + 1 + 1 + 1) + (1 - a) * h (m + 1 + 1)) + (1 - a) * (a * h (m + 1 + 1) + (1 - a) * h (m + 1))))
    + (1 - a) * (a * (a * (a * h (m + 1 + 1 + 1) + (1 - a) * h (m + 1 + 1)) + (1 - a) * (a * h (m + 1 + 1) + (1 - a) * h (m + 1)))
    + (1 - a) * (a * (a * h (m + 1 + 1) + (1 - a) * h (m + 1)) + (1 - a) * (a * h (m + 1) + (1 - a) * h m)))) 0
  simp only [zero_add] at s5
  rw [s5]
  ring

end Three.Cert
