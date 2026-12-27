import PowersFive.More
import Powers.Odd
import Powers.Threshold
import Powers.FinalFour
import Three.Bounds

/-!
# The constant is best possible, and the classification

* `fiveBest`, `constant_sharp`: the second half of Theorem 1.1; `fiveBound_of`: `FiveBound` from the upper bound.
* `asymp_three`: odd 3-graphs are asymptotically optimal for all `p ≥ 1` (from paper II).
* `classOf`: Theorem 1.3 from Theorem 1.1.
-/

set_option linter.unusedSectionVars false

namespace PowersFive.Tr

open Finset Powers

/-! ## The lower bound -/

/-- The constant is best possible, even if the bound is assumed for large `n` only. -/
theorem fiveBest : FiveBest := by
  intro p hp c n₀ h
  obtain ⟨-, C, hC⟩ := oddValue 5 p (by norm_num) hp
  have key : ∀ n : ℕ, max n₀ 1 ≤ n → lam 5 p ≤ c + C / n := by
    intro n hn
    obtain ⟨A, hA⟩ := hC n (le_trans (le_max_right _ _) hn)
    have h1 := h n (le_trans (le_max_left _ _) hn) _ (odd_indep 5 A)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hn))
    have e1 : ((5 : ℕ) : ℝ) - 1 + p = 4 + p := by norm_num
    have e2 : ((5 : ℕ) : ℝ) - 2 + p = 3 + p := by norm_num
    rw [e1, e2] at hA
    have e3 : (n : ℝ) ^ (4 + p) = (n : ℝ) ^ (3 + p) * n := by
      rw [show (4 : ℝ) + p = (3 + p) + 1 by ring, Real.rpow_add hn0, Real.rpow_one]
    have h3 : 0 < (n : ℝ) ^ (3 + p) := Real.rpow_pos_of_pos hn0 _
    rw [e3] at hA h1
    have h4 : (n : ℝ) ^ (3 + p) * (lam 5 p * n) ≤ (n : ℝ) ^ (3 + p) * (c * n + C) := by linarith
    have h5 := le_of_mul_le_mul_left h4 h3
    rw [show c + C / n = (c * n + C) / n by field_simp, le_div_iff₀ hn0]; exact h5
  refine ge_of_tendsto (f := fun n : ℕ => c + C / (n : ℝ)) (x := Filter.atTop) ?_ (Filter.eventually_atTop.2 ⟨_, key⟩)
  simpa using (tendsto_const_div_atTop_nhds_zero_nat C).const_add c

/-- No constant smaller than `λ_{5,p}` is possible. -/
theorem constant_sharp : ∀ p : ℝ, 1 ≤ p → ∀ c : ℝ,
    (∀ (n : ℕ) (G : KGraph 5 (Fin n)), G.IndepNbhds → G.S p ≤ c * (n : ℝ) ^ (4 + p)) → lam 5 p ≤ c :=
  fun p hp c h => fiveBest p hp c 0 fun n _ => h n

/-- Theorem 1.1 from the upper bound. -/
theorem fiveBound_of (h : ∀ p : ℝ, 1 ≤ p → FiveBoundAt p) : FiveBound := ⟨h, constant_sharp⟩

/-! ## 3-graphs -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The same 3-graph in the notation of paper II. -/
def ofK3 (G : KGraph 3 V) : Three.ThreeGraph V := ⟨G.edges, G.card_eq⟩

theorem ofK3_nbhd (G : KGraph 3 V) (i j : V) : (ofK3 G).nbhd i j = G.nbhd {i, j} := by
  ext v
  have e : ({i, j, v} : Finset V) = insert v {i, j} := by ext x; simp only [mem_insert, mem_singleton]; tauto
  have h1 : v ∈ (ofK3 G).nbhd i j ↔ ({i, j, v} : Finset V) ∈ G.edges := by
    unfold Three.ThreeGraph.nbhd; exact mem_filter.trans (and_iff_right (mem_univ v))
  rw [h1, e, mem_nbhd]

theorem ofK3_free {G : KGraph 3 V} (hG : G.IndepNbhds) : (ofK3 G).Free := by
  intro i j hij e he
  rw [ofK3_nbhd]
  exact hG {i, j} (by rw [card_pair hij]) e he

/-- Sums over ordered pairs of distinct elements and over 2-element sets. -/
theorem sum_pairs (f : Finset V → ℝ) :
    ∑ i, ∑ j, (if i = j then 0 else f {i, j}) = 2 * ∑ T ∈ (univ : Finset V).powersetCard 2, f T := by
  have h1 : ∑ i, ∑ j, (if i = j then 0 else f {i, j}) = ∑ x ∈ (univ : Finset (V × V)).filter (fun x => x.1 ≠ x.2), f {x.1, x.2} := by
    rw [sum_filter, ← univ_product_univ, sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : i = j <;> simp [h]
  rw [h1, ← sum_fiberwise_of_maps_to (s := (univ : Finset (V × V)).filter fun x => x.1 ≠ x.2) (t := (univ : Finset V).powersetCard 2)
    (g := fun x => ({x.1, x.2} : Finset V)) (fun x hx => mem_powersetCard.2 ⟨subset_univ _, card_pair (mem_filter.1 hx).2⟩), mul_sum]
  refine sum_congr rfl fun T hT => ?_
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hT).2
  have h2 : ((univ : Finset (V × V)).filter fun x => x.1 ≠ x.2).filter (fun x => ({x.1, x.2} : Finset V) = {a, b}) = {(a, b), (b, a)} := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hne, h⟩
      have hx : x ∈ ({a, b} : Finset V) := h ▸ mem_insert_self _ _
      have hy : y ∈ ({a, b} : Finset V) := h ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hab, rfl⟩
      · exact ⟨hab.symm, pair_comm _ _⟩
  rw [h2, sum_pair (by simp [hab]), pair_comm b a]
  ring

theorem ofK3_sum {n : ℕ} (hn : 1 ≤ n) (G : KGraph 3 (Fin n)) {p : ℝ} :
    (ofK3 G).sum (fun t => t ^ p) * (n : ℝ) ^ p = G.S p := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold Three.ThreeGraph.sum Three.ThreeGraph.codeg
  simp_rw [ofK3_nbhd, Fintype.card_fin]
  rw [sum_pairs (fun T => (((G.nbhd T).card : ℝ) / n) ^ p)]
  unfold KGraph.S
  rw [← mul_assoc, show (1 / 2 * 2 : ℝ) = 1 by norm_num, one_mul, sum_mul]
  refine sum_congr rfl fun T _ => ?_
  rw [Real.div_rpow (Nat.cast_nonneg _) hn0.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn0 _).ne']

theorem admissible_rpow {p : ℝ} (hp : 1 ≤ p) : Three.Admissible fun t => t ^ p where
  convex := (convexOn_rpow hp).subset Set.Icc_subset_Ici_self (convex_Icc 0 1)
  mono := fun _ hx _ _ hxy => Real.rpow_le_rpow hx.1 hxy (by linarith)
  zero := Real.zero_rpow (by linarith)

/-- `2 F_{3,p}` is the function of paper II for `t ^ p`. -/
theorem two_F_three (p a : ℝ) (hp : 1 ≤ p) : 2 * F 3 p a = Three.F (fun t => t ^ p) a := by
  have h0 : (0 : ℝ) ^ p = 0 := Real.zero_rpow (by linarith)
  have h1 : ¬ Odd 0 := by decide
  have h2 : ¬ Odd 2 := by decide
  unfold F Three.F
  simp [sum_range_succ, g, h0, h2]
  ring

theorem M_three {p : ℝ} (hp : 1 ≤ p) : Three.M (fun t => t ^ p) ≤ 2 * lam 3 p := by
  unfold Three.M
  refine csSup_le ((Set.nonempty_Icc.2 zero_le_one).image _) ?_
  rintro _ ⟨a, ha, rfl⟩
  rw [← two_F_three p a hp]
  linarith [F_le_lam (k := 3) (show 0 < p by linarith) ha]

/-- The bound for 3-graphs (paper II) in the notation of `KGraph 3`. -/
theorem bound_three {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 2 ≤ n) {G : KGraph 3 (Fin n)} (hG : G.IndepNbhds) :
    G.S p ≤ lam 3 p * (n : ℝ) ^ (((3 : ℕ) : ℝ) - 1 + p) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 := Three.convexBound _ (admissible_rpow hp) n hn (ofK3 G) (ofK3_free hG)
  have hnp : 0 < (n : ℝ) ^ p := Real.rpow_pos_of_pos hn0 _
  have h2 := mul_le_mul_of_nonneg_right h1 hnp.le
  rw [ofK3_sum (by omega)] at h2
  have e : (n : ℝ) ^ (((3 : ℕ) : ℝ) - 1 + p) = (n : ℝ) ^ 2 * (n : ℝ) ^ p := by
    rw [Real.rpow_add hn0, ← Real.rpow_natCast]; congr 2; push_cast; norm_num
  rw [e]
  have h3 := mul_le_mul_of_nonneg_left (M_three hp) (show 0 ≤ (n : ℝ) ^ 2 / 2 * (n : ℝ) ^ p by positivity)
  linarith

/-! ## The classification -/

/-- Odd `k`-graphs are asymptotically optimal if the bound with the constant `λ_{k,p}` holds for large `n`. -/
theorem asymp_of_bound {k : ℕ} (hk : 3 ≤ k) {p : ℝ} (hp : 1 ≤ p) (n₀ : ℕ)
    (h : ∀ n ≥ n₀, ∀ G : KGraph k (Fin n), G.IndepNbhds → G.S p ≤ lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p)) : AsympOptimal k p := by
  rw [asympOptimal_iff hk hp]
  intro ε hε
  refine ⟨n₀, fun n hn G hG => (h n hn G hG).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem asymp_three {p : ℝ} (hp : 1 ≤ p) : AsympOptimal 3 p :=
  asymp_of_bound le_rfl hp 2 fun _ hn _ hG => bound_three hp hn hG

theorem asymp_five {p : ℝ} (hp : 1 ≤ p) (h : FiveBoundAt p) : AsympOptimal 5 p :=
  asymp_of_bound (by norm_num) hp 0 fun n _ G hG => by
    have := h n G hG
    rwa [show ((5 : ℕ) : ℝ) - 1 + p = 4 + p by push_cast; ring]

/-- Theorem 1.3 from Theorem 1.1. -/
theorem classOf : ClassOf := by
  intro h5 k hk
  constructor
  · intro h
    by_contra hcon
    obtain ⟨h7, h6⟩ := final_notOptimal
    rcases (show k = 6 ∨ 7 ≤ k by omega) with rfl | hk7
    · exact h6 (h _ (by norm_num))
    · exact h7 k hk7 (h 2 (by norm_num))
  · intro hk5 p hp
    rcases (show k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl
    · exact asymp_three hp
    · exact asympOptimal_four hp (final_fourBound.1 p hp)
    · exact asymp_five hp (h5.1 p hp)

end PowersFive.Tr
