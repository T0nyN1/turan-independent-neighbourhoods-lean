import PowersFive.Steps
import Powers.Odd
import Turan5.Main

/-!
# The exponent `p = 1`

The theorems of paper I on the number of edges, for `KGraph 5` in place of `FiveGraph`.

* `ofK`: the 5-graph of paper I with the same edges.
* `boundOne`: Theorem 1.1 for `p = 1`; `stableOne`: stability for `p = 1`.
* `linearOne`, `linearOne_best`: linear stability for `p = 1`.
-/

set_option linter.unusedSectionVars false

namespace PowersFive.Tr

open Finset Powers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The same 5-graph in the notation of paper I. -/
def ofK (G : KGraph 5 V) : Turan5.FiveGraph V := ⟨G.edges, G.card_eq⟩

theorem ofK_edges (G : KGraph 5 V) : (ofK G).edges = G.edges := rfl

theorem ofK_nbhd (G : KGraph 5 V) (T : Finset V) : (ofK G).nbhd T = G.nbhd T := rfl

theorem ofK_indep {G : KGraph 5 V} : (ofK G).IndepNbhds ↔ G.IndepNbhds := by
  constructor
  · intro h T hT e he; exact h T (by omega) e he
  · intro h T hT e he; exact h T (by omega) e he

theorem ofK_odd (A : Finset V) : ofK (odd 5 A) = Turan5.odd A := by
  refine Turan5.FiveGraph.ext ?_
  change ((univ : Finset V).powersetCard 5).filter _ = ((univ : Finset V).powersetCard 5).filter _
  refine filter_congr fun e he => ?_
  have hc := (mem_powersetCard.1 he).2
  have h1 := card_sdiff_add_card_inter e A
  have h2 : Disjoint e A ↔ (e ∩ A).card = 0 := by rw [card_eq_zero, disjoint_iff_inter_eq_empty]
  rw [h2]
  refine and_congr_right fun _ => ?_
  omega

theorem ofK_dist (G H : KGraph 5 V) : Turan5.dist (ofK G) (ofK H) = dist G H := rfl

theorem ofK_dist_odd (G : KGraph 5 V) (A : Finset V) : Turan5.dist (ofK G) (Turan5.odd A) = dist G (odd 5 A) := by
  rw [← ofK_odd]; rfl

/-- `S_1 (G) = 5 |G|` -/
theorem S_one_five (G : KGraph 5 V) : G.S 1 = 5 * (G.edges.card : ℝ) := by
  rw [S_one G (by norm_num)]; norm_num

/-! ## The constant -/

theorem F_one (a : ℝ) : 24 * F 5 1 a = 5 * a ^ 4 * (1 - a) + 10 * a ^ 2 * (1 - a) ^ 3 := by
  have h := F_eq (k := 5) (by norm_num) one_pos a
  have h5 : Odd 5 := by decide
  norm_num [Nat.factorial, Po, Pe, h5] at h
  rw [h]; ring

/-- `40/81 - F` has a double zero at `2/3` and no other zero. -/
theorem F_one_gap (a : ℝ) : 40 / 81 - 24 * F 5 1 a = (a - 2 / 3) ^ 2 * (15 * a ^ 3 - 15 * a ^ 2 + 10 / 3 * a + 10 / 9) := by
  rw [F_one]; ring

theorem gap_factor_pos {a : ℝ} (ha : 0 ≤ a) : 1 / 2 ≤ 15 * a ^ 3 - 15 * a ^ 2 + 10 / 3 * a + 10 / 9 := by
  have h : 15 * a ^ 3 - 15 * a ^ 2 + 10 / 3 * a + 10 / 9 = 15 * (a * (a - 1 / 2) ^ 2) + (10 / 9 - 5 / 12 * a) := by ring
  rcases le_total a 1 with h1 | h1
  · rw [h]; have := mul_nonneg ha (sq_nonneg (a - 1 / 2)); linarith
  · have h2 : 0 ≤ a ^ 2 * (a - 1) := mul_nonneg (sq_nonneg a) (by linarith)
    linarith

theorem lam_one : 24 * lam 5 1 = 40 / 81 := by
  have h1 : lam 5 1 ≤ 40 / 81 / 24 := lam_le_of fun a ha => by
    have e1 := F_one_gap a
    have e2 := mul_nonneg (sq_nonneg (a - 2 / 3)) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (gap_factor_pos ha.1))
    linarith
  have h2 := F_le_lam (k := 5) one_pos (show (2 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num)
  have e1 := F_one_gap (2 / 3)
  norm_num at e1
  linarith

/-- The best proportion for `p = 1`. -/
theorem split_one {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (h : F 5 1 a = lam 5 1) : a = 2 / 3 := by
  have e1 := F_one_gap a
  rw [h, lam_one, sub_self] at e1
  have e2 := gap_factor_pos ha.1
  rcases mul_eq_zero.1 e1.symm with h1 | h1
  · linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h1]
  · linarith

/-! ## Theorem 1.1 and stability -/

theorem rpow_five (n : ℕ) : (n : ℝ) ^ (4 + 1 : ℝ) = (n : ℝ) ^ 5 := by
  rw [← Real.rpow_natCast]; norm_num

/-- Theorem 1.1 for `p = 1`. -/
theorem boundOne : BoundOne := by
  intro n G hG
  have h := Turan5.densityBound n (ofK G) (ofK_indep.2 hG)
  rw [ofK_edges] at h
  rw [S_one_five, rpow_five, show lam 5 1 = 40 / 81 / 24 by linarith [lam_one]]
  linarith

/-- Theorem 2.6: stability for `p = 1`. -/
theorem stableOne : StableOne := by
  intro ε hε
  obtain ⟨δ, hδ, n₀, h⟩ := Turan5.stability ε hε
  refine ⟨δ, n₀, hδ, fun p hp n hn G hG hS => ?_⟩
  rw [Set.mem_singleton_iff] at hp
  subst hp
  rw [S_one_five, rpow_five, lam_one] at hS
  obtain ⟨A, h1, h2⟩ := h n hn (ofK G) (ofK_indep.2 hG) (by rw [ofK_edges]; linarith)
  rw [ofK_dist_odd] at h2
  refine ⟨A, h2, fun α hα hα' => ?_⟩
  rw [split_one hα hα', ratio, Fintype.card_fin]
  exact h1

/-! ## Linear stability -/

theorem S_one_odd {n : ℕ} (A : Finset (Fin n)) : (odd 5 A).S 1 = 5 * (Turan5.exOdd n A.card : ℝ) := by
  rw [S_one_five, ← ofK_edges, ofK_odd, Turan5.cardOdd]

theorem exists_exOddMax (n : ℕ) : ∃ A : Finset (Fin n), Turan5.exOdd n A.card = Turan5.exOddMax n := by
  obtain ⟨m, hm, h⟩ := exists_mem_eq_sup (range (n + 1)) ⟨0, by simp⟩ (Turan5.exOdd n)
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := m) (by rw [card_univ, Fintype.card_fin]; have := mem_range.1 hm; omega)
  exact ⟨A, by rw [hA]; exact h.symm⟩

/-- Theorem 4.2 of paper I (linear stability for the number of edges): the deficit is taken from any upper bound `s` for `S_1` of odd 5-graphs. -/
theorem linearOne_sup : ∃ (n₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ n ≥ n₀, ∀ G : KGraph 5 (Fin n), G.IndepNbhds →
    ∃ A : Finset (Fin n), ∀ s : ℝ, (∀ A' : Finset (Fin n), (odd 5 A').S 1 ≤ s) → (dist G (odd 5 A) : ℝ) ≤ C * (s - G.S 1) := by
  obtain ⟨n₀, C, h⟩ := Turan5.linearStability
  obtain ⟨n₁, h'⟩ := Turan5.exactMaximum
  refine ⟨max (max n₀ n₁) 2, (|C| + 1) / 5, by positivity, fun n hn G hG => ?_⟩
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨A, hA⟩ := h n ((le_max_left _ _).trans ((le_max_left _ _).trans hn)) (ofK G) (ofK_indep.2 hG)
  rw [ofK_dist_odd, ofK_edges] at hA
  refine ⟨A, fun s hs => ?_⟩
  obtain ⟨A', hA'⟩ := exists_exOddMax n
  have h1 := hs A'
  rw [S_one_odd, hA'] at h1
  rw [S_one_five]
  have h3 : 0 ≤ (Turan5.exOddMax n : ℝ) - G.edges.card := by
    have h4 := (h' n ((le_max_right _ _).trans ((le_max_left _ _).trans hn)) (ofK G) (ofK_indep.2 hG)).1.trans
      (Turan5.exOdd_le_max (n := n) (m := (2 * n + 4) / 3) (by omega))
    rw [ofK_edges] at h4
    exact sub_nonneg.2 (by exact_mod_cast h4)
  calc (dist G (odd 5 A) : ℝ) ≤ C * ((Turan5.exOddMax n : ℝ) - G.edges.card) := hA
    _ ≤ (|C| + 1) * ((Turan5.exOddMax n : ℝ) - G.edges.card) := mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) h3
    _ ≤ (|C| + 1) / 5 * (s - 5 * G.edges.card) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num), mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Linear stability for `p = 1`, with the asymptotic value of the maximum. -/
theorem linearOne : ∃ (n₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ n ≥ n₀, ∀ G : KGraph 5 (Fin n), G.IndepNbhds →
    ∃ A : Finset (Fin n), (dist G (odd 5 A) : ℝ) ≤ C * (lam 5 1 * (n : ℝ) ^ 5 - G.S 1) := by
  obtain ⟨n₀, C, hC, h⟩ := linearOne_sup
  refine ⟨n₀, C, hC, fun n hn G hG => ?_⟩
  obtain ⟨A, hA⟩ := h n hn G hG
  refine ⟨A, hA _ fun A' => ?_⟩
  rw [← rpow_five]
  exact boundOne n _ (odd_indep 5 A')

/-- Linear stability for `p = 1`, with the exact maximum. -/
theorem linearOne_best : ∃ (n₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ n ≥ n₀, ∀ G : KGraph 5 (Fin n), G.IndepNbhds →
    ∃ A : Finset (Fin n), ∀ A' : Finset (Fin n), (∀ A'' : Finset (Fin n), (odd 5 A'').S 1 ≤ (odd 5 A').S 1) →
      (dist G (odd 5 A) : ℝ) ≤ C * ((odd 5 A').S 1 - G.S 1) := by
  obtain ⟨n₀, C, hC, h⟩ := linearOne_sup
  refine ⟨n₀, C, hC, fun n hn G hG => ?_⟩
  obtain ⟨A, hA⟩ := h n hn G hG
  exact ⟨A, fun A' hA' => hA _ hA'⟩

end PowersFive.Tr
