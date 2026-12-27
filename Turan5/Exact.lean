import Turan5.Exact.Stability
import Turan5.Exact.Split

/-!
# Section 4: stability, linear stability, the maximum number of edges and the Turán density

* `stability_of`: Theorem 4.1 from the weighted bound and `NearStability`.
* `optimalSplit`: Lemma 4.8.
* `linearStability_of`: Theorem 4.2 from Theorem 4.1 and the local comparison.
* `exactMaximum_of`: Theorem 1.2.
* `densityLimit_of`: the Turán density is `40 / 81`.
-/

namespace Turan5

open Finset

/-- Theorem 4.1. -/
theorem stability_of (h1 : WeightedBound) (h2 : NearStability) : Stability := stability_of' h1 h2

/-- Lemma 4.8. -/
theorem optimalSplit : OptimalSplit := optimalSplit'

variable {n : ℕ}

theorem card_odd_le_max (A : Finset (Fin n)) : (odd A).edges.card ≤ exOddMax n := by
  rw [cardOdd n A]
  exact exOdd_le_max (by simpa using Finset.card_le_univ A)

/-- Two 5-graphs differ in at most `n ^ 5` edges. -/
theorem dist_le_pow (G H : FiveGraph (Fin n)) : (dist G H : ℝ) ≤ (n : ℝ) ^ 5 := by
  have h1 : dist G H ≤ (powersetCard 5 (univ : Finset (Fin n))).card :=
    Finset.card_le_card fun e he =>
      mem_powersetCard.2 ⟨subset_univ _, (diffGraph G H).card_eq_five e he⟩
  rw [card_powersetCard, Finset.card_univ, Fintype.card_fin] at h1
  exact_mod_cast h1.trans (Nat.choose_le_pow n 5)

theorem eq_of_dist_eq_zero {G H : FiveGraph (Fin n)} (h : dist G H = 0) : G = H :=
  FiveGraph.ext (symmDiff_eq_bot.1 (Finset.card_eq_zero.1 h))

/-- Theorem 4.2. The density bound is not needed. -/
theorem linearStability_of (_h1 : DensityBound) (h2 : Stability) (h3 : LocalComparison) :
    LinearStability := by
  obtain ⟨ε, hε, c, hc, C₀, n₁, h3⟩ := h3
  obtain ⟨δ, hδ, n₂, h2⟩ := h2 ε hε
  obtain ⟨n₃, hn₃⟩ := Filter.eventually_atTop.1
    (tendsto_exOddMax.eventually (lt_mem_nhds (show 40 / 81 - δ / 2 < (40 / 81 : ℝ) by linarith)))
  refine ⟨max (max n₁ n₂) (max n₃ 1), max (1 / c) (240 / δ), fun n hn G hG => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn3 : n₃ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn4 : 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn4
  rcases le_or_gt ((40 / 81 - δ) * (n : ℝ) ^ 5) (120 * (G.edges.card : ℝ)) with h | h
  · obtain ⟨A, hA1, hA2⟩ := h2 n hn2 G hG h
    obtain ⟨A', -, hA'⟩ := h3 n hn1 G hG A hA1 hA2
    refine ⟨A', ?_⟩
    have hle : ((odd A').edges.card : ℝ) ≤ exOddMax n := by exact_mod_cast card_odd_le_max A'
    have hd : c * (dist G (odd A') : ℝ) ≤ exOddMax n - G.edges.card := by linarith
    have hnn : (0 : ℝ) ≤ exOddMax n - G.edges.card := le_trans (by positivity) hd
    calc (dist G (odd A') : ℝ) ≤ 1 / c * (exOddMax n - G.edges.card) := by
          rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc]; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
  · refine ⟨∅, ?_⟩
    have h5 : (0 : ℝ) < (n : ℝ) ^ 5 := by positivity
    have hlow := hn₃ n hn3
    rw [lt_div_iff₀ h5] at hlow
    have hd : δ / 240 * (n : ℝ) ^ 5 ≤ exOddMax n - G.edges.card := by nlinarith
    have hnn : (0 : ℝ) ≤ exOddMax n - G.edges.card := le_trans (by positivity) hd
    calc (dist G (odd ∅) : ℝ) ≤ (n : ℝ) ^ 5 := dist_le_pow _ _
      _ = 240 / δ * (δ / 240 * (n : ℝ) ^ 5) := by field_simp
      _ ≤ 240 / δ * (exOddMax n - G.edges.card) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hnn

/-- The 5-graph without edges. -/
def emptyGraph (n : ℕ) : FiveGraph (Fin n) where
  edges := ∅
  card_eq_five := fun e he => by simp at he

/-- Theorem 1.2. -/
theorem exactMaximum_of (h : LinearStability) : ExactMaximum := by
  obtain ⟨n₀, C, h⟩ := h
  refine ⟨max n₀ 45, fun n hn G hG => ?_⟩
  have hn0 : n₀ ≤ n := (le_max_left _ _).trans hn
  have hn45 : 45 ≤ n := (le_max_right _ _).trans hn
  rw [← exOddMax_eq hn45]
  obtain ⟨A, hA⟩ := h n hn0 G hG
  have hd0 : (0 : ℝ) ≤ dist G (odd A) := Nat.cast_nonneg _
  have hle : G.edges.card ≤ exOddMax n := by
    by_contra hcon
    rw [not_le] at hcon
    have hcon' : (exOddMax n : ℝ) < G.edges.card := by exact_mod_cast hcon
    -- `C ≥ 0` follows from the 5-graph without edges
    obtain ⟨B, hB⟩ := h n hn0 (emptyGraph n) (fun T _ e he => by simp [emptyGraph] at he)
    have hB0 : (0 : ℝ) ≤ dist (emptyGraph n) (odd B) := Nat.cast_nonneg _
    have hpos : (0 : ℝ) < exOddMax n := by
      have h0 := exOdd_lt_opt hn45 (Nat.zero_le n) (by omega)
      rw [← exOddMax_eq hn45] at h0
      exact_mod_cast (Nat.zero_le _).trans_lt h0
    have hC : 0 ≤ C := by
      have : (0 : ℝ) ≤ C * exOddMax n := by simpa [emptyGraph] using hB0.trans hB
      exact nonneg_of_mul_nonneg_left this hpos
    have hz : (dist G (odd A) : ℝ) ≤ 0 :=
      hA.trans (mul_nonpos_of_nonneg_of_nonpos hC (by linarith))
    have hz' : dist G (odd A) = 0 := by exact_mod_cast le_antisymm hz hd0
    rw [eq_of_dist_eq_zero hz'] at hcon
    exact absurd (card_odd_le_max A) (not_le.2 hcon)
  refine ⟨hle, fun heq => ⟨A, ?_⟩⟩
  have hz' : dist G (odd A) = 0 := by
    rw [heq, sub_self, mul_zero] at hA
    exact_mod_cast le_antisymm hA hd0
  have hGA := eq_of_dist_eq_zero hz'
  refine ⟨?_, hGA⟩
  rw [hGA, cardOdd n A] at heq
  exact (optimalSplit n hn45 A.card (by simpa using Finset.card_le_univ A)).1 heq

/-! ### The Turán density -/

theorem exOddMax_le_exMax (n : ℕ) : exOddMax n ≤ exMax n := by
  classical
  refine Finset.sup_le fun m hm => ?_
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := m)
    (by have := mem_range.1 hm; simp; omega)
  rw [← hA, ← cardOdd n A]
  unfold exMax
  exact Finset.le_sup (f := card) (mem_filter.2 ⟨mem_univ _, odd A, rfl, indepOdd n A⟩)

theorem exMax_le (h : DensityBound) (n : ℕ) : 120 * (exMax n : ℝ) ≤ 40 / 81 * (n : ℝ) ^ 5 := by
  classical
  have hne : exMax n = 0 ∨ ∃ G : FiveGraph (Fin n), G.IndepNbhds ∧ G.edges.card = exMax n := by
    unfold exMax
    rcases Finset.eq_empty_or_nonempty ((univ : Finset (Finset (Finset (Fin n)))).filter fun E =>
      ∃ G : FiveGraph (Fin n), G.edges = E ∧ G.IndepNbhds) with he | he
    · left; rw [he]; rfl
    · right
      obtain ⟨E, hE, hs⟩ := Finset.exists_mem_eq_sup _ he card
      obtain ⟨G, hG, hG'⟩ := (mem_filter.1 hE).2
      exact ⟨G, hG', by rw [hG]; exact hs.symm⟩
  rcases hne with h0 | ⟨G, hG, hG'⟩
  · rw [h0]; simp
  · rw [← hG']
    linarith [h n G hG]

/-- `120 (n choose 5) / n ^ 5` tends to `1`. -/
theorem tendsto_choose_five :
    Filter.Tendsto (fun n : ℕ => 120 * (n.choose 5 : ℝ) / (n : ℝ) ^ 5) Filter.atTop (nhds 1) := by
  have h := (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    positivity)).1 (isEquivalent_choose 5)
  refine h.congr fun n => ?_
  simp only [Pi.div_apply]
  have : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [this, div_div_eq_mul_div, mul_comm]

/-- Theorem 1.1, second part. -/
theorem densityLimit_of (h : DensityBound) : DensityLimit := by
  have h1 : Filter.Tendsto (fun n : ℕ => 120 * (exMax n : ℝ) / (n : ℝ) ^ 5) Filter.atTop
      (nhds (40 / 81)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_exOddMax tendsto_const_nhds
      (Filter.Eventually.of_forall fun n => ?_) ?_
    · have : (exOddMax n : ℝ) ≤ exMax n := by exact_mod_cast exOddMax_le_exMax n
      gcongr
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_le_iff₀ (by positivity)]
      exact exMax_le h n
  have h2 := h1.div tendsto_choose_five one_ne_zero
  rw [div_one] at h2
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 5] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc : (0 : ℝ) < n.choose 5 := by exact_mod_cast Nat.choose_pos hn
  simp only [Pi.div_apply]
  field_simp

end Turan5
