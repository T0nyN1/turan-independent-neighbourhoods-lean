import PowersFive.Glue
import PowersFive.Transfer
import PowersFive.Sizes.Mono

/-!
# Stability for exponents close to `1`

For a given `ε` the exponents `1 ≤ p ≤ p₁` are treated with the stability theorem for `p = 1`, where `p₁ > 1` depends on `ε`. So for the bound and for stability on
`[1, P]` it is enough to have the range statement on `[P₀, P]` for every `P₀ > 1`, with constants that may depend on `P₀`.
-/

namespace PowersFive

open Finset Powers

/-- `S_p / n ^ (4 + p) ≤ S_1 / n ^ 5` for `p ≥ 1`. -/
theorem S_div_le_one {n : ℕ} (hn : 1 ≤ n) (G : KGraph 5 (Fin n)) {p : ℝ} (hp : 1 ≤ p) : G.S p / (n : ℝ) ^ (4 + p) ≤ G.S 1 / (n : ℝ) ^ (4 + (1 : ℝ)) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ q : ℝ, G.S q / (n : ℝ) ^ (4 + q) = (∑ T ∈ (univ : Finset (Fin n)).powersetCard 4, (((G.nbhd T).card : ℝ) / n) ^ q) / (n : ℝ) ^ (4 : ℝ) := by
    intro q
    rw [KGraph.S, Real.rpow_add h0, sum_div, sum_div]
    refine sum_congr rfl fun T _ => ?_
    rw [Real.div_rpow (Nat.cast_nonneg _) h0.le, div_div, mul_comm]
  rw [key, key]
  refine div_le_div_of_nonneg_right (sum_le_sum fun T _ => ?_) (by positivity)
  have h1 : ((G.nbhd T).card : ℝ) / n ≤ 1 := by
    rw [div_le_one h0]; exact_mod_cast (card_le_univ _).trans (Fintype.card_fin n).le
  rcases (div_nonneg (Nat.cast_nonneg (G.nbhd T).card) h0.le).eq_or_lt with h2 | h2
  · rw [← h2, Real.zero_rpow (by linarith), Real.zero_rpow one_ne_zero]
  · exact Real.rpow_le_rpow_of_exponent_ge h2 h1 hp

/-- Stability for `1 ≤ p ≤ p₁`, where `p₁ > 1` depends on `ε`. -/
theorem stable_nearOne {ε : ℝ} (hε : 0 < ε) : ∃ (p₁ δ₀ : ℝ) (n₀ : ℕ), 1 < p₁ ∧ 0 < δ₀ ∧ ∀ p : ℝ, 1 ≤ p → p ≤ p₁ → ∀ n ≥ n₀, ∀ G : KGraph 5 (Fin n),
    G.IndepNbhds → (24 * lam 5 p - δ₀) * (n : ℝ) ^ (4 + p) ≤ 24 * G.S p →
      ∃ A : Finset (Fin n), (dist G (odd 5 A) : ℝ) ≤ ε * (n : ℝ) ^ 5 ∧ ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 → F 5 p α = lam 5 p → |ratio A - α| ≤ ε := by
  obtain ⟨δ, n₀, hδ, h⟩ := stableOne (ε / 2) (by linarith)
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → ℝ, IsSplit β := by
    refine ⟨fun p => if hp : 1 ≤ p then (splitFive.1 p hp).choose else 0, fun p hp => ?_⟩
    simp only [dite_eq_left hp]; exact (splitFive.1 p hp).choose_spec.1
  obtain ⟨h1, h2, -⟩ := splitFive.2 β hβ
  have c1 : ∀ᶠ p in nhdsWithin (1 : ℝ) (Set.Ici 1), |β p - 2 / 3| < ε / 2 := by
    have := (h2 1 (Set.mem_Ici.2 le_rfl)).eventually (Metric.ball_mem_nhds _ (show 0 < ε / 2 by linarith))
    simpa [Real.dist_eq, h1] using this
  have c2 : ∀ᶠ p in nhdsWithin (1 : ℝ) (Set.Ici 1), 24 * F 5 1 (2 / 3) - δ / 2 < 24 * F 5 p (2 / 3) := by
    have hc : ContinuousAt (fun p : ℝ => 24 * F 5 p (2 / 3)) 1 := by
      have e : (fun p : ℝ => 24 * F 5 p (2 / 3)) =ᶠ[nhds 1] fun p : ℝ => 40 / 81 * (2 / 3 : ℝ) ^ p + 40 / 81 * (1 / 3 : ℝ) ^ p := by
        filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with p hp
        have o1 : ¬ Odd 2 := by decide
        have o2 : Odd 3 := by decide
        have o3 : ¬ Odd 4 := by decide
        norm_num [F, g, sum_range_succ, Nat.factorial, o1, o2, o3, Real.zero_rpow hp.ne']
        ring
      exact ContinuousAt.congr (by fun_prop (disch := norm_num)) e.symm
    exact (hc.eventually (lt_mem_nhds (by linarith))).filter_mono nhdsWithin_le_nhds
  obtain ⟨p₁, hp₁, hP⟩ : ∃ p₁ : ℝ, 1 < p₁ ∧ ∀ p : ℝ, 1 ≤ p → p ≤ p₁ → |β p - 2 / 3| < ε / 2 ∧ 24 * F 5 1 (2 / 3) - δ / 2 < 24 * F 5 p (2 / 3) := by
    obtain ⟨u, hu, hs⟩ := (mem_nhdsGE_iff_exists_Icc_subset).1 (c1.and c2)
    exact ⟨u, hu, fun p hp hp' => hs ⟨hp, hp'⟩⟩
  refine ⟨p₁, δ / 2, max n₀ 1, hp₁, by linarith, fun p hp hp' n hn G hG hS => ?_⟩
  obtain ⟨e1, e2⟩ := hP p hp hp'
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hF : F 5 1 (2 / 3) = lam 5 1 := by
    have := Tr.F_one (2 / 3); have := Tr.lam_one; norm_num at *; linarith
  have hlam : F 5 p (2 / 3) ≤ lam 5 p := F_le_lam (k := 5) (by linarith) ⟨by norm_num, by norm_num⟩
  have hS1 : (24 * lam 5 1 - δ) * (n : ℝ) ^ (4 + (1 : ℝ)) ≤ 24 * G.S 1 := by
    have g1 := S_div_le_one hn1 G hp
    have g2 : 24 * lam 5 p - δ / 2 ≤ 24 * (G.S p / (n : ℝ) ^ (4 + p)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; exact hS
    have g3 : 24 * lam 5 1 - δ ≤ 24 * G.S 1 / (n : ℝ) ^ (4 + (1 : ℝ)) := by rw [mul_div_assoc]; linarith
    exact (le_div_iff₀ (by positivity)).1 g3
  obtain ⟨A, hA1, hA2⟩ := h 1 rfl n ((le_max_left _ _).trans hn) G hG hS1
  refine ⟨A, hA1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), fun α hα hα' => ?_⟩
  have f1 := hA2 (2 / 3) ⟨by norm_num, by norm_num⟩ hF
  have f2 : α = β p := (splitFive.1 p hp).unique ⟨hα, fun a ha => by rw [hα']; exact F_le_lam (by linarith) ha⟩ (hβ p hp)
  calc |ratio A - α| ≤ |ratio A - 2 / 3| + |2 / 3 - α| := abs_sub_le _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add f1 (by rw [f2, abs_sub_comm]; exact e1.le)
    _ = ε := by ring

/-- the pairs with `P₀ ≤ p ≤ P` -/
def Strip (P₀ P : ℝ) : Set (ℝ × ℝ) := {q | P₀ ≤ q.1 ∧ q.1 ≤ P ∧ 0 < q.2 ∧ q.2 ≤ 1}

/-- The bound on `[1, P]` from the range statements on `[P₀, P]`, `P₀ > 1`. -/
theorem bound_of_strips {P : ℝ} (h : ∀ P₀ : ℝ, 1 < P₀ → P₀ ≤ P → RangeOn (Strip P₀ P)) {p : ℝ} (hp : 1 ≤ p) (hpP : p ≤ P) : FiveBoundAt p := by
  rcases hp.eq_or_lt with rfl | hp'
  · exact boundOne
  · exact boundOf p _ hp (h p hp' hpP) fun a h1 h2 => ⟨le_rfl, hpP, h1, h2⟩

/-- Stability on `[1, P]` from the range statements on `[P₀, P]`, `P₀ > 1`. -/
theorem stable_of_strips {P : ℝ} (h : ∀ P₀ : ℝ, 1 < P₀ → P₀ ≤ P → RangeOn (Strip P₀ P)) : StableOn (Set.Icc 1 P) := by
  intro ε hε
  obtain ⟨p₁, δ, n₀, hp₁, hδ, h1⟩ := stable_nearOne hε
  rcases le_total p₁ P with hP | hP
  · obtain ⟨δ', n₀', hδ', h2⟩ := stableOf p₁ P _ hp₁.le (h p₁ hp₁ hP) (fun p a h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩) ε hε
    refine ⟨min δ δ', max n₀ n₀', lt_min hδ hδ', fun p hp n hn G hG hS => ?_⟩
    have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ (4 + p) := by positivity
    rcases le_total p p₁ with hpp | hpp
    · exact h1 p hp.1 hpp n ((le_max_left _ _).trans hn) G hG ((mul_le_mul_of_nonneg_right (by linarith [min_le_left δ δ']) hn0).trans hS)
    · exact h2 p ⟨hpp, hp.2⟩ n ((le_max_right _ _).trans hn) G hG ((mul_le_mul_of_nonneg_right (by linarith [min_le_right δ δ']) hn0).trans hS)
  · exact ⟨δ, n₀, hδ, fun p hp => h1 p hp.1 (hp.2.trans hP)⟩

end PowersFive
