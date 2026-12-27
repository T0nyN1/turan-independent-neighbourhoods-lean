import Powers.Local

/-!
# Theorem 8.3 (local comparison), the complete statement

The main lemma is `Local.local_parts_full` in `Powers/Local.lean`: the same conclusions for all partitions whose parts have at least `2 β n`
vertices, without the maximiser of `F_{4,p}`.
-/

namespace Powers

open Finset

/-- Theorem 8.3. The hypotheses are those of `LocalFour`: `|A| / n` is close to the maximiser of `F_{4,p}` on `[1/2, 1]`, and `G` is close to
the odd 4-graph of `A`. There is one set `R` such that
* few vertices change their part: `|A Δ R| ≤ C |G Δ O_A| / n ^ 3`;
* the gain is linear: `S_p(O_R) - S_p(G) ≥ c n ^ (p - 1) |G Δ O_R|`;
* if some edge of `G` is not an edge of `O_R`, the gain is at least `c n ^ p`.
The constants depend only on `P`. -/
def LocalFourFull : Prop :=
  ∀ P : ℝ, 1 ≤ P → ∃ (ε c C : ℝ) (n₀ : ℕ), 0 < ε ∧ 0 < c ∧ 0 < C ∧ ∀ p : ℝ, 1 ≤ p → p ≤ P → ∀ n ≥ n₀,
    ∀ (G : KGraph 4 (Fin n)) (A : Finset (Fin n)), G.IndepNbhds →
      (∀ α : ℝ, α ∈ Set.Icc (1 / 2 : ℝ) 1 → F 4 p α = lam 4 p → |ratio A - α| ≤ ε) → (dist G (odd 4 A) : ℝ) ≤ ε * (n : ℝ) ^ 4 →
        ∃ R : Finset (Fin n), ((symmDiff A R).card : ℝ) ≤ C * (dist G (odd 4 A) : ℝ) / (n : ℝ) ^ 3 ∧
          c * (n : ℝ) ^ (p - 1) * (dist G (odd 4 R) : ℝ) ≤ (odd 4 R).S p - G.S p ∧
          (¬ G.edges ⊆ (odd 4 R).edges → c * (n : ℝ) ^ p ≤ (odd 4 R).S p - G.S p)

/-- Theorem 8.3. -/
theorem localFourFull : LocalFourFull := by
  intro P hP
  obtain ⟨β, hβ0, hβ1, hβ⟩ := Local.parts_large hP
  obtain ⟨ε, c, C, n₀, hε, hc, hC, h⟩ := Local.local_parts_full hP hβ0 hβ1
  refine ⟨min ε β, c, C, n₀ + 1, lt_min hε hβ0, hc, hC, fun p hp hpP n hn G A hG hα hd => ?_⟩
  obtain ⟨h1, h2⟩ := hβ p hp hpP n (by omega) A fun α h1 h2 => (hα α h1 h2).trans (min_le_right _ _)
  exact h p hp hpP n (by omega) G A hG h1 h2 (hd.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))

end Powers
