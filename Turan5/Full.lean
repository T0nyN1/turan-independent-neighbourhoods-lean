import Turan5.Stable

/-!
# Theorem 1.2 as it is stated in the paper

`ExactMaximum` in `Defs.lean` gives the upper bound and the uniqueness. Here the value is attained as well.
-/

namespace Turan5

open Finset

/-- `exMax` is an upper bound. -/
theorem card_le_exMax {n : ℕ} (G : FiveGraph (Fin n)) (h : G.IndepNbhds) : G.edges.card ≤ exMax n := by
  classical
  unfold exMax
  exact Finset.le_sup (f := card) (mem_filter.2 ⟨mem_univ _, G, rfl, h⟩)

/-- `exMax` is attained. -/
theorem exMax_attained (n : ℕ) : ∃ G : FiveGraph (Fin n), G.IndepNbhds ∧ G.edges.card = exMax n := by
  classical
  unfold exMax
  obtain ⟨E, hE, h⟩ := Finset.exists_mem_eq_sup
    ((univ : Finset (Finset (Finset (Fin n)))).filter fun E => ∃ G : FiveGraph (Fin n), G.edges = E ∧ G.IndepNbhds)
    ⟨∅, mem_filter.2 ⟨mem_univ _, ⟨∅, by simp⟩, rfl, by intro T _ e he; simp at he⟩⟩ card
  obtain ⟨G, rfl, hG⟩ := (mem_filter.1 hE).2
  exact ⟨G, hG, h.symm⟩

/-- Theorem 1.2: the maximum is `exOdd n ⌊(2 n + 4) / 3⌋`, and it is attained exactly by the `O(A, V \ A)` with `|A| = ⌊(2 n + 4) / 3⌋`. -/
def ExactMaximumFull : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, exMax n = exOdd n ((2 * n + 4) / 3) ∧
    ∀ G : FiveGraph (Fin n), G.IndepNbhds ∧ G.edges.card = exMax n ↔
      ∃ A : Finset (Fin n), A.card = (2 * n + 4) / 3 ∧ G = odd A

/-- `ExactMaximum` together with the number of edges of `odd A` and its independent neighbourhoods. -/
theorem exactMaximumFull_of (h : ExactMaximum) (hc : CardOdd) (hi : IndepOdd) : ExactMaximumFull := by
  obtain ⟨n₀, h⟩ := h
  refine ⟨max n₀ 2, fun n hn => ?_⟩
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hm : (2 * n + 4) / 3 ≤ (univ : Finset (Fin n)).card := by rw [card_univ, Fintype.card_fin]; omega
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq hm
  have hmax : exMax n = exOdd n ((2 * n + 4) / 3) := by
    obtain ⟨G, hG, hGc⟩ := exMax_attained n
    apply le_antisymm
    · rw [← hGc]; exact (h n hn0 G hG).1
    · rw [← hA, ← hc n A]; exact card_le_exMax _ (hi n A)
  refine ⟨hmax, fun G => ⟨fun hG => (h n hn0 G hG.1).2 (hG.2.trans hmax), ?_⟩⟩
  rintro ⟨A', hA', rfl⟩
  exact ⟨hi n A', by rw [hc n A', hA', hmax]⟩

end Turan5
