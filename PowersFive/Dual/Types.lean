import PowersFive.Dual.Defs
import PowersFive.Dual.Tuple

/-!
# Words and types for four atoms
-/

namespace PowersFive.Dual

open Finset Powers

theorem tys_nodup : tys.Nodup := by decide +kernel

theorem cnt_mem_tys (w : Fin 4 → Fin 4) : cnt w ∈ tys := by
  revert w; decide +kernel

theorem card_words : ∀ τ ∈ tys, (univ.filter fun w : Fin 4 → Fin 4 => cnt w = τ).card = mult τ := by decide +kernel

theorem prod_word (u : Fin 4 → ℝ) (w : Fin 4 → Fin 4) : ∏ j, u (w j) = ∏ i, u i ^ cnt w i := by
  rw [← prod_fiberwise_of_maps_to (s := (univ : Finset (Fin 4))) (t := (univ : Finset (Fin 4))) (g := w) (fun j _ => mem_univ _)]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_congr rfl fun j hj => by rw [(mem_filter.1 hj).2], prod_const]
  rfl

/-- A sum over the words of a function of the type. -/
theorem sum_words (u : Fin 4 → ℝ) (M : (Fin 4 → ℕ) → ℝ) :
    ∑ w : Fin 4 → Fin 4, (∏ j, u (w j)) * M (cnt w) = (tys.map fun τ => (mult τ : ℝ) * (∏ i, u i ^ τ i) * M τ).sum := by
  rw [← List.sum_toFinset _ tys_nodup, ← sum_fiberwise_of_maps_to (s := (univ : Finset (Fin 4 → Fin 4))) (t := tys.toFinset) (g := fun w => cnt w)
    (fun w _ => List.mem_toFinset.2 (cnt_mem_tys w))]
  refine sum_congr rfl fun τ hτ => ?_
  rw [sum_congr rfl fun w hw => by rw [prod_word, (mem_filter.1 hw).2], sum_const, nsmul_eq_mul, card_words τ (List.mem_toFinset.1 hτ)]
  ring

/-! ## Edges -/

/-- How often `i` occurs in a word of length five. -/
def cntE (x : Fin 5 → Fin 4) (i : Fin 4) : ℕ := (univ.filter fun j => x j = i).card

theorem cntE_mem : ∀ x : Fin 5 → Fin 4, (∀ j, x j = 0 ∨ x j = 1) ∨ (∀ j, x j = 0 ∨ x j = 2) ∨ cntE x ∈ etys := by decide +kernel

theorem cnt_succAbove (x : Fin 5 → Fin 4) (j : Fin 5) : cnt (fun i => x (j.succAbove i)) = pred (cntE x) (x j) := by
  funext i
  have h : cntE x i = (if x j = i then 1 else 0) + cnt (fun i => x (j.succAbove i)) i := by
    unfold cntE cnt
    rw [card_filter, card_filter, Fin.sum_univ_succAbove _ j]
  unfold pred
  split_ifs with h1
  · rw [h, ite_eq_left h1.symm]; omega
  · rw [h, ite_eq_right fun h2 => h1 h2.symm]; omega

/-- The condition for an edge depends only on its type. -/
theorem sum_edge_word (Lam : (Fin 4 → ℕ) → Fin 4 → ℝ) (x : Fin 5 → Fin 4) :
    ∑ j : Fin 5, Lam (cnt fun i => x (j.succAbove i)) (x j) = ∑ i, (cntE x i : ℝ) * Lam (pred (cntE x) i) i := by
  rw [← sum_fiberwise_of_maps_to (s := (univ : Finset (Fin 5))) (t := (univ : Finset (Fin 4))) (g := x) (fun j _ => mem_univ _)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl fun j hj => by rw [cnt_succAbove, (mem_filter.1 hj).2], sum_const, nsmul_eq_mul]
  rfl

end PowersFive.Dual
