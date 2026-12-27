import PowersFive.Local.Basic
import Turan5.Local.Close

/-!
# Local comparison for 5-graphs: missing sets that are counted four times

`Bad` is a family of 4-sets with three vertices in `A` and one vertex in `B`. If every member of `Bad` lies in many members of a 5-graph `D`, but every
vertex of `B` lies in few members of `D` with four vertices in `A`, then few edges of `D` contain four members of `Bad`: for a vertex `z` of `B` this is a
bound for the number of tetrahedra in a sparse 3-graph on `A` (`Turan5.Local.few_K4`).
-/

namespace PowersFive.Local

open Finset Powers
open scoped Turan5.Local

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem erase_last {a b c d e : V} (h : ({a, b, c, d, e} : Finset V).card = 5) : ({a, b, c, d, e} : Finset V).erase e = {a, b, c, d} := by
  have h1 : ({a, b, c, d, e} : Finset V) = insert e {a, b, c, d} := by
    ext x; simp only [mem_insert, mem_singleton]; tauto
  have h2 : e ∉ ({a, b, c, d} : Finset V) := by
    intro h3
    rw [h1, insert_eq_of_mem h3] at h
    have : ({a, b, c, d} : Finset V).card ≤ 4 := card_le_four
    omega
  rw [h1, erase_insert h2]

omit [Fintype V] in
theorem perm1 {a b c d e : V} : ({a, b, c, d, e} : Finset V) = {a, b, c, e, d} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

omit [Fintype V] in
theorem perm2 {a b c d e : V} : ({a, b, c, d, e} : Finset V) = {a, b, d, e, c} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

omit [Fintype V] in
theorem perm3 {a b c d e : V} : ({a, b, c, d, e} : Finset V) = {a, c, d, e, b} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

theorem four_bad {A B : Finset V} (hAB : Disjoint A B) (Bad : Finset (Finset V)) (D : KGraph 5 V) {n σ μ k : ℝ} (hn : 0 < n) (hσ : 0 < σ)
    (hBad : ∀ T ∈ Bad, T.card = 4 ∧ (T ∩ A).card = 3 ∧ (T ∩ B).card = 1) (hk : n / 4 ≤ k) (hμ : 48 * μ ≤ σ ^ 3)
    (h1 : ∀ T ∈ Bad, k ≤ (D.nbhd T ∩ A).card)
    (h2 : ∀ z ∈ B, (((A.powersetCard 4).filter fun Q => insert z Q ∈ D.edges).card : ℝ) ≤ μ * n ^ 4) :
    ((D.edges.filter fun e => (e ∩ A).card = 4 ∧ (e ∩ B).card = 1 ∧ ∀ v ∈ e ∩ A, e.erase v ∈ Bad).card : ℝ) ≤ σ * n * Bad.card := by
  have hd := Finset.disjoint_left.1 hAB
  set h : V → ℝ := fun z => ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, χ[({z, p, q, r} : Finset V) ∈ Bad] with hh
  have h0 : ∀ z, 0 ≤ h z := fun z => sum_nonneg fun p _ => sum_nonneg fun q _ => sum_nonneg fun r _ => Turan5.Local.chi_nonneg _
  have hsum : ∑ z ∈ B, h z = 6 * Bad.card := by
    have := Turan5.Local.count31 hAB Bad fun e he => (hBad e he).1
    rw [hh, this]
    congr 3
    ext T
    rw [Turan5.Local.mem_typ]
    exact ⟨fun h => h.1, fun h => ⟨h, (hBad T h).2⟩⟩
  -- few bad 4-sets through each vertex of `B`
  have hsmall : ∀ z ∈ B, h z ≤ 2 * σ ^ 3 * n ^ 3 := by
    intro z hz
    have hzA : z ∉ A := fun h => hd h hz
    set F := (A.powersetCard 4).filter fun Q => insert z Q ∈ D.edges with hF
    have e1 : ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[({z, p, q, r, s} : Finset V) ∈ D.edges] ≤ 24 * F.card := by
      have := Turan5.Local.count40 hAB F fun e he => (mem_powersetCard.1 (mem_filter.1 he).1).2
      have e2 : ((Turan5.Local.typ A B F 4 0).card : ℝ) ≤ F.card := by exact_mod_cast card_le_card (filter_subset _ _)
      refine le_trans (le_of_eq ?_) (this.le.trans (by linarith))
      refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => sum_congr rfl fun r hr => sum_congr rfl fun s hs => ?_
      refine Turan5.Local.chi_congr ⟨fun he => mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, ?_⟩, he⟩, fun he => (mem_filter.1 he).2⟩
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      · have h5 := D.card_eq _ he
        have h6 := card_insert_le z ({p, q, r, s} : Finset V)
        have h7 : ({p, q, r, s} : Finset V).card ≤ 4 := card_le_four
        omega
    have e2 : k * h z ≤ ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[({z, p, q, r, s} : Finset V) ∈ D.edges] := by
      rw [hh]
      simp only [mul_sum]
      refine sum_le_sum fun p hp => sum_le_sum fun q hq => sum_le_sum fun r hr => ?_
      by_cases hb : ({z, p, q, r} : Finset V) ∈ Bad
      · rw [ite_eq_left hb, mul_one]
        refine (h1 _ hb).trans (le_of_eq ?_)
        rw [Turan5.Local.sum_chi]
        congr 2
        ext s
        rw [mem_inter, mem_nbhd, mem_filter]
        have : insert s ({z, p, q, r} : Finset V) = {z, p, q, r, s} := by
          ext x; simp only [mem_insert, mem_singleton]; tauto
        rw [this]; tauto
      · rw [ite_eq_right hb, mul_zero]
        exact sum_nonneg fun s _ => Turan5.Local.chi_nonneg _
    have e3 := h2 z hz
    have e4 : n / 4 * h z ≤ n / 4 * (2 * σ ^ 3 * n ^ 3) := by
      have e5 := mul_le_mul_of_nonneg_right hk (h0 z)
      have e6 := mul_le_mul_of_nonneg_right hμ (by positivity : 0 ≤ n ^ 4)
      have e7 : n / 4 * (2 * σ ^ 3 * n ^ 3) = σ ^ 3 * n ^ 4 / 2 := by ring
      rw [e7]; linarith
    exact le_of_mul_le_mul_left e4 (by positivity)
  set F := D.edges.filter fun e => (e ∩ A).card = 4 ∧ (e ∩ B).card = 1 ∧ ∀ v ∈ e ∩ A, e.erase v ∈ Bad with hF
  have c1 := Turan5.Local.count41 hAB F fun e he => D.card_eq e (mem_filter.1 he).1
  have c2 : Turan5.Local.typ A B F 4 1 = F := by
    ext e
    rw [Turan5.Local.mem_typ]
    exact ⟨fun h => h.1, fun h => ⟨h, (mem_filter.1 h).2.1, (mem_filter.1 h).2.2.1⟩⟩
  rw [c2] at c1
  have hsn : 0 < σ * n := by positivity
  have c3 : ∀ z ∈ B, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[({z, p, q, r, s} : Finset V) ∈ F] ≤ 4 * (σ * n) * h z := by
    intro z hz
    have hzA : z ∉ A := fun h => hd h hz
    have k4 := Turan5.Local.few_K4 A (fun p q r => ({z, p, q, r} : Finset V) ∈ Bad) (fun p q r hb => by
      convert hb using 1
      ext x; simp only [mem_insert, mem_singleton]; tauto) hsn
    have k5 : (h z / (σ * n)) ^ 2 ≤ 2 * (σ * n) * h z := by
      have e1 : (h z / (σ * n)) ^ 2 = h z / (σ * n) ^ 2 * h z := by field_simp
      rw [e1]
      refine mul_le_mul_of_nonneg_right ?_ (h0 z)
      rw [div_le_iff₀ (by positivity)]
      refine (hsmall z hz).trans (le_of_eq ?_)
      ring
    refine le_trans ?_ (k4.trans (by
      change 2 * (σ * n) * h z + (h z / (σ * n)) ^ 2 ≤ _
      linarith))
    refine sum_le_sum fun p hp => sum_le_sum fun q hq => sum_le_sum fun r hr => sum_le_sum fun s hs => ?_
    refine Turan5.Local.chi_mono fun he => ?_
    obtain ⟨h3, h4, h5, h6⟩ := mem_filter.1 he
    have h7 := D.card_eq _ h3
    have er : ∀ w ∈ A, w ∈ ({z, p, q, r, s} : Finset V) → ({z, p, q, r, s} : Finset V).erase w ∈ Bad := fun w hw hw' =>
      h6 w (mem_inter.2 ⟨hw', hw⟩)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := er s hs (by simp)
      rwa [erase_last h7] at this
    · have := er r hr (by simp)
      rw [perm1] at this h7
      rwa [erase_last h7] at this
    · have := er q hq (by simp)
      rw [perm2] at this h7
      rwa [erase_last h7] at this
    · have := er p hp (by simp)
      rw [perm3] at this h7
      rwa [erase_last h7] at this
  have c4 := sum_le_sum c3
  rw [c1, ← mul_sum, hsum] at c4
  linarith

end PowersFive.Local
