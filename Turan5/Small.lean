import Turan5.Small.Cover

/-!
# Lemma 3.12: a maximum independent set has weight larger than `0.52`

As in the paper, `A'` is a neighbourhood of maximum weight and `I'` a neighbourhood that maximises
`κ' μ(I' ∩ A') + μ(I' \ A')`. One projection with two rows and without prices gives `40 / 81 - η ≤ form + 20 η`, and the
certificate gives `form ≤ 40 / 81 - 1 / 2000`.
-/

namespace Turan5.Small

open Finset

-- Otherwise `whnf` tries to evaluate the sum over all patterns.
attribute [local irreducible] formVal

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `J` is at most the weight of a heaviest neighbourhood of a `4`-set. -/
theorem J_le_of_nbhd (G : FiveGraph V) {μ : V → ℝ} (h0 : ∀ v, 0 ≤ μ v) (h1 : ∑ v, μ v = 1) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ T : Finset V, T.card = 4 → wt μ (G.nbhd T) ≤ R) : G.J μ ≤ R := by
  rw [G.J_eq_sum_nbhd, ← one_mul R, ← sum_prod_weights h1 4, Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => h0 _)
  by_cases hc : (univ.image t).card = 4
  · exact h _ hc
  · rw [nbhd_image_eq_empty G t hc]
    simpa [wt] using hR

/-- One projection without prices: if a neighbourhood `A'` has maximum weight, then for some `u` with
`u₀ + u₁ = μ(A')` the forms of all leaves with the slope `k / 1000` are at least `40 / 81 - 21 η`. -/
theorem exists_vector (G : FiveGraph V) (μ : V → ℝ) {η : ℝ} (hC : Near G μ η) {T0 : Finset V} (hT0 : T0.card = 4)
    (hmax : ∀ T : Finset V, T.card = 4 → wt μ (G.nbhd T) ≤ wt μ (G.nbhd T0)) (k : ℕ) :
    ∃ u : Fin 4 → ℝ, (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1 ∧ u 0 + u 1 = wt μ (G.nbhd T0) ∧
      ∀ L : Leaf, L.k = k → (∀ i, |L.om i| ≤ 10) → 40 / 81 - 21 * η ≤ formVal L.coef u := by
  have hμ : ∀ v, 0 ≤ μ v := fun v => (hC.weight.pos v).le
  set A := G.nbhd T0 with hA
  set κ : ℝ := (k : ℝ) / 1000 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  let g : V → ℝ := fun v => if v ∈ A then κ else 1
  have hg : ∀ v, 0 ≤ g v := fun v => by simp only [g]; split_ifs <;> [exact hκ0; norm_num]
  obtain ⟨T1, hT1, hmax1⟩ := Finset.exists_max_image ((univ : Finset V).powersetCard 4)
    (fun T => ∑ v ∈ G.nbhd T, μ v * g v) ⟨T0, mem_powersetCard.2 ⟨subset_univ _, hT0⟩⟩
  set I := G.nbhd T1 with hI
  have b1 : ∑ i, be κ 0 i * atomVec μ A I i = wt μ A := by
    unfold atomVec wt
    rw [sum_atomWt, ← Finset.sum_filter_add_sum_filter_not univ (fun v => v ∈ A), Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_eq_zero (s := univ.filter fun v => ¬ v ∈ A), add_zero]
    · refine Finset.sum_congr rfl fun v hv => ?_
      by_cases h : v ∈ I <;> simp [atom, hv, h, be]
    · intro v hv
      by_cases h : v ∈ I <;> simp [atom, (mem_filter.1 hv).2, h, be]
  have b2 : ∑ i, be κ 1 i * atomVec μ A I i = ∑ v ∈ I, μ v * g v := by
    unfold atomVec
    rw [sum_atomWt, ← Finset.sum_filter_add_sum_filter_not univ (fun v => v ∈ I), Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_eq_zero (s := univ.filter fun v => ¬ v ∈ I), add_zero]
    · refine Finset.sum_congr rfl fun v hv => ?_
      by_cases h : v ∈ A <;> simp [atom, hv, h, be, g]
    · intro v hv
      by_cases h : v ∈ A <;> simp [atom, (mem_filter.1 hv).2, h, be]
  have a1 : ∀ N, ∑ i, al κ 0 i * atomWt μ A I N i = wt μ N := by
    intro N
    rw [sum_atomWt]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : v ∈ A <;> by_cases h' : v ∈ I <;> simp [atom, h, h', al]
  have a2 : ∀ N, ∑ i, al κ 1 i * atomWt μ A I N i = ∑ v ∈ N, μ v * g v := by
    intro N
    rw [sum_atomWt]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : v ∈ A <;> by_cases h' : v ∈ I <;> simp [atom, h, h', al, g]
  refine ⟨atomVec μ A I, atomVec_nonneg hμ A I, by rw [sum_atomVec, hC.weight.sum_one], ?_, ?_⟩
  · rw [← b1]
    simp [Fin.sum_univ_four, be]
  · intro L hL hω
    have h := projectionBound V G μ A I (Fin 2) (al κ) (be κ) L.om L.xi (fun _ => 0) 1 10 η hC
      (hC.nbhds T0 hT0) (hC.nbhds T1 (mem_powersetCard.1 hT1).2) hω L.xi_nonneg L.xi_symm
      (by
        intro ρ T hT
        fin_cases ρ
        · exact (a1 _).trans_le ((hmax T hT).trans_eq b1.symm)
        · exact (a2 _).trans_le ((hmax1 T (mem_powersetCard.2 ⟨subset_univ _, hT⟩)).trans_eq b2.symm))
      (by
        intro ρ
        fin_cases ρ
        · exact (Finset.sum_nonneg fun v _ => hμ v : 0 ≤ wt μ A).trans_eq b1.symm
        · exact (Finset.sum_nonneg fun v _ => mul_nonneg (hμ v) (hg v)).trans_eq b2.symm)
    simp only [mul_zero, add_zero, one_mul] at h
    have h1 := hC.le_min_mul A
    unfold Leaf.coef
    rw [hL]
    linarith

end Turan5.Small

namespace Turan5

open Finset

attribute [local irreducible] formVal

/-- Lemma 3.12, with the error `η ≤ 10 ^ (-12)`. -/
theorem stepSmall : StepSmall := by
  intro V _ _ G μ A η hC hη hM
  by_contra hcon
  rw [not_lt] at hcon
  have hμ : ∀ v, 0 ≤ μ v := fun v => (hC.weight.pos v).le
  rcases ((univ : Finset V).powersetCard 4).eq_empty_or_nonempty with he | hne
  · have := Small.J_le_of_nbhd G hμ hC.weight.sum_one le_rfl fun T hT =>
      absurd (mem_powersetCard.2 ⟨subset_univ T, hT⟩) (he ▸ notMem_empty T)
    have := hC.large.trans this
    norm_num at this hη
    linarith
  · obtain ⟨T0, hT0, hmax⟩ := Finset.exists_max_image _ (fun T => wt μ (G.nbhd T)) hne
    have hT0 := (mem_powersetCard.1 hT0).2
    have hmax : ∀ T : Finset V, T.card = 4 → wt μ (G.nbhd T) ≤ wt μ (G.nbhd T0) :=
      fun T hT => hmax T (mem_powersetCard.2 ⟨subset_univ T, hT⟩)
    have h1 : 40 / 81 - η ≤ wt μ (G.nbhd T0) := hC.large.trans
      (Small.J_le_of_nbhd G hμ hC.weight.sum_one (Finset.sum_nonneg fun v _ => hμ v) hmax)
    have h2 : wt μ (G.nbhd T0) ≤ 52 / 100 := (hM.2 _ (hC.nbhds T0 hT0)).trans hcon
    have hη' : η ≤ 1 / 1000000 := hη.trans (by norm_num)
    rcases le_total (wt μ (G.nbhd T0)) (51 / 100) with h | h
    · obtain ⟨u, hu0, hu1, hu, hL⟩ := Small.exists_vector G μ hC hT0 hmax 650
      obtain ⟨L, hk, hω, hle⟩ := Small.cover_low hu0 hu1 (by rw [hu]; linarith) (by rw [hu]; exact h)
      have := (hL L hk hω).trans hle
      linarith
    · obtain ⟨u, hu0, hu1, hu, hL⟩ := Small.exists_vector G μ hC hT0 hmax 860
      obtain ⟨L, hk, hω, hle⟩ := Small.cover_high hu0 hu1 (by rw [hu]; exact h) (by rw [hu]; exact h2)
      have := (hL L hk hω).trans hle
      linarith

end Turan5
