import Powers.Middle.Dual

/-!
# Equal contributions of the vertices of a subset of `A`
-/

namespace Powers.High

open Finset Powers.Mid

variable {n : ℕ} {G : KGraph 4 (Fin n)} {A : Finset (Fin n)}

/-- The triples with `j` vertices outside `A` that lie in `N`. -/
theorem card_inside (A N : Finset (Fin n)) (j : ℕ) (hj : j ≤ 3) :
    ((trip A j).filter fun T => T ⊆ N).card = (N \ A).card.choose j * (N ∩ A).card.choose (3 - j) := by
  rw [← card_powersetCard, ← card_powersetCard, ← card_product]
  refine card_bij' (fun T _ => (T \ A, T ∩ A)) (fun x _ => x.1 ∪ x.2) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [trip, mem_filter, mem_powersetCard, subset_univ, true_and, mem_product] at hT ⊢
    have h4 := Base.typ_add_card_inter A T
    refine ⟨⟨sdiff_subset_sdiff hT.2 le_rfl, hT.1.2⟩, inter_subset_inter_right hT.2, by omega⟩
  · rintro ⟨X, Y⟩ h
    simp only [trip, mem_filter, mem_powersetCard, subset_univ, true_and, mem_product] at h ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have hXA : Disjoint X A := (disjoint_sdiff_self_left (x := A) (y := N)).mono_left h1
    have h3' : Y ⊆ A := h3.trans inter_subset_right
    refine ⟨⟨?_, ?_⟩, union_subset (h1.trans sdiff_subset) (h3.trans inter_subset_left)⟩
    · rw [card_union_of_disjoint (hXA.mono_right h3')]; omega
    · unfold typ
      rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 h3', union_empty, sdiff_eq_self_of_disjoint hXA, h2]
  · intro T _; exact sdiff_union_inter T A
  · rintro ⟨X, Y⟩ h
    simp only [mem_powersetCard, mem_product] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have hXA : Disjoint X A := (disjoint_sdiff_self_left (x := A) (y := N)).mono_left h1
    have h3' : Y ⊆ A := h3.trans inter_subset_right
    simp only [Prod.mk.injEq]
    constructor
    · rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 h3', union_empty, sdiff_eq_self_of_disjoint hXA]
    · rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hXA, empty_union, inter_eq_left.2 h3']

/-- The sum of a function that is affine in the indicators of `U` and `A` over the vertices of an edge. -/
theorem sum_ind (e U A : Finset (Fin n)) (x y z : ℝ) :
    ∑ v ∈ e, (x + y * (if v ∈ U then 1 else 0) + z * (if v ∈ A then 1 else 0)) = e.card * x + y * (e ∩ U).card + z * (e ∩ A).card := by
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum, sum_boole, sum_boole, filter_mem_eq_inter, filter_mem_eq_inter]

theorem card_erase_inter {e U : Finset (Fin n)} {v : Fin n} (hv : v ∈ e) :
    (((e.erase v) ∩ U).card : ℝ) = (e ∩ U).card - (if v ∈ U then 1 else 0) := by
  rw [erase_inter]
  split_ifs with h
  · rw [card_erase_of_mem (mem_inter.2 ⟨hv, h⟩), Nat.cast_sub (card_pos.2 ⟨v, mem_inter.2 ⟨hv, h⟩⟩), Nat.cast_one]
  · rw [erase_eq_of_notMem (fun h' => h (mem_inter.1 h').2), sub_zero]

/-- The contribution of the vertices of `U ⊆ A`: every edge that contains such a vertex costs at most `(3 + p) K`, and at most
`(3 + p) (1 - δ) K` if it has one vertex outside `A`, since then one of its triples lies in `A`. -/
theorem swap (h : Setup G A) {U : Finset (Fin n)} (hU : U ⊆ A) {p K δ : ℝ} (hp : 1 ≤ p)
    (hK : ∀ T : Finset (Fin n), T.card = 3 → (((G.nbhd T).card : ℝ) / n) ^ (p - 1) ≤ K)
    (hδ : ∀ T ∈ A.powersetCard 3, (((G.nbhd T).card : ℝ) / n) ^ (p - 1) ≤ (1 - (3 + p) * δ) * K) :
    ∑ T ∈ (univ : Finset (Fin n)).powersetCard 3, (((T ∩ U).card : ℝ) * (((G.nbhd T).card : ℝ) / n) ^ p +
        p * (((G.nbhd T).card : ℝ) / n) ^ (p - 1) * (((G.nbhd T ∩ U).card : ℝ) / n)) ≤
      (3 + p) * K * (1 / 2 * ∑ T ∈ trip A 1, ((T ∩ U).card : ℝ) * ((1 - δ) * xx G A T + yy G A T) +
        ∑ T ∈ trip A 3, ((G.nbhd T ∩ U).card : ℝ) / n) := by
  have hn := h.one_le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set w : Finset (Fin n) → ℝ := fun T => (((G.nbhd T).card : ℝ) / n) ^ (p - 1) with hw
  have hw0 : ∀ T, 0 ≤ w T := fun T => by simp only [hw]; positivity
  have hpow : ∀ T : Finset (Fin n), (((G.nbhd T).card : ℝ) / n) ^ p = w T * (((G.nbhd T).card : ℝ) / n) := by
    intro T
    have h0 : (0 : ℝ) ≤ ((G.nbhd T).card : ℝ) / n := by positivity
    simp only [hw]
    conv_rhs => rw [← Real.rpow_one (((G.nbhd T).card : ℝ) / n), ← Real.rpow_mul h0, one_mul, ← Real.rpow_add_of_nonneg h0 (by linarith) zero_le_one]
    ring_nf
  let h1 : Finset (Fin n) → Fin n → ℝ := fun T v => (((T ∩ U).card : ℝ) + p * (if v ∈ U then 1 else 0)) * w T / n
  let h2 : Finset (Fin n) → Fin n → ℝ := fun T v =>
    (3 + p) * K / n * (if typ A T = 1 then 1 / 2 * ((T ∩ U).card : ℝ) * (1 - δ * (if v ∈ A then 1 else 0)) else
      if typ A T = 3 then (if v ∈ U then 1 else 0) else 0)
  have e1 : ∑ T ∈ (univ : Finset (Fin n)).powersetCard 3, (((T ∩ U).card : ℝ) * (((G.nbhd T).card : ℝ) / n) ^ p +
        p * (((G.nbhd T).card : ℝ) / n) ^ (p - 1) * (((G.nbhd T ∩ U).card : ℝ) / n)) =
      ∑ T ∈ (univ : Finset (Fin n)).powersetCard 3, ∑ v ∈ G.nbhd T, h1 T v := by
    refine sum_congr rfl fun T _ => ?_
    simp only [h1]
    rw [hpow T, ← sum_div, ← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_boole, filter_mem_eq_inter]
    simp only [hw]
    ring
  have e2 : (3 + p) * K * (1 / 2 * ∑ T ∈ trip A 1, ((T ∩ U).card : ℝ) * ((1 - δ) * xx G A T + yy G A T) +
        ∑ T ∈ trip A 3, ((G.nbhd T ∩ U).card : ℝ) / n) =
      ∑ T ∈ (univ : Finset (Fin n)).powersetCard 3, ∑ v ∈ G.nbhd T, h2 T v := by
    have e3 : ∀ T ∈ (univ : Finset (Fin n)).powersetCard 3, ∑ v ∈ G.nbhd T, h2 T v =
        (if typ A T = 1 then (3 + p) * K * (1 / 2) * (((T ∩ U).card : ℝ) * ((1 - δ) * xx G A T + yy G A T)) else 0) +
        (if typ A T = 3 then (3 + p) * K * (((G.nbhd T ∩ U).card : ℝ) / n) else 0) := by
      intro T _
      simp only [h2]
      rw [← mul_sum]
      by_cases t1 : typ A T = 1
      · have e4 : ∑ v ∈ G.nbhd T, (1 - δ * (if v ∈ A then (1 : ℝ) else 0)) = n * ((1 - δ) * xx G A T + yy G A T) := by
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum, sum_boole, filter_mem_eq_inter, codeg_split (A := A) T]
          unfold xx yy
          push_cast
          field_simp
          ring
        simp only [t1, ite_true, ← mul_sum, e4]
        norm_num
        field_simp
      · by_cases t3 : typ A T = 3
        · simp only [t3]
          norm_num
          field_simp
        · simp [t1, t3]
    rw [sum_congr rfl e3, sum_add_distrib, ← sum_filter, ← sum_filter, ← mul_sum, ← mul_sum]
    unfold trip
    ring
  rw [e1, e2]
  have c1 := sum_nbhd G (by norm_num) h1
  have c2 := sum_nbhd G (by norm_num) h2
  change ∑ T ∈ (univ : Finset (Fin n)).powersetCard 3, _ = _ at c1 c2
  rw [c1, c2]
  refine sum_le_sum fun e he => ?_
  have hc := G.card_eq e he
  have hne : typ A e ≠ 0 := by
    intro h0
    have := ne_zero h
    rw [KGraph.ne, card_eq_zero, filter_eq_empty_iff] at this
    exact this he h0
  have hK0 : 0 ≤ K := by
    obtain ⟨T₀, h3, -⟩ := h.nbhd
    exact (hw0 T₀).trans (hK T₀ (by omega))
  set q : ℝ := ((e ∩ U).card : ℝ) with hq
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  have hAc : ((e ∩ A).card : ℝ) = 4 - typ A e := by
    have := Base.typ_add_card_inter A e
    rw [hc] at this
    have : ((typ A e : ℕ) : ℝ) + (e ∩ A).card = 4 := by exact_mod_cast this
    linarith
  -- the left side
  have L : ∑ v ∈ e, h1 (e.erase v) v ≤ (3 + p) * K / n * (q * (1 - δ * (if typ A e = 1 then 1 else 0))) := by
    by_cases t1 : typ A e = 1
    · have b : ∀ v ∈ e, h1 (e.erase v) v ≤ K / n * (q * (1 - (3 + p) * δ)) +
          K / n * (p - 1) * (if v ∈ U then 1 else 0) + K / n * (q * ((3 + p) * δ)) * (if v ∈ A then 1 else 0) := by
        intro v hv
        have hcT : (e.erase v).card = 3 := by rw [card_erase_of_mem hv, hc]
        simp only [h1]
        rw [card_erase_inter hv, ← hq]
        by_cases hA : v ∈ A
        · have hk : 0 ≤ q - (if v ∈ U then 1 else 0) + p * (if v ∈ U then 1 else 0) := by split_ifs <;> linarith
          have := mul_le_mul_of_nonneg_left (hK _ hcT) hk
          have := div_le_div_of_nonneg_right this hn0.le
          refine this.trans (le_of_eq ?_)
          simp only [hA, ite_true]
          ring
        · have hvU : v ∉ U := fun h => hA (hU h)
          have hsub : e.erase v ∈ A.powersetCard 3 := by
            refine mem_powersetCard.2 ⟨?_, hcT⟩
            have := Base.typ_erase_notMem hA hv
            rw [t1] at this
            exact sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (by unfold typ at this; omega))
          have := mul_le_mul_of_nonneg_left (hδ _ hsub) hq0
          have := div_le_div_of_nonneg_right this hn0.le
          simp only [hvU, hA, ite_false, sub_zero, mul_zero, add_zero]
          refine this.trans (le_of_eq ?_)
          ring
      refine (sum_le_sum b).trans (le_of_eq ?_)
      rw [sum_ind, hc, hAc, ← hq, t1]
      simp only [ite_true]
      push_cast
      ring
    · have b : ∀ v ∈ e, h1 (e.erase v) v ≤ K / n * q + K / n * (p - 1) * (if v ∈ U then 1 else 0) + 0 * (if v ∈ A then 1 else 0) := by
        intro v hv
        have hcT : (e.erase v).card = 3 := by rw [card_erase_of_mem hv, hc]
        simp only [h1]
        rw [card_erase_inter hv, ← hq]
        have hk : 0 ≤ q - (if v ∈ U then 1 else 0) + p * (if v ∈ U then 1 else 0) := by
          split_ifs
          · linarith
          · linarith
        have := mul_le_mul_of_nonneg_left (hK _ hcT) hk
        have := div_le_div_of_nonneg_right this hn0.le
        refine this.trans (le_of_eq ?_)
        ring
      refine (sum_le_sum b).trans (le_of_eq ?_)
      rw [sum_ind, hc, ← hq]
      simp only [t1, ite_false]
      push_cast
      ring
  refine L.trans (le_of_eq ?_)
  simp only [h2]
  rw [← mul_sum]
  congr 1
  have hle : typ A e ≤ 4 := (Base.typ_le_card A e).trans hc.le
  have key : ∀ v ∈ e, (if typ A (e.erase v) = 1 then 1 / 2 * (((e.erase v) ∩ U).card : ℝ) * (1 - δ * (if v ∈ A then 1 else 0)) else
      if typ A (e.erase v) = 3 then (if v ∈ U then 1 else 0) else 0) =
      (if typ A e = 2 then 1 / 2 * q else 0) +
      ((if typ A e = 1 then -(1 / 2 * (1 - δ)) else 0) + (if typ A e = 3 then 1 else 0)) * (if v ∈ U then 1 else 0) +
      ((if typ A e = 1 then 1 / 2 * (1 - δ) * q else 0) - (if typ A e = 2 then 1 / 2 * q else 0)) * (if v ∈ A then 1 else 0) := by
    intro v hv
    rw [card_erase_inter hv, ← hq]
    by_cases hA : v ∈ A
    · rw [Base.typ_erase_mem hA]
      generalize typ A e = t at hne hle
      interval_cases t
      · omega
      · by_cases hv' : v ∈ U <;> simp [hA, hv'] <;> ring
      · simp only [hA]; norm_num
      · simp only [hA]; norm_num
      · simp only [hA]; norm_num
    · have hvU : v ∉ U := fun h => hA (hU h)
      have h5 := Base.typ_erase_notMem hA hv
      generalize typ A e = t at hne hle h5
      generalize typ A (e.erase v) = t' at h5
      interval_cases t
      · omega
      · obtain rfl : t' = 0 := by omega
        simp [hA, hvU]
      · obtain rfl : t' = 1 := by omega
        simp [hA, hvU]
      · obtain rfl : t' = 2 := by omega
        simp [hA, hvU]
      · obtain rfl : t' = 3 := by omega
        simp [hA, hvU]
  rw [sum_congr rfl key, sum_ind, hc, hAc, ← hq]
  have h4 : typ A e = 4 → q = 0 := by
    intro t4
    rw [t4] at hAc
    have h6 : (e ∩ A).card = 0 := by exact_mod_cast hAc.trans (by norm_num : (4 : ℝ) - ((4 : ℕ) : ℝ) = 0)
    have h7 : (e ∩ U).card ≤ (e ∩ A).card := card_le_card (inter_subset_inter_left hU)
    rw [hq, show (e ∩ U).card = 0 by omega]; simp
  generalize typ A e = t at hne hle h4
  interval_cases t
  · omega
  · norm_num; ring
  · norm_num; ring
  · norm_num
  · rw [h4 rfl]; norm_num

end Powers.High
