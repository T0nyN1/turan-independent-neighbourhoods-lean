import Powers.Main.Large

/-!
# Part Main: part (b) of the main inequality

Instead of triples we count pairs of an edge and a vertex of it: an edge `e` that avoids `B_L`, with `j ≥ 2` vertices outside `A`, `j` even,
is counted `k - j` times by the sets of even type and `j` times by the sets of odd type, and `k - j ≤ (k - 2) j / 2`.
-/

namespace Powers

open Finset

set_option linter.unusedSectionVars false

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Two facts about real numbers -/

/-- Comparison of a convex function with its chord on `[u, u + m]`. -/
theorem rpow_chord {u m s p : ℝ} (hu : 0 ≤ u) (hm : 0 < m) (hs : 0 ≤ s) (hsm : s ≤ m) (hp : 1 ≤ p) :
    (u + s) ^ p ≤ (1 - s / m) * u ^ p + s / m * (u + m) ^ p := by
  have h1 := (convexOn_rpow hp).2 (Set.mem_Ici.2 hu) (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ u + m))
    (sub_nonneg.2 (div_le_one_of_le₀ hsm hm.le)) (div_nonneg hs hm.le) (by ring)
  simp only [smul_eq_mul] at h1
  have h2 : (1 - s / m) * u + s / m * (u + m) = u + s := by field_simp; ring
  rwa [h2] at h1

/-- The excess of a set with `s` neighbours in `A` and `t ≤ m` neighbours outside `A`. -/
theorem rpow_add_le {D m s t p : ℝ} (hp : 1 ≤ p) (hs : 0 ≤ s) (ht : 0 ≤ t) (htm : t ≤ m) (hmD : m < D) (hst : s + t ≤ D) :
    (s + t) ^ p ≤ t ^ p + s * (D ^ p / (D - m)) := by
  have hDt : 0 < D - t := by linarith
  have h1 := rpow_chord (u := t) (m := D - t) (s := s) ht hDt hs (by linarith) hp
  have h2 : t + (D - t) = D := by ring
  rw [h2, add_comm t s] at h1
  have h3 : (0 : ℝ) ≤ t ^ p := by positivity
  have h4 : D ^ p / (D - t) ≤ D ^ p / (D - m) := by
    have : (0 : ℝ) ≤ D ^ p := Real.rpow_nonneg (by linarith) p
    have : 0 < D - m := by linarith
    gcongr
  have h5 : (0 : ℝ) ≤ s / (D - t) * t ^ p := by positivity
  calc (s + t) ^ p ≤ t ^ p - s / (D - t) * t ^ p + s * (D ^ p / (D - t)) := by refine h1.trans (le_of_eq ?_); ring
    _ ≤ t ^ p + s * (D ^ p / (D - m)) := by linarith [mul_le_mul_of_nonneg_left h4 hs]

/-- The function `ψ` is nonnegative. -/
theorem psi_nonneg {D m u s p : ℝ} (hp : 1 ≤ p) (hu : 0 ≤ u) (hm : 0 < m) (hs : 0 ≤ s) (hsm : s ≤ m) (hum : u + m ≤ D) :
    s * (D ^ p - (u + m) ^ p) ≤ m * (D ^ p - (u + s) ^ p) := by
  have h1 := rpow_chord hu hm hs hsm hp
  have h2 : u ^ p ≤ D ^ p := Real.rpow_le_rpow hu (by linarith) (by linarith)
  have h3 : 0 ≤ 1 - s / m := sub_nonneg.2 (div_le_one_of_le₀ hsm hm.le)
  have h4 : (u + s) ^ p ≤ (1 - s / m) * D ^ p + s / m * (u + m) ^ p := h1.trans (by gcongr)
  have h5 : m * ((1 - s / m) * D ^ p + s / m * (u + m) ^ p) = m * D ^ p - s * (D ^ p - (u + m) ^ p) := by field_simp; ring
  have h6 := mul_le_mul_of_nonneg_left h4 hm.le
  rw [h5] at h6
  linarith

/-! ## Double counting -/

/-- Sets and their neighbours in `A`, for a property that does not see the vertices of `A`. -/
theorem sum_nbhd_inter (G : KGraph k V) (hk : 1 ≤ k) (A : Finset V) (P : Finset V → Prop) [DecidablePred P]
    (hP : ∀ e : Finset V, ∀ v ∈ e, v ∈ A → (P (e.erase v) ↔ P e)) :
    ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter P, ((G.nbhd T ∩ A).card : ℝ) =
      ∑ e ∈ G.edges.filter P, ((e ∩ A).card : ℝ) := by
  have h1 := sum_nbhd G hk fun T v => if v ∈ A ∧ P T then (1 : ℝ) else 0
  have h2 : ∀ (N : Finset V) (Q : Prop) [Decidable Q],
      ∑ v ∈ N, (if v ∈ A ∧ Q then (1 : ℝ) else 0) = if Q then ((N ∩ A).card : ℝ) else 0 := by
    intro N Q _
    by_cases hQ : Q
    · simp [hQ]
    · simp [hQ]
  rw [sum_filter, sum_filter]
  calc _ = ∑ T ∈ (univ : Finset V).powersetCard (k - 1), ∑ v ∈ G.nbhd T, (if v ∈ A ∧ P T then (1 : ℝ) else 0) :=
        sum_congr rfl fun T _ => (h2 _ _).symm
    _ = _ := h1
    _ = _ := sum_congr rfl fun e _ => by
        rw [← h2 e (P e)]
        refine sum_congr rfl fun v hv => ?_
        by_cases hvA : v ∈ A
        · simp only [hvA, true_and, hP e v hv hvA]
        · simp [hvA]

/-- Sets and their neighbours outside `A`. -/
theorem sum_nbhd_sdiff_ge (G : KGraph k V) (hk : 1 ≤ k) (A : Finset V) (P Q : Finset V → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ e ∈ G.edges, P e → ∀ v ∈ e, v ∉ A → Q (e.erase v)) :
    ∑ e ∈ G.edges.filter P, ((e \ A).card : ℝ) ≤
      ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter Q, ((G.nbhd T \ A).card : ℝ) := by
  have h1 := sum_nbhd G hk fun T v => if v ∉ A ∧ Q T then (1 : ℝ) else 0
  have h2 : ∀ (N : Finset V) (R : Prop) [Decidable R],
      ∑ v ∈ N, (if v ∉ A ∧ R then (1 : ℝ) else 0) = if R then ((N \ A).card : ℝ) else 0 := by
    intro N R _
    by_cases hR : R
    · simp only [hR, and_true, sum_boole, ite_true, filter_notMem_eq_sdiff]
    · simp [hR]
  rw [sum_filter, sum_filter]
  calc _ ≤ ∑ e ∈ G.edges, ∑ v ∈ e, (if v ∉ A ∧ Q (e.erase v) then (1 : ℝ) else 0) := sum_le_sum fun e he => by
        rw [← h2 e (P e)]
        refine sum_le_sum fun v hv => ?_
        by_cases h3 : v ∉ A ∧ P e
        · rw [ite_eq_left h3, ite_eq_left ⟨h3.1, hP e he h3.2 v hv h3.1⟩]
        · rw [ite_eq_right h3]
          split_ifs <;> norm_num
    _ = _ := h1.symm
    _ = _ := sum_congr rfl fun T _ => h2 _ _

variable {G : KGraph k V} {A : Finset V}

/-- The pairing of the sets of even type with the sets of odd type whose neighbourhood in `A` is small. -/
theorem pairing (hk : 3 ≤ k) (G : KGraph k V) (A : Finset V) (c : ℝ) :
    ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter
        (fun T => 2 ≤ typ A T ∧ Even (typ A T) ∧ Disjoint T (large G A c)), ((G.nbhd T ∩ A).card : ℝ) ≤
      ((k : ℝ) - 2) / 2 * ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter
        (fun T => (Odd (typ A T) ∧ Disjoint T (large G A c)) ∧ ((G.nbhd T ∩ A).card : ℝ) < c), ((G.nbhd T \ A).card : ℝ) := by
  classical
  have hL := large_sub G A c
  rw [sum_nbhd_inter G (by omega) A (fun T => 2 ≤ typ A T ∧ Even (typ A T) ∧ Disjoint T (large G A c)) ?_]
  · have h1 := sum_nbhd_sdiff_ge G (by omega) A (fun T => 2 ≤ typ A T ∧ Even (typ A T) ∧ Disjoint T (large G A c))
      (fun T => (Odd (typ A T) ∧ Disjoint T (large G A c)) ∧ ((G.nbhd T ∩ A).card : ℝ) < c) ?_
    · have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by linarith))
      rw [mul_sum]
      refine sum_le_sum fun e he => ?_
      obtain ⟨he, h2, _⟩ := mem_filter.1 he
      have h3 : ((e ∩ A).card : ℝ) + typ A e = k := by rw [← G.card_eq e he]; exact_mod_cast card_inter_add_typ A e
      have h4 : (2 : ℝ) ≤ typ A e := by exact_mod_cast h2
      show ((e ∩ A).card : ℝ) ≤ ((k : ℝ) - 2) / 2 * (typ A e : ℝ)
      nlinarith
    · rintro e he ⟨h2, h3, h4⟩ v hv hvA
      have h5 := typ_erase_notMem hvA hv
      refine ⟨⟨?_, h4.mono_left (erase_subset _ _)⟩, ?_⟩
      · rw [← h5, Nat.even_add_one, Nat.not_even_iff_odd] at h3
        exact h3
      · by_contra h6
        exact disjoint_left.1 h4 hv (mem_large.2 ⟨hvA, e, he, hv, not_lt.1 h6⟩)
  · intro e v hv hvA
    rw [typ_erase_mem hvA]
    have h1 : Disjoint (e.erase v) (large G A c) ↔ Disjoint e (large G A c) := by
      constructor
      · intro h
        rw [disjoint_left] at h ⊢
        intro w hw hwL
        exact h (mem_erase.2 ⟨fun h' => (mem_sdiff.1 (hL hwL)).2 (by rw [h']; exact hvA), hw⟩) hwL
      · exact fun h => h.mono_left (erase_subset _ _)
    rw [h1]

/-- The number `θ₂` in terms of `D` and `|B|`. -/
theorem θ₂_mul (hV : 0 < Fintype.card V) {p ξ : ℝ} (hp : 0 < p) (hA : 1 / 2 < ratio A) (hξ0 : 0 ≤ ξ)
    (hξ2 : ξ < 2 * ratio A - 1) :
    θ₂ k p (ratio A) ξ * ((A.card : ℝ) ^ p - (ξ * Fintype.card V + (univ \ A).card) ^ p) =
      ((k : ℝ) - 2) / 2 * ((univ \ A).card * ((A.card : ℝ) ^ p / ((A.card : ℝ) - (univ \ A).card))) := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have hA0 : 0 < ratio A := by linarith
  have hA1 := ratio_le_one A
  have h1 : ((ξ + (1 - ratio A)) / ratio A) ^ p < 1 := by
    refine Real.rpow_lt_one (div_nonneg (by linarith) hA0.le) ?_ hp
    rw [div_lt_one hA0]; linarith
  have h2 : (A.card : ℝ) ^ p - (ξ * Fintype.card V + (univ \ A).card) ^ p =
      (A.card : ℝ) ^ p * (1 - ((ξ + (1 - ratio A)) / ratio A) ^ p) := by
    have h3 : ξ * Fintype.card V + (univ \ A).card = ((ξ + (1 - ratio A)) / ratio A) * A.card := by
      rw [card_compl_eq_ratio A hV, card_eq_ratio A hV]; field_simp
    rw [h3, Real.mul_rpow (div_nonneg (by linarith) hA0.le) (by positivity)]
    ring
  have h4 : (A.card : ℝ) - (univ \ A).card = (2 * ratio A - 1) * Fintype.card V := by
    rw [card_compl_eq_ratio A hV, card_eq_ratio A hV]; ring
  rw [h2, h4, card_compl_eq_ratio A hV]
  unfold θ₂
  have h5 : (1 - ((ξ + (1 - ratio A)) / ratio A) ^ p) ≠ 0 := by linarith
  have h6 : 2 * ratio A - 1 ≠ 0 := by linarith
  field_simp

/-- Part (b), first statement. -/
theorem Setup.partB (h : Setup G A) (hk : 3 ≤ k) {p ξ : ℝ} (hp : 1 ≤ p) (ha : 1 / 2 < ratio A) (hξ0 : 0 ≤ ξ)
    (hξ2 : ξ < 2 * ratio A - 1) :
    (A.card : ℝ) ^ p / ((A.card : ℝ) - (univ \ A).card) *
      ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter
        (fun T => 2 ≤ typ A T ∧ Even (typ A T) ∧ Disjoint T (large G A (ξ * Fintype.card V))), ((G.nbhd T ∩ A).card : ℝ) ≤
      θ₂ k p (ratio A) ξ * lossAvoid G A p (large G A (ξ * Fintype.card V)) := by
  have hV := h.card_V
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  set X := large G A (ξ * Fintype.card V) with hX
  have hm : (0 : ℝ) < (univ \ A).card := by exact_mod_cast h.compl_pos (by omega)
  have hDm : (0 : ℝ) < (A.card : ℝ) - (univ \ A).card := by
    rw [card_compl_eq_ratio A hV, card_eq_ratio A hV]; nlinarith
  have hum : ξ * Fintype.card V + (univ \ A).card ≤ A.card := by
    rw [card_compl_eq_ratio A hV, card_eq_ratio A hV]; nlinarith
  have hθ := θ₂_mul (k := k) hV (by linarith : 0 < p) ha hξ0 hξ2
  set R : ℝ := (A.card : ℝ) ^ p / ((A.card : ℝ) - (univ \ A).card) with hR
  have hR0 : 0 ≤ R := div_nonneg (by positivity) hDm.le
  have hdiff : 0 < (A.card : ℝ) ^ p - (ξ * Fintype.card V + (univ \ A).card) ^ p := by
    rw [sub_pos]
    refine Real.rpow_lt_rpow (by positivity) ?_ (by linarith)
    rw [card_compl_eq_ratio A hV, card_eq_ratio A hV]; nlinarith
  have hθ0 : 0 ≤ θ₂ k p (ratio A) ξ := by
    have h1 : 0 ≤ ((k : ℝ) - 2) / 2 * ((univ \ A).card * R) := mul_nonneg (by linarith) (by positivity)
    rw [← hθ] at h1
    exact nonneg_of_mul_nonneg_left h1 hdiff
  -- one set of odd type
  have hone : ∀ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter
      (fun T => (Odd (typ A T) ∧ Disjoint T X) ∧ ((G.nbhd T ∩ A).card : ℝ) < ξ * Fintype.card V),
      ((k : ℝ) - 2) / 2 * R * ((G.nbhd T \ A).card : ℝ) ≤ θ₂ k p (ratio A) ξ * ((A.card : ℝ) ^ p - ((G.nbhd T).card : ℝ) ^ p) := by
    intro T hT
    have h2 := (mem_filter.1 hT).2.2
    have h3 : ((G.nbhd T \ A).card : ℝ) ≤ (univ \ A).card := by exact_mod_cast card_le_card (sdiff_subset_sdiff (subset_univ _) subset_rfl)
    have h4 : ((G.nbhd T).card : ℝ) ≤ ξ * Fintype.card V + (G.nbhd T \ A).card := by
      have := card_inter_add_sdiff' A (G.nbhd T)
      linarith
    have h5 := psi_nonneg (D := A.card) (u := ξ * Fintype.card V) hp (by positivity) hm (by positivity) h3 hum
    have h6 : ((G.nbhd T).card : ℝ) ^ p ≤ (ξ * Fintype.card V + (G.nbhd T \ A).card) ^ p := Real.rpow_le_rpow (by positivity) h4 (by linarith)
    have h7 : (univ \ A).card * (((k : ℝ) - 2) / 2 * R * ((G.nbhd T \ A).card : ℝ)) ≤
        (univ \ A).card * (θ₂ k p (ratio A) ξ * ((A.card : ℝ) ^ p - (ξ * Fintype.card V + (G.nbhd T \ A).card) ^ p)) := by
      calc _ = ((G.nbhd T \ A).card : ℝ) * (((k : ℝ) - 2) / 2 * ((univ \ A).card * R)) := by ring
        _ = θ₂ k p (ratio A) ξ * (((G.nbhd T \ A).card : ℝ) * ((A.card : ℝ) ^ p - (ξ * Fintype.card V + (univ \ A).card) ^ p)) := by
            rw [← hθ]; ring
        _ ≤ θ₂ k p (ratio A) ξ * ((univ \ A).card * ((A.card : ℝ) ^ p - (ξ * Fintype.card V + (G.nbhd T \ A).card) ^ p)) :=
            mul_le_mul_of_nonneg_left h5 hθ0
        _ = _ := by ring
    exact (le_of_mul_le_mul_left h7 hm).trans (mul_le_mul_of_nonneg_left (by linarith) hθ0)
  calc _ ≤ R * (((k : ℝ) - 2) / 2 * ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter
        (fun T => (Odd (typ A T) ∧ Disjoint T X) ∧ ((G.nbhd T ∩ A).card : ℝ) < ξ * Fintype.card V), ((G.nbhd T \ A).card : ℝ)) :=
        mul_le_mul_of_nonneg_left (pairing hk G A _) hR0
    _ = ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter
        (fun T => (Odd (typ A T) ∧ Disjoint T X) ∧ ((G.nbhd T ∩ A).card : ℝ) < ξ * Fintype.card V),
          ((k : ℝ) - 2) / 2 * R * ((G.nbhd T \ A).card : ℝ) := by rw [← mul_sum]; ring
    _ ≤ ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter
        (fun T => (Odd (typ A T) ∧ Disjoint T X) ∧ ((G.nbhd T ∩ A).card : ℝ) < ξ * Fintype.card V),
          θ₂ k p (ratio A) ξ * ((A.card : ℝ) ^ p - ((G.nbhd T).card : ℝ) ^ p) := sum_le_sum hone
    _ ≤ ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter (fun T => Odd (typ A T) ∧ Disjoint T X),
          θ₂ k p (ratio A) ξ * ((A.card : ℝ) ^ p - ((G.nbhd T).card : ℝ) ^ p) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun T hT _ =>
          mul_nonneg hθ0 (h.odd_term_nonneg (by linarith) ((mem_sets (by omega)).1 (mem_filter.1 hT).1))
        intro T hT
        obtain ⟨h1, h2, _⟩ := mem_filter.1 hT
        exact mem_filter.2 ⟨h1, h2⟩
    _ = _ := by rw [← mul_sum]; rfl

/-- Part (b), second statement: the excess of one set of even type. -/
theorem Setup.partB_term (h : Setup G A) (hk : 3 ≤ k) {p : ℝ} (hp : 1 ≤ p) (ha : 1 / 2 < ratio A) {T : Finset V}
    (hT : T.card + 1 = k) (hty : Even (typ A T)) :
    Max.max 0 (((G.nbhd T).card : ℝ) ^ p - (target k A T : ℝ) ^ p) ≤
      ((G.nbhd T ∩ A).card : ℝ) * ((A.card : ℝ) ^ p / ((A.card : ℝ) - (univ \ A).card)) +
        if typ A T = k - 1 then ((G.nbhd T \ A).card : ℝ) ^ p else 0 := by
  have hV := h.card_V
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have hDm : ((univ \ A).card : ℝ) < A.card := by
    rw [card_compl_eq_ratio A hV, card_eq_ratio A hV]; nlinarith
  have h3 : ((G.nbhd T \ A).card : ℝ) ≤ (univ \ A).card := by exact_mod_cast card_le_card (sdiff_subset_sdiff (subset_univ _) subset_rfl)
  have h4 := card_inter_add_sdiff' A (G.nbhd T)
  have h5 := rpow_add_le (D := A.card) (m := (univ \ A).card) (s := (G.nbhd T ∩ A).card) (t := (G.nbhd T \ A).card) hp (by positivity)
    (by positivity) h3 hDm (by rw [h4]; exact h.codeg_le hT)
  rw [h4] at h5
  have h6 : 0 ≤ ((G.nbhd T ∩ A).card : ℝ) * ((A.card : ℝ) ^ p / ((A.card : ℝ) - (univ \ A).card)) :=
    mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))
  have h7 := typ_le A T
  refine max_le (add_nonneg h6 (by split_ifs <;> positivity)) ?_
  split_ifs with h0
  · have h8 : (0 : ℝ) ≤ (target k A T : ℝ) ^ p := by positivity
    linarith
  · have h8 : target k A T = (univ \ A).card := by
      unfold target
      rw [ite_eq_right (Nat.not_odd_iff_even.2 hty), ite_eq_left (by omega)]
    have h9 : ((G.nbhd T \ A).card : ℝ) ^ p ≤ ((univ \ A).card : ℝ) ^ p := Real.rpow_le_rpow (by positivity) h3 (by linarith)
    rw [h8]
    linarith

end Powers
