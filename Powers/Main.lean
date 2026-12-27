import Powers.Main.Inner

/-!
# Part Main: the crude bound and the main inequality

Parts (a)–(e) of the main inequality are `Setup.partA` and `Setup.partD` (`Powers/Main/Large.lean`), `Setup.partB` and `Setup.partB_term`
(`Powers/Main/Small.lean`), `Setup.partC`, `Setup.partE` and `Transversal.card_edges_le` (`Powers/Main/Inner.lean`), for any finite vertex set.
-/

namespace Powers

open Finset

set_option linter.unusedSectionVars false

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V] {G : KGraph k V} {A : Finset V}

theorem θ₁_pos {p a ξ : ℝ} (hk : 3 ≤ k) (hp : 0 < p) (ha : 1 / 2 ≤ a) (ha1 : a < 1) (hξ1 : ξ ≤ 1) (hξ : 1 - a < ξ) :
    0 < θ₁ k p a ξ := by
  have h1 : ((1 - ξ) / a) ^ p < 1 := by
    refine Real.rpow_lt_one (div_nonneg (by linarith) (by linarith)) ?_ hp
    rw [div_lt_one (by linarith)]; linarith
  have h2 : (2 * a - 1) ^ (k - 2) < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have h3 : 0 < ξ ^ (k - 2) := pow_pos (by linarith) _
  unfold θ₁
  exact div_pos (by linarith) (mul_pos h3 (by linarith))

/-- The excess is paid by the losses. -/
theorem Setup.charge (h : Setup G A) (hk : 3 ≤ k) {p ξ : ℝ} (hp : 1 ≤ p) (ha : 1 / 2 < ratio A) (hξ : 1 - ratio A < ξ)
    (hξ2 : ξ < 2 * ratio A - 1) :
    excess G A p ≤ θ k p (ratio A) ξ * (loss G A p + 2 * (k : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ ((k : ℝ) - 2 + p)) := by
  classical
  have hA1 := ratio_le_one A
  have hp0 : 0 ≤ p := by linarith
  set X := large G A (ξ * Fintype.card V) with hX
  set M : ℝ := (k : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ ((k : ℝ) - 2 + p) with hM
  have hM0 : 0 ≤ M := by positivity
  have hA := h.partA hk (by linarith : 0 < p) ha.le (by linarith) hξ
  have hB := h.partB hk hp ha (by linarith) hξ2
  rw [← hX] at hA hB
  rw [← hM] at hA
  have h1 : θ₁ k p (ratio A) ξ ≤ θ k p (ratio A) ξ := le_max_left _ _
  have h2 : θ₂ k p (ratio A) ξ ≤ θ k p (ratio A) ξ := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : θ₃ k (ratio A) ≤ θ k p (ratio A) ξ := (le_max_right _ _).trans (le_max_right _ _)
  have hθ0 : 0 ≤ θ k p (ratio A) ξ := (θ₁_nonneg (by linarith) ha.le hA1 (by linarith) (by linarith) hξ).trans h1
  have hL := h.lossMeet_nonneg (by omega) hp0 X
  have hS := h.lossAvoid_nonneg (by omega) hp0 X
  have h0 := h.lossIn_nonneg (by omega) hp0
  -- the sets of even type outside `A`
  have hC : ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter (fun T => 2 ≤ typ A T ∧ Even (typ A T) ∧ Disjoint T X),
      (if typ A T = k - 1 then ((G.nbhd T \ A).card : ℝ) ^ p else 0) ≤ θ k p (ratio A) ξ * (lossIn G A p + M) := by
    by_cases hodd : Odd k
    · obtain ⟨Z, hZ⟩ := exists_transversal (by omega) G A
      refine le_trans ?_ ((h.partC hk hodd hZ hp).trans (mul_le_mul_of_nonneg_right h3 (by linarith)))
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro T hT
      obtain ⟨hT, h4⟩ := mem_filter.1 hT
      exact mem_filter.2 ⟨(mem_filter.1 hT).1, h4⟩
    · refine le_trans (le_of_eq (sum_eq_zero fun T hT => ?_)) (mul_nonneg hθ0 (by linarith))
      obtain ⟨_, h4, h5, _⟩ := mem_filter.1 hT
      refine ite_eq_right fun h6 => hodd ?_
      rw [h6] at h5
      have h7 : k = k - 1 + 1 := by omega
      rw [h7]
      exact h5.add_one
  -- the sets of even type that avoid `B_L`
  have hBC : ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter (fun T => 2 ≤ typ A T ∧ Even (typ A T) ∧ Disjoint T X),
      Max.max 0 (((G.nbhd T).card : ℝ) ^ p - (target k A T : ℝ) ^ p) ≤
        θ k p (ratio A) ξ * lossAvoid G A p X + θ k p (ratio A) ξ * (lossIn G A p + M) := by
    refine (sum_le_sum fun T hT => h.partB_term hk hp ha ((mem_sets (by omega)).1 (mem_filter.1 hT).1) (mem_filter.1 hT).2.2.1).trans ?_
    rw [sum_add_distrib, ← sum_mul, mul_comm (∑ T ∈ _, ((G.nbhd T ∩ A).card : ℝ))]
    exact add_le_add (hB.trans (mul_le_mul_of_nonneg_right h2 hS)) hC
  have hsplit : excess G A p =
      ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter (fun T => (2 ≤ typ A T ∧ Even (typ A T)) ∧ ¬ Disjoint T X),
          Max.max 0 (((G.nbhd T).card : ℝ) ^ p - (target k A T : ℝ) ^ p) +
        ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter (fun T => 2 ≤ typ A T ∧ Even (typ A T) ∧ Disjoint T X),
          Max.max 0 (((G.nbhd T).card : ℝ) ^ p - (target k A T : ℝ) ^ p) := by
    unfold excess
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun T _ => ?_
    by_cases h4 : 2 ≤ typ A T ∧ Even (typ A T)
    · by_cases h5 : Disjoint T X
      · simp [h4, h5]
      · simp [h4, h5]
    · have h5 : ¬ (2 ≤ typ A T ∧ Even (typ A T) ∧ Disjoint T X) := fun h6 => h4 ⟨h6.1, h6.2.1⟩
      simp only [h4, h5, false_and, ite_false, add_zero]
  rw [hsplit, loss_eq (by omega) G A p X]
  have hA' := hA.trans (mul_le_mul_of_nonneg_right h1 (by linarith))
  calc _ ≤ θ k p (ratio A) ξ * (lossMeet G A p X + M) +
        (θ k p (ratio A) ξ * lossAvoid G A p X + θ k p (ratio A) ξ * (lossIn G A p + M)) := add_le_add hA' hBC
    _ = _ := by rw [hM]; ring

/-- The two consequences of the main inequality, for one `k`-graph. -/
theorem Setup.main (h : Setup G A) (hk : 3 ≤ k) {p ξ : ℝ} (hp : 1 ≤ p) (ha : 1 / 2 < ratio A) (hξ : 1 - ratio A < ξ)
    (hξ2 : ξ < 2 * ratio A - 1) :
    G.S p ≤ ((1 - κ k p (ratio A) ξ) * F k p (ratio A) + κ k p (ratio A) ξ * U k p (ratio A)) * (Fintype.card V : ℝ) ^ ((k : ℝ) - 1 + p) +
        2 * (k : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ ((k : ℝ) - 2 + p) ∧
      (θ k p (ratio A) ξ ≤ 1 →
        G.S p + (1 - θ k p (ratio A) ξ) * loss G A p + deficit G A p ≤
          F k p (ratio A) * (Fintype.card V : ℝ) ^ ((k : ℝ) - 1 + p) + 2 * (k : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ ((k : ℝ) - 2 + p)) := by
  have hV := h.card_V
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have hp0 : 0 ≤ p := by linarith
  have hBA : (univ \ A).card ≤ A.card := by
    have h1 : ((univ \ A).card : ℝ) ≤ A.card := by
      rw [card_compl_eq_ratio A hV, card_eq_ratio A hV]; nlinarith
    exact_mod_cast h1
  have hθ1 : θ₁ k p (ratio A) ξ ≤ θ k p (ratio A) ξ := le_max_left _ _
  have hθ : 0 < θ k p (ratio A) ξ :=
    (θ₁_pos hk (by linarith) ha.le (h.ratio_lt_one (by omega)) (by linarith [ratio_le_one A]) hξ).trans_le hθ1
  have hdec := decomp G A p
  have hch := h.charge hk hp ha hξ hξ2
  have htar := sum_target_le A hV (by omega : 1 ≤ k) p
  have htarU := sum_target_add_le A hV (by omega : 2 ≤ k) ha.le p
  have hexc := h.excess_le (by omega) hBA hp0
  have hloss := h.loss_nonneg (by omega) hp0
  have hdef := deficit_nonneg G A p
  have hex0 := excess_nonneg G A p
  set N : ℝ := (Fintype.card V : ℝ) ^ ((k : ℝ) - 1 + p)
  set M : ℝ := 2 * (k : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ ((k : ℝ) - 2 + p) with hM
  have hM0 : 0 ≤ M := by positivity
  set t := θ k p (ratio A) ξ with ht
  set τ : ℝ := ∑ T ∈ (univ : Finset V).powersetCard (k - 1), (target k A T : ℝ) ^ p
  have h2 : t ≤ 1 → G.S p + (1 - t) * loss G A p + deficit G A p ≤ F k p (ratio A) * N + M := by
    intro ht1
    have h3 : t * M ≤ M := mul_le_of_le_one_left hM0 ht1
    have h4 : t * (loss G A p + M) = t * loss G A p + t * M := by ring
    linarith
  refine ⟨?_, h2⟩
  by_cases ht1 : t ≤ 1
  · have h3 := h2 ht1
    have h4 : κ k p (ratio A) ξ = 0 := by
      unfold κ
      rw [← ht]
      exact max_eq_left (by rw [sub_nonpos]; exact (one_le_div hθ).2 ht1)
    have h5 : 0 ≤ (1 - t) * loss G A p := mul_nonneg (by linarith) hloss
    rw [h4, sub_zero, one_mul, zero_mul, add_zero]
    linarith
  · have h4 : κ k p (ratio A) ξ = 1 - 1 / t := by
      unfold κ
      rw [← ht]
      exact max_eq_right (by rw [sub_nonneg, div_le_one hθ]; linarith)
    have hκ0 : 0 ≤ κ k p (ratio A) ξ := le_max_left _ _
    have hκ1 : κ k p (ratio A) ξ ≤ 1 := by
      rw [h4]
      have : 0 < 1 / t := by positivity
      linarith
    have h5 : excess G A p / t ≤ loss G A p + M := by
      rw [div_le_iff₀ hθ, mul_comm]
      exact hch
    have h6 : excess G A p / t = (1 - κ k p (ratio A) ξ) * excess G A p := by rw [h4]; ring
    have h7 : (1 - κ k p (ratio A) ξ) * τ ≤ (1 - κ k p (ratio A) ξ) * (F k p (ratio A) * N) :=
      mul_le_mul_of_nonneg_left htar (by linarith)
    have h8 : κ k p (ratio A) ξ * (τ + excess G A p) ≤ κ k p (ratio A) ξ * (U k p (ratio A) * N) :=
      mul_le_mul_of_nonneg_left (by linarith) hκ0
    rw [h6] at h5
    have h9 : ((1 - κ k p (ratio A) ξ) * F k p (ratio A) + κ k p (ratio A) ξ * U k p (ratio A)) * N =
        (1 - κ k p (ratio A) ξ) * (F k p (ratio A) * N) + κ k p (ratio A) ξ * (U k p (ratio A) * N) := by ring
    rw [h9]
    have h10 : (1 - κ k p (ratio A) ξ) * excess G A p = excess G A p - κ k p (ratio A) ξ * excess G A p := by ring
    have h11 : (1 - κ k p (ratio A) ξ) * τ + κ k p (ratio A) ξ * (τ + excess G A p) = τ + κ k p (ratio A) ξ * excess G A p := by ring
    linarith

/-! ## The three statements -/

theorem crude : Crude := by
  intro k n p hk hp G A h
  have h1 := h.crude (by omega) (by linarith : 0 ≤ p)
  rw [Fintype.card_fin] at h1
  have h2 : 0 ≤ (k : ℝ) ^ 2 * (n : ℝ) ^ ((k : ℝ) - 2 + p) := by positivity
  linarith

theorem mainIneq : MainIneq := by
  intro k n p ξ hk hp G A h ha hξ hξ2
  have h1 := h.main hk hp ha hξ hξ2
  rw [Fintype.card_fin] at h1
  exact h1

theorem mainParts : MainParts := by
  intro k n p ξ hk hp G A h ha hξ hξ2 hθ₂
  have hV := h.card_V
  have hn : (0 : ℝ) < Fintype.card (Fin n) := by exact_mod_cast hV
  have hp0 : 0 ≤ p := by linarith
  have hA1 := ratio_le_one A
  obtain ⟨Z, hZ⟩ := exists_transversal (by omega : 1 ≤ k) G A
  have h0 := h.lossIn_nonneg (by omega) hp0
  have hL := h.lossMeet_nonneg (by omega) hp0 (large G A (ξ * Fintype.card (Fin n)))
  have hS := h.lossAvoid_nonneg (by omega) hp0 (large G A (ξ * Fintype.card (Fin n)))
  have hloss := loss_eq (by omega) G A p (large G A (ξ * Fintype.card (Fin n)))
  have hDm : (0 : ℝ) < (A.card : ℝ) - (univ \ A).card := by
    rw [card_compl_eq_ratio A hV, card_eq_ratio A hV]; nlinarith
  refine ⟨large G A (ξ * n), Z, large_sub _ _ _, hZ.sub, ?_, ?_, ?_, hZ.meets⟩
  · have h1 := h.partB hk hp ha (by linarith) hξ2
    have h2 := h1.trans (mul_le_of_le_one_left hS hθ₂)
    rw [div_mul_eq_mul_div, div_le_iff₀ hDm, Fintype.card_fin] at h2
    rw [Fintype.card_fin] at hloss hL
    refine h2.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) hDm.le
  · have h1 : (Fintype.card (Fin n) : ℝ) - ξ * Fintype.card (Fin n) = (1 - ξ) * Fintype.card (Fin n) := by ring
    have h2 := h.partD hk hp0 (c := ξ * Fintype.card (Fin n)) (by nlinarith)
      (by rw [h1, card_eq_ratio A hV]; exact mul_le_mul_of_nonneg_right (by linarith) hn.le)
    rw [h1] at h2
    rw [Fintype.card_fin] at h2 hloss hS
    linarith
  · have h1 := h.partE (by omega) hZ hp
    linarith

end Powers
