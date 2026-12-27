import Three.Exact.Shape

/-! # Step 2: every link is close to `K(A, B)` or to `K(A)` -/

set_option linter.unusedSectionVars false

namespace Three.Exact

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {φ : ℝ → ℝ} {ρ Λ : ℝ} {G : ThreeGraph V}

local notation "n" => (Fintype.card V : ℝ)

/-- The slope that belongs to a pair: `pB` inside `A`, `pA` between `A` and its complement, `p0` outside `A`. -/
noncomputable def slopeOf (A : Finset V) (pA pB p0 : ℝ) (p : V × V) : ℝ :=
  if p.1 ∈ A then (if p.2 ∈ A then pB else pA) else (if p.2 ∈ A then pA else p0)

/-- Inequality (4.6): an upper bound for the contribution of `v` in terms of its link. -/
theorem q_le (hn : 0 < n) (hs : Slope φ ρ Λ) (hΛ : 0 ≤ Λ)
    (hρ : ∀ x y, (G.codeg x y : ℝ) ≤ ρ * n) (A : Finset V) {γ pA pB p0 : ℝ}
    (hA : Slope φ (A.card / n + γ) pA) (hB : Slope φ (1 - A.card / n + γ) pB) (h0 : Slope φ γ p0)
    (hpA : 0 ≤ pA) (hpB : 0 ≤ pB) (hp0 : 0 ≤ p0) (v : V) :
    n * q φ G v ≤ n * ∑ x, φ (((G.nbhd v x).card : ℝ) / n)
      + (1 / 2 * pB * cnt (G.nbhd v) A A + pA * cnt (G.nbhd v) A Aᶜ
        + 1 / 2 * p0 * cnt (G.nbhd v) Aᶜ Aᶜ)
      + 1 / 2 * Λ * (nontyp G (odd A) (γ * n)).card := by
  have h1 : ∀ p ∈ link G v, inc φ n (G.codeg p.1 p.2) ≤ slopeOf A pA pB p0 p / n
      + (if p ∈ nontyp G (odd A) (γ * n) then Λ / n else 0) := by
    intro p hp
    have hd := codeg_pos_of_link ((mem_link G).1 hp)
    have hS0 : 0 ≤ slopeOf A pA pB p0 p := by unfold slopeOf; split_ifs <;> assumption
    split_ifs with hnt
    · have := inc_le hn hs hd (hρ p.1 p.2)
      have : 0 ≤ slopeOf A pA pB p0 p / n := by positivity
      linarith
    · have hm : ((mis G (odd A) p.1 p.2).card : ℝ) ≤ γ * n := by
        by_contra hc
        exact hnt (mem_filter.2 ⟨mem_univ _, not_le.1 hc⟩)
      have h2 : (G.codeg p.1 p.2 : ℝ) ≤ (odd A).codeg p.1 p.2 + (mis G (odd A) p.1 p.2).card := by
        exact_mod_cast d_le_odd_add_mis G A p.1 p.2
      have h3 := odd_d_le A p.1 p.2
      rw [add_zero]
      unfold slopeOf
      split_ifs with hx hy hy
      · refine inc_le hn hB hd ?_
        simp only [hx, hy, ite_true] at h3
        have : (1 - (A.card : ℝ) / n + γ) * n = n - A.card + γ * n := by field_simp
        linarith
      · refine inc_le hn hA hd ?_
        simp only [hx, hy, ite_true, ite_false] at h3
        have : ((A.card : ℝ) / n + γ) * n = A.card + γ * n := by field_simp
        linarith
      · refine inc_le hn hA hd ?_
        simp only [hx, hy, ite_true, ite_false] at h3
        have : ((A.card : ℝ) / n + γ) * n = A.card + γ * n := by field_simp
        linarith
      · refine inc_le hn h0 hd ?_
        simp only [hx, hy, ite_false] at h3
        linarith
  have h2 : ∑ p ∈ link G v, slopeOf A pA pB p0 p
      = pB * cnt (G.nbhd v) A A + 2 * pA * cnt (G.nbhd v) A Aᶜ + p0 * cnt (G.nbhd v) Aᶜ Aᶜ := by
    rw [sum_link, ← Finset.sum_add_sum_compl A]
    have e1 : ∀ x ∈ A, ∑ y ∈ G.nbhd v x, slopeOf A pA pB p0 (x, y)
        = pB * dg (G.nbhd v) A x + pA * dg (G.nbhd v) Aᶜ x := by
      intro x hx
      simp only [slopeOf, hx, ite_true]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
      simp only [dg, nsmul_eq_mul, mem_compl]
      ring
    have e2 : ∀ x ∈ Aᶜ, ∑ y ∈ G.nbhd v x, slopeOf A pA pB p0 (x, y)
        = pA * dg (G.nbhd v) A x + p0 * dg (G.nbhd v) Aᶜ x := by
      intro x hx
      simp only [slopeOf, mem_compl.1 hx, ite_false]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
      simp only [dg, nsmul_eq_mul, mem_compl]
      ring
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
    have hcm : (∑ x ∈ Aᶜ, (dg (G.nbhd v) A x : ℝ)) = ∑ x ∈ A, (dg (G.nbhd v) Aᶜ x : ℝ) := by
      have := cnt_comm (G.nbhd v) (nbr_symm G v) Aᶜ A
      unfold cnt at this
      exact_mod_cast this
    simp only [sum_add_distrib, ← mul_sum]
    unfold cnt
    push_cast
    rw [hcm]
    ring
  have h3 : ∑ p ∈ link G v, (if p ∈ nontyp G (odd A) (γ * n) then Λ / n else 0)
      ≤ (nontyp G (odd A) (γ * n)).card * (Λ / n) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Finset.card_le_card fun p hp => (mem_filter.1 hp).2
  have h4 := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, ← Finset.sum_div, h2] at h4
  have h5 := h4.trans (add_le_add_right h3 _)
  have h6 := mul_le_mul_of_nonneg_left h5 hn.le
  have e : n * ((pB * cnt (G.nbhd v) A A + 2 * pA * cnt (G.nbhd v) A Aᶜ + p0 * cnt (G.nbhd v) Aᶜ Aᶜ) / n
      + (nontyp G (odd A) (γ * n)).card * (Λ / n))
      = pB * cnt (G.nbhd v) A A + 2 * pA * cnt (G.nbhd v) A Aᶜ + p0 * cnt (G.nbhd v) Aᶜ Aᶜ
        + (nontyp G (odd A) (γ * n)).card * Λ := by field_simp
  rw [e] at h6
  unfold q
  change n * (∑ x, φ (((G.nbhd v x).card : ℝ) / n) + _) ≤ _
  linarith

/-- The distance of the link to `K(A, B)`. -/
theorem card_symmDiff_link_KAB (A : Finset V) (v : V) :
    ((symmDiff (link G v) (KAB A)).card : ℝ) = cnt (G.nbhd v) A A + cnt (G.nbhd v) Aᶜ Aᶜ
      + 2 * A.card * (n - A.card) - 2 * cnt (G.nbhd v) A Aᶜ := by
  have e : symmDiff (link G v) (KAB A) = univ.filter fun p : V × V =>
      ¬(p.2 ∈ G.nbhd v p.1 ↔ ((p.1 ∈ A ∧ p.2 ∉ A) ∨ (p.1 ∉ A ∧ p.2 ∈ A))) := by
    ext p
    simp only [Finset.mem_symmDiff, mem_link, KAB, mem_filter, mem_univ, true_and, mem_nbhd]
    tauto
  rw [e, card_filter_pairs
    (fun x y => ¬(y ∈ G.nbhd v x ↔ ((x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A)))), Nat.cast_sum,
    sum_fiber_KAB _ (nbr_symm G v)]

/-- The distance of the link to `K(A)`. -/
theorem card_symmDiff_link_KA_le (A : Finset V) (v : V) :
    ((symmDiff (link G v) (KA A)).card : ℝ) ≤ 2 * cnt (G.nbhd v) A Aᶜ + cnt (G.nbhd v) Aᶜ Aᶜ
      + (A.card : ℝ) ^ 2 - cnt (G.nbhd v) A A := by
  have e : symmDiff (link G v) (KA A) = univ.filter fun p : V × V =>
      ¬(p.2 ∈ G.nbhd v p.1 ↔ (p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2)) := by
    ext p
    simp only [Finset.mem_symmDiff, mem_link, KA, mem_filter, mem_univ, true_and, mem_nbhd]
    tauto
  rw [e, card_filter_pairs
    (fun x y => ¬(y ∈ G.nbhd v x ↔ (x ∈ A ∧ y ∈ A ∧ x ≠ y))), Nat.cast_sum]
  exact sum_fiber_KA_le _ (nbr_symm G v) (nbr_irrefl G v) A

/-- Step 2. -/
theorem link_shape (h : StrictAdmissible φ) (hG : G.Free) (hn : 0 < n) (hs : Slope φ ρ Λ)
    (hρ : ∀ x y, (G.codeg x y : ℝ) ≤ ρ * n) (A : Finset V) (hAn : A.Nonempty) (hBn : (Aᶜ).Nonempty)
    {γ γ' γ₁ κ pA pB p0 ξ Q ηA ηB D : ℝ}
    (hA : Slope φ (A.card / n + γ) pA) (hB : Slope φ (1 - A.card / n + γ) pB) (h0 : Slope φ γ p0)
    (hdiff : ((diff G (odd A)).card : ℝ) ≤ D * n ^ 3) (hγ : 0 < γ) (hγ' : γ + 1 / n ≤ γ')
    (hκ : D ≤ κ * γ) (hγ₁ : 1 / n ≤ γ₁) (hγ₁' : D < (γ₁ ^ 2 - γ₁ / n) * γ₁)
    (N : Nums φ (A.card / n) γ γ' γ₁ κ Λ pA pB p0 ξ (Q - 1 / 2 * Λ * κ) ηA ηB)
    (hq : ∀ v, Q * n ≤ q φ G v) (v : V) :
    ((symmDiff (link G v) (KAB A)).card : ℝ) ≤ ηA * n ^ 2 ∨
      ((symmDiff (link G v) (KA A)).card : ℝ) ≤ ηB * n ^ 2 := by
  have hΛ : 0 ≤ Λ := N.hpA.1.trans N.hpA.2
  obtain ⟨hA0, hA1⟩ := card_pos_le hAn
  obtain ⟨hB0, hB1⟩ := card_pos_le hBn
  have hn2 : 0 < n ^ 2 := by positivity
  set α := (A.card : ℝ) / n with hα
  have eA : (A.card : ℝ) = α * n := (div_mul_cancel₀ _ hn.ne').symm
  have hα0 : 0 < α := div_pos hA0 hn
  clear_value α
  have eB : ((Aᶜ).card : ℝ) = (1 - α) * n := by rw [card_compl_real, eA]; ring
  have eB' : ((Aᶜ).card : ℝ) / n = 1 - α := by rw [eB, mul_div_assoc, div_self hn.ne', mul_one]
  have hα1 : α < 1 := by
    have : 0 < (1 - α) * n := eB ▸ hB0
    have := pos_of_mul_pos_left this hn.le
    linarith
  have hσ : 0 < φ α / α := div_pos (pos h hα0 hα1.le) hα0
  have hφB : 0 < φ (1 - α) := pos h (by linarith) (by linarith)
  have hσ' : 0 < φ (1 - α) / (1 - α) := div_pos hφB (by linarith)
  -- few pairs are not typical
  have hnt : ((nontyp G (odd A) (γ * n)).card : ℝ) ≤ κ * n ^ 2 := by
    have h1 := (card_nontyp_mul_le G (odd A) (γ * n)).trans hdiff
    have h2 := mul_le_mul_of_nonneg_right hκ (by positivity : 0 ≤ n ^ 3)
    have h3 : ((nontyp G (odd A) (γ * n)).card : ℝ) * (γ * n) ≤ κ * n ^ 2 * (γ * n) := by
      calc _ ≤ D * n ^ 3 := h1
        _ ≤ κ * γ * n ^ 3 := h2
        _ = _ := by ring
    exact le_of_mul_le_mul_right h3 (by positivity)
  -- fact (i)
  have hi : ∀ x, (dg (G.nbhd v) A x : ℝ) < γ₁ * n ∨ (dg (G.nbhd v) Aᶜ x : ℝ) < γ₁ * n := by
    intro x
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have h3 := (constraint_i G A v hG x).trans hdiff
    have hg1 : 1 ≤ γ₁ * n := by rwa [div_le_iff₀ hn] at hγ₁
    have h4 : (γ₁ * n) ^ 2 - γ₁ * n ≤ (dg (G.nbhd v) A x : ℝ) ^ 2 - dg (G.nbhd v) A x := by
      nlinarith [mul_nonneg (sub_nonneg.2 h1)
        (by linarith : (0 : ℝ) ≤ dg (G.nbhd v) A x + γ₁ * n - 1)]
    have h5 : ((γ₁ * n) ^ 2 - γ₁ * n) * (γ₁ * n)
        ≤ ((dg (G.nbhd v) A x : ℝ) ^ 2 - dg (G.nbhd v) A x) * dg (G.nbhd v) Aᶜ x :=
      mul_le_mul h4 h2 (by linarith) (by nlinarith)
    have h6 : ((γ₁ * n) ^ 2 - γ₁ * n) * (γ₁ * n) = (γ₁ ^ 2 - γ₁ / n) * γ₁ * n ^ 3 := by
      field_simp
    have h7 := mul_lt_mul_of_pos_right hγ₁' (by positivity : 0 < n ^ 3)
    linarith
  -- facts (ii) and (iii)
  have hii : κ * n ^ 2 < cnt (G.nbhd v) A A →
      (cnt (G.nbhd v) Aᶜ Aᶜ : ℝ) ≤ 2 * γ * (1 - α) * n ^ 2 := fun h1 => by
    have := constraint_ii G A v hG (γ * n) (by exact_mod_cast hnt.trans_lt h1)
    rw [eB] at this
    linarith
  have hiii : κ * n ^ 2 < cnt (G.nbhd v) A Aᶜ →
      (cnt (G.nbhd v) A A : ℝ) ≤ 2 * γ' * α * n ^ 2 := fun h1 => by
    have h2 := constraint_iii G A v hG (γ * n) (by exact_mod_cast hnt.trans_lt h1)
    have h3 : γ * n + 1 ≤ γ' * n := by
      have := mul_le_mul_of_nonneg_right hγ' hn.le
      rwa [add_mul, one_div, inv_mul_cancel₀ hn.ne'] at this
    have h4 := mul_le_mul_of_nonneg_right h3 hA0.le
    rw [eA] at h2 h4
    nlinarith
  -- the lower bound for the link
  have hqv := mul_le_mul_of_nonneg_left (hq v) hn.le
  have hq1 := q_le hn hs hΛ hρ A (hα ▸ hA) (hα ▸ hB) h0 N.hpA.1 N.hpB.1 N.hp0.1 v
  have hq2 := mul_le_mul_of_nonneg_left hnt (by positivity : 0 ≤ 1 / 2 * Λ)
  have hN := nbr_symm G v
  have hρ' : ∀ x, ((G.nbhd v x).card : ℝ) ≤ ρ * n := fun x => hρ v x
  rw [card_symmDiff_link_KAB]
  have hKA := card_symmDiff_link_KA_le (G := G) A v
  -- normalised numbers of pairs
  obtain ⟨e1, he1⟩ : ∃ e1, (cnt (G.nbhd v) A A : ℝ) = e1 * n ^ 2 :=
    ⟨cnt (G.nbhd v) A A / n ^ 2, by field_simp⟩
  obtain ⟨e2, he2⟩ : ∃ e2, (cnt (G.nbhd v) A Aᶜ : ℝ) = e2 * n ^ 2 :=
    ⟨cnt (G.nbhd v) A Aᶜ / n ^ 2, by field_simp⟩
  obtain ⟨e3, he3⟩ : ∃ e3, (cnt (G.nbhd v) Aᶜ Aᶜ : ℝ) = e3 * n ^ 2 :=
    ⟨cnt (G.nbhd v) Aᶜ Aᶜ / n ^ 2, by field_simp⟩
  have p1 : 0 ≤ e1 := nonneg_of_mul_nonneg_left (he1 ▸ Nat.cast_nonneg _) hn2
  have p2 : 0 ≤ e2 := nonneg_of_mul_nonneg_left (he2 ▸ Nat.cast_nonneg _) hn2
  have p3 : 0 ≤ e3 := nonneg_of_mul_nonneg_left (he3 ▸ Nat.cast_nonneg _) hn2
  by_cases hAB : (cnt (G.nbhd v) A Aᶜ : ℝ) ≤ κ * n ^ 2
  · by_cases hAA : (cnt (G.nbhd v) A A : ℝ) ≤ κ * n ^ 2
    · exfalso
      have h1 := phi_I2 (G.nbhd v) h hs hn hN hρ' A hBn
      have h2 : (cnt (G.nbhd v) Aᶜ Aᶜ : ℝ) ≤ (Aᶜ).card * (Aᶜ).card := by
        exact_mod_cast cnt_le (G.nbhd v) Aᶜ Aᶜ
      rw [eB', eB, he1, he2] at h1
      rw [he3, eB] at h2
      rw [he1, he2, he3] at hq1
      rw [he2] at hAB
      rw [he1] at hAA
      refine real_I2 N p1 (le_of_mul_le_mul_right hAA hn2) p2 (le_of_mul_le_mul_right hAB hn2)
        (e3 := e3) (le_of_mul_le_mul_right (h2.trans (le_of_eq (by ring))) hn2)
        (le_of_mul_le_mul_right ?_ hn2)
      linarith
    · right
      have h1 := phi_I1 (G.nbhd v) h hs hn hN hρ' A hAn
      rw [← hα] at h1
      have h2 := hii (not_le.1 hAA)
      rw [he1, he2, he3] at h1 hq1
      rw [he2] at hAB
      rw [he3] at h2
      have := real_I1 N hσ (e1 := e1) p2 (le_of_mul_le_mul_right hAB hn2) p3
        (le_of_mul_le_mul_right h2 hn2) (le_of_mul_le_mul_right (by linarith) hn2)
      rw [he1, he2, he3, eA] at hKA
      have := mul_le_mul_of_nonneg_right this hn2.le
      linarith
  · left
    have h1 := phi_II (G.nbhd v) h hs hΛ hn hN hρ' A hAn hBn (γ₁ * n) hi
    have h2 := hiii (not_le.1 hAB)
    set E := cnt (G.nbhd v) A (B2 (G.nbhd v) A (γ₁ * n)) with hE
    have hc1 : (E : ℝ) ≤ A.card * (B2 (G.nbhd v) A (γ₁ * n)).card := by
      exact_mod_cast cnt_le (G.nbhd v) A _
    have hc2 : (cnt (G.nbhd v) A Aᶜ : ℝ) = cnt (G.nbhd v) A (B1 (G.nbhd v) A (γ₁ * n)) + E := by
      rw [hE, ← Nat.cast_add, B1, B2, cnt_filter_right]
    have hc3 := cnt_B1_le (G.nbhd v) A (γ₁ * n)
    rw [cnt_comm _ hN] at hc3
    have hc4 : (cnt (G.nbhd v) Aᶜ Aᶜ : ℝ) ≤ (B1 (G.nbhd v) A (γ₁ * n)).card * (Aᶜ).card
        + γ₁ * n * (B2 (G.nbhd v) A (γ₁ * n)).card := by
      have e : (cnt (G.nbhd v) Aᶜ Aᶜ : ℝ) = cnt (G.nbhd v) (B1 (G.nbhd v) A (γ₁ * n)) Aᶜ
          + cnt (G.nbhd v) (B2 (G.nbhd v) A (γ₁ * n)) Aᶜ := by
        rw [← Nat.cast_add, B1, B2, cnt_filter_left]
      have e1 : (cnt (G.nbhd v) (B1 (G.nbhd v) A (γ₁ * n)) Aᶜ : ℝ)
          ≤ (B1 (G.nbhd v) A (γ₁ * n)).card * (Aᶜ).card := by
        exact_mod_cast cnt_le (G.nbhd v) _ Aᶜ
      have e2 := cnt_B2_le (G.nbhd v) A (γ₁ * n) hi
      linarith
    have hsum := card_B1_add_card_B2 (G.nbhd v) A (γ₁ * n)
    obtain ⟨t, ht⟩ : ∃ t, ((B1 (G.nbhd v) A (γ₁ * n)).card : ℝ) = t * n :=
      ⟨(B1 (G.nbhd v) A (γ₁ * n)).card / n, (div_mul_cancel₀ _ hn.ne').symm⟩
    obtain ⟨E', hE'⟩ : ∃ E', (E : ℝ) = E' * n ^ 2 := ⟨E / n ^ 2, (div_mul_cancel₀ _ hn2.ne').symm⟩
    have hB2 : ((B2 (G.nbhd v) A (γ₁ * n)).card : ℝ) = (1 - α - t) * n := by
      rw [eB, ht] at hsum; linarith
    have t0 : 0 ≤ t := nonneg_of_mul_nonneg_left (ht ▸ Nat.cast_nonneg _) hn
    have t1 : 0 ≤ 1 - α - t := nonneg_of_mul_nonneg_left (hB2 ▸ Nat.cast_nonneg _) hn
    rw [ht] at hc3 h1 hc4
    rw [hB2] at hc1 h1 hc4
    rw [hE'] at hc1 hc2 h1
    rw [he2] at hc2
    rw [← hα, eB', he1] at h1
    rw [he1, he2, he3] at hq1
    rw [he1] at h2
    rw [he3, eB] at hc4
    rw [eA] at hc1
    have hcB1 : (0 : ℝ) ≤ cnt (G.nbhd v) A (B1 (G.nbhd v) A (γ₁ * n)) := Nat.cast_nonneg _
    have hg0 : 0 ≤ γ₁ := le_trans (by positivity) hγ₁
    have := real_II N hα1 hg0 hσ hσ' hφB.le (e1 := e1) (e2 := e2) (e3 := e3) (E := E') (t := t) p1
      (le_of_mul_le_mul_right h2 hn2)
      (le_of_mul_le_mul_right (by linarith) hn2)
      (le_of_mul_le_mul_right (by linarith) hn2)
      (le_of_mul_le_mul_right (by linarith) hn2) t0 (by linarith)
      (le_of_mul_le_mul_right (by linarith) hn2)
      (le_of_mul_le_mul_right (by linarith) hn2)
    rw [he1, he2, he3, eA]
    have := mul_le_mul_of_nonneg_right this hn2.le
    linarith

end Three.Exact
