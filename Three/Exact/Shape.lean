import Three.Exact.Constraints

/-! # Step 2: the shape of the links

The numbers are free parameters; the conditions on them are collected in `Nums`. -/

set_option linter.unusedSectionVars false

namespace Three.Exact

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {φ : ℝ → ℝ} {ρ Λ : ℝ}

local notation "n" => (Fintype.card V : ℝ)

/-- The conditions on the numbers in Step 2. Here `α = |A| / n`, `γ` is the tolerance for typical pairs, `γ' ≥ γ + 1 / n`,
`κ` bounds the number of pairs that are not typical, `pA`, `pB`, `p0` and `Λ` are slopes of `φ`, and `Q` is the least contribution. -/
structure Nums (φ : ℝ → ℝ) (α γ γ' γ₁ κ Λ pA pB p0 ξ Q ηA ηB : ℝ) : Prop where
  hpA : 0 ≤ pA ∧ pA ≤ Λ
  hpB : 0 ≤ pB ∧ pB ≤ Λ
  hp0 : 0 ≤ p0 ∧ p0 ≤ Λ
  inB : (1 - α) * φ (1 - α) + 1 / 2 * (1 - α) ^ 2 * p0 + 9 / 2 * Λ * κ < Q
  typeB : (φ α / α + 1 / 2 * pB) * (2 * κ + 2 * γ * (1 - α) + α ^ 2 - ηB) ≤ Q - 3 * Λ * (κ + γ * (1 - α))
  gap : φ (1 - α) + 1 / 2 * (1 - α) * p0 < α * (φ α / α + φ (1 - α) / (1 - α) + pA)
  xi : α * (1 - α) * (φ α / α + φ (1 - α) / (1 - α) + pA) - Q + 3 * Λ * (γ' * α + γ₁ * (1 - α))
    ≤ ξ * (α * (φ α / α + φ (1 - α) / (1 - α) + pA) - (φ (1 - α) + 1 / 2 * (1 - α) * p0))
  typeA : (φ α / α + φ (1 - α) / (1 - α) + pA)
      * (2 * γ' * α + ξ * (1 - α) + γ₁ * (1 - α) + 2 * α * (1 - α) - ηA)
    ≤ 2 * (Q - 3 * Λ * (γ' * α + γ₁ * (1 - α)) - ξ * (φ (1 - α) + 1 / 2 * (1 - α) * p0))

section Sums

variable (N : V → Finset V)

theorem phi_split (h : StrictAdmissible φ) (hs : Slope φ ρ Λ) {m s t : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (h0 : 0 ≤ s) (hsm : s ≤ m) (ht : 0 ≤ t) (hst : s + t ≤ ρ) :
    φ (s + t) ≤ φ m / m * s + Λ * t := by
  have h1 := hs s (s + t) h0 (by linarith) hst
  have h2 := superlinear h h0 hsm hm1
  have h3 : φ s ≤ φ m / m * s := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm0]; exact h2
  have h4 : Λ * (s + t - s) = Λ * t := by ring
  linarith

/-- The scaled form for numbers of vertices. -/
theorem phi_split' (h : StrictAdmissible φ) (hs : Slope φ ρ Λ) (hn : 0 < n) {m s t : ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ n) (h0 : 0 ≤ s) (hsm : s ≤ m) (ht : 0 ≤ t) (hst : s + t ≤ ρ * n) :
    n * φ ((s + t) / n) ≤ φ (m / n) / (m / n) * s + Λ * t := by
  have h1 := phi_split h hs (m := m / n) (s := s / n) (t := t / n) (by positivity)
    ((div_le_one hn).2 hm1) (by positivity) (by gcongr) (by positivity)
    (by rw [← add_div, div_le_iff₀ hn]; exact hst)
  rw [← add_div] at h1
  calc n * φ ((s + t) / n) ≤ n * (φ (m / n) / (m / n) * (s / n) + Λ * (t / n)) :=
        mul_le_mul_of_nonneg_left h1 hn.le
    _ = _ := by field_simp

theorem card_pos_le {A : Finset V} (h : A.Nonempty) : 0 < (A.card : ℝ) ∧ (A.card : ℝ) ≤ n :=
  ⟨by exact_mod_cast h.card_pos, by exact_mod_cast Finset.card_le_univ A⟩

/-- Case I, first subcase. -/
theorem phi_I1 (h : StrictAdmissible φ) (hs : Slope φ ρ Λ) (hn : 0 < n)
    (hN : ∀ x y, y ∈ N x ↔ x ∈ N y) (hρ : ∀ x, ((N x).card : ℝ) ≤ ρ * n) (A : Finset V)
    (hA : A.Nonempty) :
    n * ∑ x, φ (((N x).card : ℝ) / n) ≤ φ (A.card / n) / (A.card / n) * cnt N A A
      + Λ * (2 * cnt N A Aᶜ + cnt N Aᶜ Aᶜ) := by
  obtain ⟨hA0, hA1⟩ := card_pos_le hA
  have h1 : ∑ x ∈ A, n * φ (((N x).card : ℝ) / n)
      ≤ φ (A.card / n) / (A.card / n) * cnt N A A + Λ * cnt N A Aᶜ + 0 * cnt N A A + 0 * A.card := by
    refine sum_le_cnt N A A Aᶜ A _ _ _ _ _ fun x _ => ?_
    have e := card_eq_real N A x
    have h1 := hρ x
    rw [e] at h1 ⊢
    have := phi_split' h hs hn hA0 hA1 (Nat.cast_nonneg (dg N A x)) (dg_le_card_real N A x)
      (Nat.cast_nonneg (dg N Aᶜ x)) h1
    linarith
  have h2 : ∑ x ∈ Aᶜ, n * φ (((N x).card : ℝ) / n)
      ≤ Λ * cnt N Aᶜ A + Λ * cnt N Aᶜ Aᶜ + 0 * cnt N Aᶜ A + 0 * (Aᶜ).card := by
    refine sum_le_cnt N Aᶜ A Aᶜ A _ _ _ _ _ fun x _ => ?_
    have e := card_eq_real N A x
    have h1 := hρ x
    have := phi_split' h hs hn hA0 hA1 le_rfl hA0.le (Nat.cast_nonneg (N x).card)
      (by linarith)
    rw [zero_add] at this
    rw [e] at this ⊢
    linarith
  have hc : cnt N Aᶜ A = cnt N A Aᶜ := cnt_comm N hN _ _
  rw [Finset.mul_sum, ← Finset.sum_add_sum_compl A]
  rw [hc] at h2
  linarith

/-- Case I, second subcase. -/
theorem phi_I2 (h : StrictAdmissible φ) (hs : Slope φ ρ Λ) (hn : 0 < n)
    (hN : ∀ x y, y ∈ N x ↔ x ∈ N y) (hρ : ∀ x, ((N x).card : ℝ) ≤ ρ * n) (A : Finset V)
    (hB : (Aᶜ).Nonempty) :
    n * ∑ x, φ (((N x).card : ℝ) / n) ≤ Λ * (cnt N A A + 2 * cnt N A Aᶜ)
      + n * φ ((Aᶜ).card / n) * (Aᶜ).card := by
  obtain ⟨hB0, hB1⟩ := card_pos_le hB
  have h1 : ∑ x ∈ A, n * φ (((N x).card : ℝ) / n)
      ≤ Λ * cnt N A A + Λ * cnt N A Aᶜ + 0 * cnt N A A + 0 * A.card := by
    refine sum_le_cnt N A A Aᶜ A _ _ _ _ _ fun x _ => ?_
    have e := card_eq_real N A x
    have h1 := hρ x
    have := phi_split' h hs hn hB0 hB1 le_rfl hB0.le (Nat.cast_nonneg (N x).card)
      (by linarith)
    rw [zero_add] at this
    rw [e] at this ⊢
    linarith
  have h2 : ∑ x ∈ Aᶜ, n * φ (((N x).card : ℝ) / n)
      ≤ Λ * cnt N Aᶜ A + 0 * cnt N Aᶜ A + 0 * cnt N Aᶜ A + n * φ ((Aᶜ).card / n) * (Aᶜ).card := by
    refine sum_le_cnt N Aᶜ A A A _ _ _ _ _ fun x _ => ?_
    have e := card_eq_real N A x
    have h1 := hρ x
    rw [e] at h1 ⊢
    have h2 := phi_split' h hs hn hB0 hB1 (Nat.cast_nonneg (dg N Aᶜ x)) (dg_le_card_real N Aᶜ x)
      (Nat.cast_nonneg (dg N A x)) (by linarith)
    have h3 := pos h (t := (Aᶜ).card / n) (by positivity) ((div_le_one hn).2 hB1)
    have h4 : φ ((Aᶜ).card / n) / ((Aᶜ).card / n) * dg N Aᶜ x ≤ n * φ ((Aᶜ).card / n) := by
      calc _ ≤ φ ((Aᶜ).card / n) / ((Aᶜ).card / n) * (Aᶜ).card :=
            mul_le_mul_of_nonneg_left (dg_le_card_real N Aᶜ x) (by positivity)
        _ = _ := by field_simp
    rw [add_comm (dg N Aᶜ x : ℝ)] at h2
    linarith
  have hc : cnt N Aᶜ A = cnt N A Aᶜ := cnt_comm N hN _ _
  rw [Finset.mul_sum, ← Finset.sum_add_sum_compl A]
  rw [hc] at h2
  linarith

/-- The vertices outside `A` with fewer than `g` neighbours in `A`. -/
noncomputable def B1 (A : Finset V) (g : ℝ) : Finset V := Aᶜ.filter fun x => (dg N A x : ℝ) < g

/-- The vertices outside `A` with at least `g` neighbours in `A`. -/
noncomputable def B2 (A : Finset V) (g : ℝ) : Finset V := Aᶜ.filter fun x => ¬ (dg N A x : ℝ) < g

theorem card_B1_add_card_B2 (A : Finset V) (g : ℝ) :
    ((B1 N A g).card : ℝ) + (B2 N A g).card = (Aᶜ).card := by
  rw [B1, B2, ← Nat.cast_add, Finset.card_filter_add_card_filter_not]

theorem cnt_B1_le (A : Finset V) (g : ℝ) : (cnt N (B1 N A g) A : ℝ) ≤ g * (B1 N A g).card := by
  unfold cnt
  rw [Nat.cast_sum]
  calc ∑ x ∈ B1 N A g, (dg N A x : ℝ) ≤ ∑ _x ∈ B1 N A g, g :=
        sum_le_sum fun x hx => (mem_filter.1 hx).2.le
    _ = g * (B1 N A g).card := by simp [mul_comm]

theorem cnt_B2_le (A : Finset V) (g : ℝ)
    (hi : ∀ x, (dg N A x : ℝ) < g ∨ (dg N Aᶜ x : ℝ) < g) :
    (cnt N (B2 N A g) Aᶜ : ℝ) ≤ g * (B2 N A g).card := by
  unfold cnt
  rw [Nat.cast_sum]
  calc ∑ x ∈ B2 N A g, (dg N Aᶜ x : ℝ) ≤ ∑ _x ∈ B2 N A g, g :=
        sum_le_sum fun x hx => ((hi x).resolve_left (mem_filter.1 hx).2).le
    _ = g * (B2 N A g).card := by simp [mul_comm]

/-- Case II. -/
theorem phi_II (h : StrictAdmissible φ) (hs : Slope φ ρ Λ) (hΛ : 0 ≤ Λ) (hn : 0 < n)
    (hN : ∀ x y, y ∈ N x ↔ x ∈ N y) (hρ : ∀ x, ((N x).card : ℝ) ≤ ρ * n) (A : Finset V)
    (hA : A.Nonempty) (hB : (Aᶜ).Nonempty) (g : ℝ)
    (hi : ∀ x, (dg N A x : ℝ) < g ∨ (dg N Aᶜ x : ℝ) < g) :
    n * ∑ x, φ (((N x).card : ℝ) / n) ≤
      (φ (A.card / n) / (A.card / n) + φ ((Aᶜ).card / n) / ((Aᶜ).card / n)) * cnt N A (B2 N A g)
      + Λ * (cnt N A A + 2 * (g * (B1 N A g).card) + g * (B2 N A g).card)
      + n * φ ((Aᶜ).card / n) * (B1 N A g).card := by
  obtain ⟨hA0, hA1⟩ := card_pos_le hA
  obtain ⟨hB0, hB1⟩ := card_pos_le hB
  -- vertices of `A`
  have h1 : ∑ x ∈ A, n * φ (((N x).card : ℝ) / n)
      ≤ φ ((Aᶜ).card / n) / ((Aᶜ).card / n) * cnt N A (B2 N A g) + Λ * cnt N A A
        + Λ * cnt N A (B1 N A g) + 0 * A.card := by
    refine sum_le_cnt N A (B2 N A g) A (B1 N A g) _ _ _ _ _ fun x _ => ?_
    have e := card_eq_real N A x
    have e' : (dg N Aᶜ x : ℝ) = dg N (B1 N A g) x + dg N (B2 N A g) x := by
      rw [← Nat.cast_add, B1, B2, dg_filter_add]
    have h1 := hρ x
    have h2 := dg_le_card_real N (B2 N A g) x
    have h3 := card_B1_add_card_B2 N A g
    have h4 : (0 : ℝ) ≤ (B1 N A g).card := Nat.cast_nonneg _
    rw [e, e'] at h1 ⊢
    have := phi_split' h hs hn hB0 hB1 (s := dg N (B2 N A g) x) (t := dg N A x + dg N (B1 N A g) x)
      (Nat.cast_nonneg _) (by linarith) (by positivity) (by linarith)
    rw [show (dg N (B2 N A g) x : ℝ) + (dg N A x + dg N (B1 N A g) x)
      = dg N A x + (dg N (B1 N A g) x + dg N (B2 N A g) x) by ring] at this
    linarith
  -- vertices of `B2`
  have h2 : ∑ x ∈ B2 N A g, n * φ (((N x).card : ℝ) / n)
      ≤ φ (A.card / n) / (A.card / n) * cnt N (B2 N A g) A + Λ * cnt N (B2 N A g) Aᶜ
        + 0 * cnt N (B2 N A g) A + 0 * (B2 N A g).card := by
    refine sum_le_cnt N (B2 N A g) A Aᶜ A _ _ _ _ _ fun x _ => ?_
    have e := card_eq_real N A x
    have h1 := hρ x
    rw [e] at h1 ⊢
    have := phi_split' h hs hn hA0 hA1 (Nat.cast_nonneg (dg N A x)) (dg_le_card_real N A x)
      (Nat.cast_nonneg (dg N Aᶜ x)) h1
    linarith
  -- vertices of `B1`
  have h3 : ∑ x ∈ B1 N A g, n * φ (((N x).card : ℝ) / n)
      ≤ Λ * cnt N (B1 N A g) A + 0 * cnt N (B1 N A g) A + 0 * cnt N (B1 N A g) A
        + n * φ ((Aᶜ).card / n) * (B1 N A g).card := by
    refine sum_le_cnt N (B1 N A g) A A A _ _ _ _ _ fun x _ => ?_
    have e := card_eq_real N A x
    have h1 := hρ x
    rw [e] at h1 ⊢
    have h2 := phi_split' h hs hn hB0 hB1 (Nat.cast_nonneg (dg N Aᶜ x)) (dg_le_card_real N Aᶜ x)
      (Nat.cast_nonneg (dg N A x)) (by linarith)
    have h3 := pos h (t := (Aᶜ).card / n) (by positivity) ((div_le_one hn).2 hB1)
    have h4 : φ ((Aᶜ).card / n) / ((Aᶜ).card / n) * dg N Aᶜ x ≤ n * φ ((Aᶜ).card / n) := by
      calc _ ≤ φ ((Aᶜ).card / n) / ((Aᶜ).card / n) * (Aᶜ).card :=
            mul_le_mul_of_nonneg_left (dg_le_card_real N Aᶜ x) (by positivity)
        _ = _ := by field_simp
    rw [add_comm (dg N Aᶜ x : ℝ)] at h2
    linarith
  have hsplit : ∑ x, n * φ (((N x).card : ℝ) / n) = ∑ x ∈ A, n * φ (((N x).card : ℝ) / n)
      + (∑ x ∈ B1 N A g, n * φ (((N x).card : ℝ) / n) + ∑ x ∈ B2 N A g, n * φ (((N x).card : ℝ) / n)) := by
    rw [← Finset.sum_add_sum_compl A, B1, B2, Finset.sum_filter_add_sum_filter_not]
  have hc1 : cnt N (B2 N A g) A = cnt N A (B2 N A g) := cnt_comm N hN _ _
  have hc2 : cnt N A (B1 N A g) = cnt N (B1 N A g) A := cnt_comm N hN _ _
  have hb1 := mul_le_mul_of_nonneg_left (cnt_B1_le N A g) hΛ
  have hb2 := mul_le_mul_of_nonneg_left (cnt_B2_le N A g hi) hΛ
  rw [Finset.mul_sum, hsplit]
  rw [hc1] at h2
  rw [hc2] at h1
  linarith

end Sums

section Real

variable {α γ γ' γ₁ κ pA pB p0 ξ Q ηA ηB : ℝ}

theorem real_I2 (N : Nums φ α γ γ' γ₁ κ Λ pA pB p0 ξ Q ηA ηB) {e1 e2 e3 : ℝ} (h1 : 0 ≤ e1)
    (h1' : e1 ≤ κ) (h2 : 0 ≤ e2) (h2' : e2 ≤ κ) (h3 : e3 ≤ (1 - α) ^ 2)
    (hQ : Q ≤ Λ * (e1 + 2 * e2) + φ (1 - α) * (1 - α) + 1 / 2 * pB * e1 + pA * e2 + 1 / 2 * p0 * e3) :
    False := by
  have k1 := mul_le_mul_of_nonneg_right N.hpB.2 h1
  have k2 := mul_le_mul_of_nonneg_right N.hpA.2 h2
  have k3 := mul_le_mul_of_nonneg_left h3 N.hp0.1
  have hΛ : 0 ≤ Λ := N.hpA.1.trans N.hpA.2
  have k4 := mul_le_mul_of_nonneg_left h1' hΛ
  have k5 := mul_le_mul_of_nonneg_left h2' hΛ
  have := N.inB
  linarith

theorem real_I1 (N : Nums φ α γ γ' γ₁ κ Λ pA pB p0 ξ Q ηA ηB) (hσ : 0 < φ α / α) {e1 e2 e3 : ℝ}
    (h2 : 0 ≤ e2) (h2' : e2 ≤ κ) (h3 : 0 ≤ e3) (h3' : e3 ≤ 2 * γ * (1 - α))
    (hQ : Q ≤ φ α / α * e1 + Λ * (2 * e2 + e3) + 1 / 2 * pB * e1 + pA * e2 + 1 / 2 * p0 * e3) :
    2 * e2 + e3 + α ^ 2 - e1 ≤ ηB := by
  have k2 := mul_le_mul_of_nonneg_right N.hpA.2 h2
  have k3 := mul_le_mul_of_nonneg_right N.hp0.2 h3
  have hΛ : 0 ≤ Λ := N.hpA.1.trans N.hpA.2
  have k4 := mul_le_mul_of_nonneg_left h2' hΛ
  have k5 := mul_le_mul_of_nonneg_left h3' hΛ
  have k6 := N.typeB
  by_contra hc
  have k7 : e1 < 2 * κ + 2 * γ * (1 - α) + α ^ 2 - ηB := by linarith
  have k8 : 0 < φ α / α + 1 / 2 * pB := by linarith [N.hpB.1]
  have k9 := mul_lt_mul_of_pos_left k7 k8
  linarith

theorem real_II (N : Nums φ α γ γ' γ₁ κ Λ pA pB p0 ξ Q ηA ηB) (hα1 : α < 1)
    (hγ : 0 ≤ γ₁) (hσ : 0 < φ α / α) (hσ' : 0 < φ (1 - α) / (1 - α)) (hφ : 0 ≤ φ (1 - α)) {e1 e2 e3 E t : ℝ}
    (h1 : 0 ≤ e1) (h1' : e1 ≤ 2 * γ' * α) (h2 : E ≤ e2) (h2' : e2 ≤ E + γ₁ * t)
    (h3 : e3 ≤ t * (1 - α) + γ₁ * (1 - α - t)) (ht : 0 ≤ t) (ht1 : t ≤ 1 - α)
    (hE : E ≤ α * (1 - α - t))
    (hQ : Q ≤ (φ α / α + φ (1 - α) / (1 - α)) * E + Λ * (e1 + 2 * (γ₁ * t) + γ₁ * (1 - α - t))
      + φ (1 - α) * t + 1 / 2 * pB * e1 + pA * e2 + 1 / 2 * p0 * e3) :
    e1 + e3 + 2 * α * (1 - α) - 2 * e2 ≤ ηA := by
  have hΛ : 0 ≤ Λ := N.hpA.1.trans N.hpA.2
  set σ := φ α / α + φ (1 - α) / (1 - α) + pA with hσdef
  set t0 := φ (1 - α) + 1 / 2 * (1 - α) * p0 with ht0
  have hσ0 : 0 < σ := by linarith [N.hpA.1]
  have k1 := mul_le_mul_of_nonneg_right N.hpB.2 h1
  have k2 := mul_le_mul_of_nonneg_left h2' N.hpA.1
  have k2' := mul_le_mul_of_nonneg_right N.hpA.2 (mul_nonneg hγ ht)
  have k3 := mul_le_mul_of_nonneg_left h3 N.hp0.1
  have k3' := mul_le_mul_of_nonneg_right N.hp0.2 (mul_nonneg hγ (sub_nonneg.2 ht1))
  have k4 := mul_le_mul_of_nonneg_left h1' hΛ
  have k5 : 0 ≤ Λ * (γ₁ * (1 - α - t)) := mul_nonneg hΛ (mul_nonneg hγ (sub_nonneg.2 ht1))
  have key : Q ≤ σ * E + 3 * Λ * (γ' * α + γ₁ * (1 - α)) + t * t0 := by
    rw [hσdef, ht0]; linarith
  have k6 := mul_le_mul_of_nonneg_left hE hσ0.le
  have g : 0 < α * σ - t0 := sub_pos.2 N.gap
  have hxi := N.xi
  rw [← hσdef, ← ht0] at hxi
  have k7 : t ≤ ξ := by
    refine le_of_mul_le_mul_right ?_ g
    refine le_trans ?_ hxi
    linarith
  have h4 := N.typeA
  rw [← hσdef, ← ht0] at h4
  have t00 : 0 ≤ t0 := by
    have := mul_nonneg (sub_nonneg.2 hα1.le) N.hp0.1
    rw [ht0]; linarith
  have k8 := mul_le_mul_of_nonneg_right k7 t00
  have k9 := mul_le_mul_of_nonneg_right k7 (sub_nonneg.2 hα1.le)
  have k10 : 0 ≤ γ₁ * t := mul_nonneg hγ ht
  by_contra hc
  have k11 : 2 * E < 2 * γ' * α + ξ * (1 - α) + γ₁ * (1 - α) + 2 * α * (1 - α) - ηA := by
    linarith
  have k12 := mul_lt_mul_of_pos_left k11 hσ0
  linarith

end Real

end Three.Exact
