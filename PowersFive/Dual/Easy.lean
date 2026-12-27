import PowersFive.Dual.Sound
import PowersFive.Dual.Reduce

/-!
# Certificates in linear form, and the region where the edge bound is enough

* `Lin`: everything that has to be checked for one position of `S`, except the final inequality; `Lin.certS`, `Lin.certE` give `Cert`.
* `easy`: where `(40/81) a ^ (p - 1) < L(p)` with a margin, the bound follows from the number of edges alone.
* `half`: this is so for `a ≤ 1/2` and `P₀ ≤ p ≤ 6`, for every `P₀ > 1`.
-/

namespace PowersFive.Dual

open Finset Powers

/-! ## The linear form -/

/-- The conditions of `ValidOfDom` together with the bound `K`. -/
structure Lin {N : ℕ} (D : Mult N) (K p a kap X Z γ : ℝ) (H : List (ℝ × ℝ)) (L : List Piece) : Prop where
  wJ : 0 ≤ D.wJ
  wJ_le : D.wJ ≤ K
  mu : ∀ i, 0 ≤ D.mu i
  mu_le : ∀ i, D.mu i ≤ K
  nu : ∀ k, 0 ≤ D.nu k
  om : ∀ k i, 0 ≤ D.om k i
  edge : ∀ ε ∈ etys, 0 ≤ ∑ i, (ε i : ℝ) * D.Lam (pred ε i) i
  dom : ∀ τ ∈ tys, ∀ l ∈ L, Dom D p a kap X Z γ H l τ

variable {N : ℕ} {D : Mult N} {K p a kap X Z γ : ℝ} {H : List (ℝ × ℝ)} {L : List Piece}

theorem Lin.bdd (h : Lin D K p a kap X Z γ H L) : D.Bdd K :=
  ⟨by rw [abs_of_nonneg h.wJ]; exact h.wJ_le, fun i => by rw [abs_of_nonneg (h.mu i)]; exact h.mu_le i⟩

theorem Lin.valid (h : Lin D K p a kap X Z γ H L) {g : ℝ} (hg : 1 / 32 ≤ g) (hp : 1 ≤ p) (hL : Covers g p a L) : Valid D g p a kap X Z H γ :=
  validOfDom N D g p a kap X Z γ H L (by linarith) hp hL h.wJ h.mu h.nu h.om h.edge h.dom

theorem atoms_nonneg (hX : 0 ≤ X) (hXa : X ≤ a) (hZ : 0 ≤ Z) (hZb : Z ≤ 1 - a) (i : Fin 4) : 0 ≤ atoms a X Z i := by
  fin_cases i <;> simp [atoms] <;> linarith

/-- A certificate of type S in linear form. -/
theorem Lin.certS (h : Lin D K p a kap X Z 0 H L) {g T σ δ γ : ℝ} (hg : 1 / 32 ≤ g) (hp : 1 ≤ p) (hL : Covers g p a L) (hT : T * g ≤ 24 * lam 5 p)
    (hX : 0 ≤ X) (hXa : X ≤ a) (hZ : 0 ≤ Z) (hZb : Z ≤ 1 - a) (hfin : D.rhs a X Z + σ ≤ T * D.den p a X Z) : Cert K σ δ γ p a kap X Z H := by
  refine Or.inl ⟨N, D, g, T, hg, hT, h.bdd, h.valid hg hp hL, ?_, hfin⟩
  exact add_nonneg h.wJ (mul_nonneg (by linarith) (sum_nonneg fun i _ => mul_nonneg (h.mu i) (atoms_nonneg hX hXa hZ hZb i)))

/-- A certificate of type E in linear form. -/
theorem Lin.certE (h : Lin D K p a kap X Z γ H L) {g T σ δ : ℝ} (hg : 1 / 32 ≤ g) (hp : 1 ≤ p) (hL : Covers g p a L) (hT : T * g ≤ 24 * lam 5 p)
    (hden : δ ≤ D.den p a X Z) (hfin : D.rhs a X Z ≤ T * D.den p a X Z) : Cert K σ δ γ p a kap X Z H :=
  Or.inr ⟨N, D, g, T, hg, hT, h.bdd, h.valid hg hp hL, hden, hfin⟩

/-- The cover with the nodes `0, 1 - a, 1/2, a`. -/
theorem covers_nodes {r₁ r₂ : ℝ} {g : ℝ} (hg : 0 < g) (hp : 1 ≤ p) (ha : 1 / 2 < a) (ha1 : a < 1) (h1 : (1 - a) ^ (p - 1) ≤ g * r₁)
    (h2 : (1 / 2) ^ (p - 1) ≤ g * r₂) (h3 : a ^ (p - 1) ≤ g) :
    Covers g p a [chord 0 0 (1 - a) r₁, chord (1 - a) r₁ (1 / 2) r₂, chord (1 / 2) r₂ a 1] := by
  refine chordsCover g p a 1 [(1 - a, r₁), (1 / 2, r₂), (a, 1)] hg hp (by linarith) rfl ?_ ?_
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact h1
    · exact h2
    · simpa using h3

/-! ## Only the number of edges -/

/-- The certificate that uses only the number of edges: `s ^ p ≤ a ^ (p - 1) s`. -/
theorem easy {Q : Set (ℝ × ℝ)} {σ : ℝ} (hσ : 0 < σ) (h : ∀ p a : ℝ, (p, a) ∈ Q → 1 ≤ p ∧ p ≤ 6 ∧ 0 < a ∧ a ≤ 1 ∧
    40 / 81 * a ^ (p - 1) + σ ≤ 24 * lam 5 p) : RangeOn Q := by
  refine (special Q).1 ⟨1, σ, 1, 1, hσ, one_pos, one_pos, fun p a hq => ?_⟩
  obtain ⟨hp, hp6, ha0, ha1, hl⟩ := h p a hq
  refine ⟨hp, hp6, ha1, 1, one_pos, le_rfl, fun ze th X Z _ _ _ _ _ _ _ => Or.inl ?_⟩
  have hu : ∑ i, atoms a X Z i = 1 := by rw [Fin.sum_univ_four]; simp [atoms]
  refine ⟨1, ⟨1, fun _ => 0, fun _ => a ^ (p - 1), fun _ _ => 1, fun _ _ => 0, fun _ => 0⟩, 1, 24 * lam 5 p, by norm_num, by linarith, ?_, ?_, ?_, ?_⟩
  · exact ⟨by simp, fun i => by simp⟩
  · refine ⟨fun _ => by positivity, fun _ _ => zero_le_one, fun ε _ => by simp, fun τ _ c hc => ?_⟩
    have hs : 0 ≤ ∑ i, c i := sum_nonneg fun i _ => hc.nonneg i
    have h1 := rpow_le_mul hp hs hc.sum
    simp only [Mult.val, Mult.coef, Mult.lin, gain, ← mul_sum]
    simp
    linarith
  · simp [Mult.den]
  · have h0 : ∀ l : List (Fin 4 → ℕ), (l.map fun _ => (0 : ℝ)).sum = 0 := fun l => by simp
    simp only [Mult.rhs, Mult.den, one_mul, mul_zero, zero_mul, hu, h0]
    simp
    exact hl

/-- For `a ≤ 1/2` the number of edges is enough: `2 (1/2) ^ p < (2/3) ^ p + (1/3) ^ p`. -/
theorem half {P₀ : ℝ} (hP : 1 < P₀) : RangeOn {q : ℝ × ℝ | P₀ ≤ q.1 ∧ q.1 ≤ 6 ∧ 0 < q.2 ∧ q.2 ≤ 1 / 2} := by
  rcases lt_or_ge 6 P₀ with hP6 | hP6
  · refine RangeOn.empty.mono fun q hq => ?_
    obtain ⟨h1, h2, -⟩ := hq
    linarith
  let f : ℝ → ℝ := fun p => (2 / 3 : ℝ) ^ p + (1 / 3 : ℝ) ^ p - 2 * (1 / 2 : ℝ) ^ p
  have hf : ContinuousOn f (Set.Icc P₀ 6) := by
    refine Continuous.continuousOn ?_
    exact ((Real.continuous_const_rpow (by norm_num)).add (Real.continuous_const_rpow (by norm_num))).sub
      (continuous_const.mul (Real.continuous_const_rpow (by norm_num)))
  obtain ⟨q, hq, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hP6) hf
  have hq0 : 0 < f q := by
    have h1 := (strictConvexOn_rpow (show 1 < q from hP.trans_le hq.1)).2 (Set.mem_Ici.2 (show (0 : ℝ) ≤ 2 / 3 by norm_num))
      (Set.mem_Ici.2 (show (0 : ℝ) ≤ 1 / 3 by norm_num)) (by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h1
    rw [show (1 / 2 : ℝ) * (2 / 3) + 1 / 2 * (1 / 3) = 1 / 2 by norm_num] at h1
    change 0 < (2 / 3 : ℝ) ^ q + (1 / 3 : ℝ) ^ q - 2 * (1 / 2 : ℝ) ^ q
    linarith
  refine easy (σ := 40 / 81 * f q) (by positivity) fun p a hpa => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hpa
  simp only at h1 h2 h3 h4
  have hp : 1 ≤ p := by linarith
  refine ⟨hp, h2, h3, by linarith, ?_⟩
  refine targetS p (2 / 3) _ hp (by norm_num) (by norm_num) ?_
  have h5 : f q ≤ f p := hmin (show p ∈ Set.Icc P₀ 6 from ⟨h1, h2⟩)
  have h6 : a ^ (p - 1) ≤ 2 * (1 / 2 : ℝ) ^ p := by
    refine (Real.rpow_le_rpow h3.le h4 (by linarith)).trans (le_of_eq ?_)
    rw [rpow_eq_mul hp (show (0 : ℝ) ≤ 1 / 2 by norm_num)]; ring
  have h7 : f p = (2 / 3 : ℝ) ^ p + (1 / 3 : ℝ) ^ p - 2 * (1 / 2 : ℝ) ^ p := rfl
  rw [show (1 - 2 / 3 : ℝ) = 1 / 3 by norm_num]
  have h8 : (4 * (2 / 3 : ℝ) ^ 3 * (1 / 3) + 4 * (2 / 3) * (1 / 3) ^ 3) * (2 / 3 : ℝ) ^ p + ((2 / 3) ^ 4 + 6 * (2 / 3) ^ 2 * (1 / 3) ^ 2) * (1 / 3 : ℝ) ^ p =
      40 / 81 * ((2 / 3 : ℝ) ^ p + (1 / 3 : ℝ) ^ p) := by ring
  rw [h8]
  linarith

end PowersFive.Dual
