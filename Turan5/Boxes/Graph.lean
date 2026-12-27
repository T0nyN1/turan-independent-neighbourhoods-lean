import Turan5.Middle
import Turan5.Boxes.Geometry

/-!
# Boxes of parameters: the part about 5-graphs

* `atomVec_eq`: the vector of the atoms is `pt a d y`.
* `rows_contra`: rows for all independent sets, convex hulls and a passed test give a contradiction.
* `zeta_le`: `ζ ≤ (41/81) b + 10⁻¹¹` for a low intercept, (3.23) of the paper with an error term.
-/

namespace Turan5.Boxes

open Finset Checker

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V] {G : FiveGraph V} {μ : V → ℝ} {A : Finset V} {η : ℝ}

theorem wt_nonneg (hμ : ∀ v, 0 ≤ μ v) (I : Finset V) : 0 ≤ wt μ I := Finset.sum_nonneg fun v _ => hμ v

/-- `μ(I ∩ A) = a - d`. -/
theorem wt_inter (μ : V → ℝ) (A I : Finset V) : wt μ (I ∩ A) = wt μ A - dOf μ A I := by
  unfold wt dOf wt
  rw [Finset.inter_comm, eq_sub_iff_add_eq, Finset.sum_inter_add_sum_sdiff]

theorem wt_eq (μ : V → ℝ) (A I : Finset V) : wt μ I = wt μ A - dOf μ A I + yOf μ A I := by
  rw [← wt_inter]
  unfold wt yOf wt
  rw [Finset.sum_inter_add_sum_sdiff]

theorem wt_compl (h : ∑ v, μ v = 1) (A : Finset V) : wt μ (univ \ A) = 1 - wt μ A := by
  unfold wt
  rw [eq_sub_iff_add_eq, Finset.sum_sdiff (Finset.subset_univ A), h]

theorem dOf_nonneg (hμ : ∀ v, 0 ≤ μ v) (A I : Finset V) : 0 ≤ dOf μ A I := wt_nonneg hμ _
theorem yOf_nonneg (hμ : ∀ v, 0 ≤ μ v) (A I : Finset V) : 0 ≤ yOf μ A I := wt_nonneg hμ _

theorem dOf_le (hμ : ∀ v, 0 ≤ μ v) (A I : Finset V) : dOf μ A I ≤ wt μ A :=
  Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun v _ _ => hμ v

theorem yOf_le (hμ : ∀ v, 0 ≤ μ v) (h : ∑ v, μ v = 1) (A I : Finset V) : yOf μ A I ≤ 1 - wt μ A := by
  rw [← wt_compl h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _))
    fun v _ _ => hμ v

/-- Lemma 3.3 (i): `y ≤ d` for every independent set. -/
theorem yOf_le_dOf (hA : G.MaxIndep μ A) {I : Finset V} (hI : G.Indep I) : yOf μ A I ≤ dOf μ A I := by
  have h := hA.2 I hI
  rw [wt_eq μ A I] at h
  linarith

theorem dOf_univ (μ : V → ℝ) (A : Finset V) : dOf μ A univ = 0 := by
  rw [dOf, Finset.sdiff_eq_empty_iff_subset.2 (Finset.subset_univ A)]; exact Finset.sum_empty

/-! ### The atoms -/

theorem atomWt_01 (μ : V → ℝ) (A I N : Finset V) :
    atomWt μ A I N 0 + atomWt μ A I N 1 = wt μ A - dOf μ A N := by
  rw [← wt_inter]
  unfold atomWt wt
  rw [← Finset.sum_union (Finset.disjoint_filter.2 fun v _ h h' => by rw [h] at h'; exact absurd h' (by decide))]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext v
  simp only [mem_union, mem_filter, mem_inter]
  unfold atom
  by_cases h : v ∈ A <;> by_cases h' : v ∈ I <;> simp [h, h']

theorem atomWt_23 (μ : V → ℝ) (A I N : Finset V) : atomWt μ A I N 2 + atomWt μ A I N 3 = yOf μ A N := by
  unfold atomWt yOf wt
  rw [← Finset.sum_union (Finset.disjoint_filter.2 fun v _ h h' => by rw [h] at h'; exact absurd h' (by decide))]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext v
  simp only [mem_union, mem_filter, mem_sdiff]
  unfold atom
  by_cases h : v ∈ A <;> by_cases h' : v ∈ I <;> simp [h, h']

/-- The vector of the weights of the atoms, (3.10) of the paper. -/
theorem atomVec_eq (h : ∑ v, μ v = 1) (A I : Finset V) : atomVec μ A I = pt (wt μ A) (dOf μ A I) (yOf μ A I) := by
  have h0 : atomVec μ A I 0 = dOf μ A I := by
    unfold atomVec atomWt dOf
    congr 1; ext v
    simp only [mem_filter, mem_univ, true_and, mem_sdiff]
    unfold atom
    by_cases h : v ∈ A <;> by_cases h' : v ∈ I <;> simp [h, h']
  have h3 : atomVec μ A I 3 = yOf μ A I := by
    unfold atomVec atomWt yOf
    congr 1; ext v
    simp only [mem_filter, mem_univ, true_and, mem_sdiff]
    unfold atom
    by_cases h : v ∈ A <;> by_cases h' : v ∈ I <;> simp [h, h']
  have h1 := atomWt_01 μ A I univ
  have h2 := atomWt_23 μ A I univ
  have e1 := dOf_univ μ A
  have e2 : yOf μ A univ = 1 - wt μ A := wt_compl h A
  funext i
  fin_cases i
  · exact h0
  · change atomVec μ A I 1 = wt μ A - dOf μ A I
    rw [← h0]; unfold atomVec; linarith
  · change atomVec μ A I 2 = 1 - wt μ A - yOf μ A I
    rw [← h3]; unfold atomVec; linarith
  · exact h3

/-- A row whose coefficients depend only on the side `A` or `B`. -/
theorem row_sum (α : Fin 4 → ℝ) (h : α 0 = α 1) (h' : α 2 = α 3) (μ : V → ℝ) (A I N : Finset V) :
    ∑ i, α i * atomWt μ A I N i = α 1 * (wt μ A - dOf μ A N) + α 3 * yOf μ A N := by
  rw [Fin.sum_univ_four, h, h', ← atomWt_01 μ A I N, ← atomWt_23 μ A I N]
  ring

theorem row_sum_univ (h1 : ∑ v, μ v = 1) (β : Fin 4 → ℝ) (h : β 0 = β 1) (h' : β 2 = β 3) (A I : Finset V) :
    ∑ i, β i * atomVec μ A I i = β 1 * wt μ A + β 3 * (1 - wt μ A) := by
  have := row_sum β h h' μ A I univ
  have e1 := dOf_univ μ A
  have e2 : yOf μ A univ = 1 - wt μ A := wt_compl h1 A
  rw [e1, e2, sub_zero] at this
  exact this

-- Otherwise the elaborator evaluates sums over `Fin 5 → Fin 4` when it looks for further arguments.
attribute [local irreducible] formVal

/-- Rows for all independent sets, the convex hulls and a passed test contradict each other (Proposition 3.11). -/
theorem rows_contra (h1 : TwoProjections) (h2 : TestSound) (hc : Near G μ η) (hη : η ≤ 1 / 10 ^ 12) (hA : G.MaxIndep μ A)
    {I₀ I₁ : Finset V} (hI₀ : G.Indep I₀) (hI₁ : G.Indep I₁) {R : Rows} {d : Data} {l₀ l₁ : L}
    (ht : test pats R d l₀ l₁ = true) (hd : okData d = true)
    (r2 : ∀ I, G.Indep I → yOf μ A I ≤ (R.kp : ℝ) / KK * dOf μ A I + (R.h2 : ℝ) / KK)
    (r3 : ∀ I, G.Indep I → (R.km : ℝ) / KK * (wt μ A - dOf μ A I) + yOf μ A I ≤ 1 - wt μ A + ((R.h3 : ℝ) - R.z) / KK)
    (n3 : 0 ≤ 1 - wt μ A + ((R.h3 : ℝ) - R.z) / KK)
    (u₀ : pt (wt μ A) (dOf μ A I₀) (yOf μ A I₀) ∈ convexHull ℝ (vecs KK l₀))
    (u₁ : pt (wt μ A) (dOf μ A I₁) (yOf μ A I₁) ∈ convexHull ℝ (vecs (1024 * KK) l₁)) : False := by
  obtain ⟨ω, ξ, π, hω, hξ, hs, hlt⟩ := h2 R d l₀ l₁ ht hd
  have hsum := hc.weight.sum_one
  have hμ : ∀ v, 0 ≤ μ v := fun v => (hc.weight.pos v).le
  have ha : 0 ≤ wt μ A := wt_nonneg hμ A
  have hK : (0 : ℝ) ≤ KK := Nat.cast_nonneg _
  have key : ∀ I, ∀ ρ, ∀ N, G.Indep N →
      ∑ i, rowα R ρ i * atomWt μ A I N i ≤ ∑ i, rowβ R ρ i * atomVec μ A I i := by
    intro I ρ N hN
    have e1 := r2 N hN
    have e2 := r3 N hN
    have e3 := yOf_le_dOf hA hN
    rw [row_sum_univ hsum (rowβ R ρ) (by fin_cases ρ <;> rfl) (by fin_cases ρ <;> rfl),
      row_sum (rowα R ρ) (by fin_cases ρ <;> rfl) (by fin_cases ρ <;> rfl)]
    fin_cases ρ
    · change 1 * (wt μ A - dOf μ A N) + 1 * yOf μ A N ≤ 1 * wt μ A + 0 * (1 - wt μ A)
      linarith
    · change (R.kp : ℝ) / KK * (wt μ A - dOf μ A N) + 1 * yOf μ A N ≤
        ((R.kp : ℝ) + R.h2) / KK * wt μ A + (R.h2 : ℝ) / KK * (1 - wt μ A)
      rw [add_div]; linarith
    · change (R.km : ℝ) / KK * (wt μ A - dOf μ A N) + 1 * yOf μ A N ≤
        ((R.h3 : ℝ) - R.z) / KK * wt μ A + (1 + ((R.h3 : ℝ) - R.z) / KK) * (1 - wt μ A)
      linarith
  have hpos : ∀ I ρ, 0 ≤ ∑ i, rowβ R ρ i * atomVec μ A I i := by
    intro I ρ
    rw [row_sum_univ hsum (rowβ R ρ) (by fin_cases ρ <;> rfl) (by fin_cases ρ <;> rfl)]
    have h0 : (0 : ℝ) ≤ (R.kp : ℝ) / KK := div_nonneg (Nat.cast_nonneg _) hK
    have h0' : (0 : ℝ) ≤ (R.h2 : ℝ) / KK := div_nonneg (Nat.cast_nonneg _) hK
    fin_cases ρ
    · change 0 ≤ 1 * wt μ A + 0 * (1 - wt μ A)
      linarith
    · change 0 ≤ ((R.kp : ℝ) + R.h2) / KK * wt μ A + (R.h2 : ℝ) / KK * (1 - wt μ A)
      rw [add_div]; linarith [mul_nonneg h0 ha]
    · change 0 ≤ ((R.h3 : ℝ) - R.z) / KK * wt μ A + (1 + ((R.h3 : ℝ) - R.z) / KK) * (1 - wt μ A)
      linarith
  have hI : ∀ s : Fin 2, G.Indep ((![I₀, I₁] : Fin 2 → Finset V) s) := by
    intro s; fin_cases s
    · exact hI₀
    · exact hI₁
  have h80 := h1 V G μ A ![I₀, I₁] (Fin 3) (rowα R) (rowβ R) ω ξ π η hc hA.1 hI hω hξ hs
    (fun s ρ T hT => key _ ρ _ (hc.nbhds T hT)) (fun s ρ => hpos _ ρ)
  rw [← atomVec_eq hsum] at u₀ u₁
  have h81 := lt_of_le_of_lt h80 (hlt (atomVec μ A I₀) u₀ (atomVec μ A I₁) u₁)
  linarith

/-! ### The bound for `ζ` -/

/-- The mean of `y` over the neighbourhoods of all quadruples is the mean of the link probability over `B`. -/
theorem sum_yOf_nbhd (G : FiveGraph V) (μ : V → ℝ) (A : Finset V) :
    ∑ t : Fin 4 → V, (∏ i, μ (t i)) * yOf μ A (G.nbhd (univ.image t)) = ∑ v ∈ univ \ A, μ v * G.link μ v := by
  unfold FiveGraph.link yOf wt
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hs : G.nbhd (univ.image t) \ A = (univ \ A).filter fun v => v ∈ G.nbhd (univ.image t) := by
    ext v; simp only [mem_sdiff, mem_filter, mem_univ, true_and]; exact and_comm
  rw [hs, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [FiveGraph.ind_cons]
  by_cases hv : v ∈ G.nbhd (univ.image t)
  · simp only [hv, ite_true]; ring
  · simp only [hv, ite_false]; ring

/-- A quadruple with a repeated entry has an empty neighbourhood. -/
theorem nbhd_eq_empty (G : FiveGraph V) (T : Finset V) (h : T.card < 4) : G.nbhd T = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
  have h5 := G.card_eq_five _ (mem_filter.1 hv).2
  have h1 := Finset.card_insert_le v T
  omega

/-- If `y ≤ M` for every independent set, then `(40/81 - 2 η) b ≤ M`. -/
theorem mean_le (hc : Near G μ η) {A : Finset V} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ I, G.Indep I → yOf μ A I ≤ M) : (1 - wt μ A) * (40 / 81 - 2 * η) ≤ M := by
  have hμ : ∀ v, 0 ≤ μ v := fun v => (hc.weight.pos v).le
  calc (1 - wt μ A) * (40 / 81 - 2 * η) = ∑ v ∈ univ \ A, μ v * (40 / 81 - 2 * η) := by
        rw [← wt_compl hc.weight.sum_one A, wt, Finset.sum_mul]
    _ ≤ ∑ v ∈ univ \ A, μ v * G.link μ v := Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (hc.link v)).1, hc.large]) (hμ v)
    _ = ∑ t : Fin 4 → V, (∏ i, μ (t i)) * yOf μ A (G.nbhd (univ.image t)) := (sum_yOf_nbhd G μ A).symm
    _ ≤ ∑ t : Fin 4 → V, (∏ i, μ (t i)) * M := by
        refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => hμ _)
        have hle : (univ.image t).card ≤ 4 := by simpa using Finset.card_image_le (s := univ) (f := t)
        rcases hle.lt_or_eq with h4 | h4
        · rw [nbhd_eq_empty G _ h4]; simpa [yOf, wt] using hM
        · exact h _ (hc.nbhds _ h4)
    _ = M := by rw [← Finset.sum_mul, sum_prod_weights hc.weight.sum_one, one_mul]

/-- (3.23) of the paper with an error term: `ζ ≤ (41/81) b + 10⁻¹¹` for a low intercept. -/
theorem zeta_le (hc : Near G μ η) (hη : η ≤ 1 / 10 ^ 12) {A I₀ I₁ : Finset V} {κ r ζ : ℝ}
    (hs : SuppPair G μ A κ r I₀ I₁) (h : κ * wt μ A + (1 - κ) * r = 1 - wt μ A - ζ) :
    ζ ≤ 41 / 81 * (1 - wt μ A) + 1 / 10 ^ 11 := by
  have hμ : ∀ v, 0 ≤ μ v := fun v => (hc.weight.pos v).le
  have hb : 0 ≤ 1 - wt μ A := by rw [← wt_compl hc.weight.sum_one]; exact wt_nonneg hμ _
  have h1 : 0 ≤ (1 - κ) * r := mul_nonneg (sub_nonneg.2 hs.κ_le) hs.r_nonneg
  have h2 := mean_le hc (A := A) (M := κ * wt μ A + (1 - κ) * r)
    (add_nonneg (mul_nonneg hs.κ_pos.le (wt_nonneg hμ A)) h1)
    fun I hI => (hs.line I hI).trans (by linarith [mul_le_mul_of_nonneg_left (dOf_le hμ A I) hs.κ_pos.le])
  have h3 := mul_le_mul_of_nonneg_left hη hb
  linarith [wt_nonneg hμ A]

end Turan5.Boxes
