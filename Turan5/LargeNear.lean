import Turan5.Large
import Turan5.Stable

/-!
# Proposition 4.6 with an explicit error: the statement `NearLarge`

The proof of Proposition 3.16 in `Turan5/Large` carries an error `h`; `Large.loss_terms` bounds `M₁`, `M₃`, `E₂`, `E₄` and
`(σ - 1/2)²` by multiples of `h`. Here `loss` is expressed by these numbers. As `B` is independent, the summand of `loss` is
`1_{c ∈ {1,3}} + (-1)^c ind`, where `c` is the number of entries in `B`; so `loss` is a polynomial in the sums
over products of `μ`, of the signed weights `μ 1_A - μ 1_B`, and of `μ 1_B`.
-/

set_option linter.unusedSectionVars false

namespace Turan5

open Finset

namespace Large

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : FiveGraph V} {A : Finset V} {α β : V → ℝ} {s j h : ℝ}

/-- `μ 1_A - μ 1_B` -/
def signed (μ : V → ℝ) (A : Finset V) (v : V) : ℝ := if v ∈ A then μ v else -μ v

/-- `μ 1_B` -/
def outer (μ : V → ℝ) (A : Finset V) (v : V) : ℝ := if v ∈ A then 0 else μ v

theorem prod_signed (μ : V → ℝ) (A : Finset V) (x : Fin 5 → V) :
    ∏ i, signed μ A (x i) = (-1) ^ (univ.filter fun i => x i ∉ A).card * ∏ i, μ (x i) := by
  have : ∀ i, signed μ A (x i) = (if x i ∉ A then -1 else 1) * μ (x i) := by
    intro i; unfold signed; by_cases hi : x i ∈ A <;> simp [hi]
  simp only [this, prod_mul_distrib]
  congr 1
  rw [prod_ite, prod_const, prod_const_one, mul_one]

theorem prod_outer (μ : V → ℝ) (A : Finset V) (x : Fin 5 → V) :
    ∏ i, outer μ A (x i) = if (univ.filter fun i => x i ∉ A).card = 5 then ∏ i, μ (x i) else 0 := by
  have hiff : (univ.filter fun i => x i ∉ A).card = 5 ↔ ∀ i, x i ∉ A := by
    have := card_filter_eq_iff (s := (univ : Finset (Fin 5))) (p := fun i => x i ∉ A)
    simpa using this
  split_ifs with h5
  · exact prod_congr rfl fun i _ => by simp [outer, hiff.1 h5 i]
  · rw [hiff] at h5
    push Not at h5
    obtain ⟨i, hi⟩ := h5
    exact prod_eq_zero (mem_univ i) (by simp [outer, hi])

/-- The summand of `loss`, if `B` contains no edge. -/
theorem loss_summand (hB : G.Indep Aᶜ) (μ : V → ℝ) (x : Fin 5 → V) :
    ((∏ i, μ (x i)) * if (univ.filter fun i => x i ∉ A).card = 1 ∨ (univ.filter fun i => x i ∉ A).card = 3
      then 1 - G.ind x else G.ind x) =
    1 / 2 * ∏ i, μ (x i) - 1 / 2 * ∏ i, signed μ A (x i) - ∏ i, outer μ A (x i)
      + (∏ i, signed μ A (x i)) * G.ind x := by
  rw [prod_signed, prod_outer]
  have hle : (univ.filter fun i => x i ∉ A).card ≤ 5 := (card_filter_le _ _).trans (by simp)
  have h5 : (univ.filter fun i => x i ∉ A).card = 5 → G.ind x = 0 := by
    intro h5
    unfold FiveGraph.ind
    rw [ite_eq_right]
    intro he
    refine hB _ he fun v hv => ?_
    obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    have := (card_filter_eq_iff (s := (univ : Finset (Fin 5))) (p := fun i => x i ∉ A)).1 (by simpa using h5)
    exact mem_compl.2 (this i (mem_univ i))
  generalize (univ.filter fun i => x i ∉ A).card = k at hle h5 ⊢
  interval_cases k
  · norm_num
  · norm_num; ring
  · norm_num
  · norm_num; ring
  · norm_num
  · rw [h5 rfl]; norm_num; ring

/-- The sum over all 5-tuples as a mean of link sums, for arbitrary weights. -/
theorem J_eq_M (G : FiveGraph V) (ν : V → ℝ) :
    ∑ x : Fin 5 → V, (∏ i, ν (x i)) * G.ind x = M ν (L G ν ν ν ν) := by
  rw [sum_fin_succ, M]
  refine sum_congr rfl fun v _ => ?_
  rw [← link_eq, FiveGraph.link, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

/-- `loss = M₁ + M₃ + E₂ + E₄` -/
theorem loss_eq (c : Ctx G A α β s j h) {μ : V → ℝ} {a b : ℝ} (hab : a + b = 1)
    (hμ : ∀ v, μ v = a * α v + b * β v) :
    G.loss μ A = 5 * a ^ 4 * b * (1 - e1 G α β) + 10 * a ^ 2 * b ^ 3 * (1 - e3 G α β)
      + 10 * a ^ 3 * b ^ 2 * e2 G α β + 5 * a * b ^ 4 * e4 G α β := by
  have hα0 : ∀ v, v ∉ A → α v = 0 := fun v hv =>
    ((c.hα.nonneg v).antisymm (not_lt.1 fun h => hv ((c.suppα v).1 h))).symm
  have hβ0 : ∀ v, v ∈ A → β v = 0 := fun v hv =>
    ((c.hβ.nonneg v).antisymm (not_lt.1 fun h => (c.suppβ v).1 h hv)).symm
  have hsg : ∀ v, signed μ A v = a * α v + (-b) * β v := by
    intro v; unfold signed
    split_ifs with hv
    · rw [hμ, hβ0 v hv]; ring
    · rw [hμ, hα0 v hv]; ring
  have hou : ∀ v, outer μ A v = b * β v := by
    intro v; unfold outer
    split_ifs with hv
    · rw [hβ0 v hv]; ring
    · rw [hμ, hα0 v hv]; ring
  have s1 : ∑ v, μ v = 1 := by
    simp only [hμ, sum_add_distrib, ← mul_sum, c.hα.sum_one, c.hβ.sum_one]; linarith
  have s2 : ∑ v, signed μ A v = a - b := by
    simp only [hsg, sum_add_distrib, ← mul_sum, c.hα.sum_one, c.hβ.sum_one]; ring
  have s3 : ∑ v, outer μ A v = b := by
    simp only [hou, ← mul_sum, c.hβ.sum_one]; ring
  have hM : ∀ f : V → ℝ, M (signed μ A) f = a * M α f + (-b) * M β f := by
    intro f
    simp only [M, hsg, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by ring
  have h0 : M α (L G α α α α) = 0 := by
    refine sum_eq_zero fun v _ => ?_
    by_cases hv : v ∈ A
    · rw [L0_eq_zero c hv, mul_zero]
    · rw [hα0 v hv, zero_mul]
  have h0' : M α (fun v => L G α α α α v) = 0 := h0
  have hJ : M (signed μ A) (L G (signed μ A) (signed μ A) (signed μ A) (signed μ A)) =
      -(5 * a ^ 4 * b * e1 G α β) + 10 * a ^ 3 * b ^ 2 * e2 G α β - 10 * a ^ 2 * b ^ 3 * e3 G α β
        + 5 * a * b ^ 4 * e4 G α β := by
    rw [funext (L_expand G hM), hM]
    simp only [M_add, M_mul]
    rw [h0', show M α (fun v => L G α α α β v) = e1 G α β from rfl,
      show M α (fun v => L G α α β β v) = e2 G α β from rfl,
      show M α (fun v => L G α β β β v) = e3 G α β from rfl,
      show M α (fun v => L G β β β β v) = e4 G α β from rfl,
      show M β (fun v => L G α α α α v) = e1 G α β from e1_eq α β,
      show M β (fun v => L G α α α β v) = e2 G α β from e2_eq α β,
      show M β (fun v => L G α α β β v) = e3 G α β from e3_eq α β,
      show M β (fun v => L G α β β β v) = e4 G α β from e4_eq α β,
      show M β (fun v => L G β β β β v) = 0 from e5_eq_zero c]
    ring
  unfold FiveGraph.loss
  simp only [loss_summand (indep_B c)]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, J_eq_M, hJ,
    ← Fintype.sum_pow, ← Fintype.sum_pow, ← Fintype.sum_pow, s1, s2, s3]
  obtain rfl : b = 1 - a := by linarith
  ring

end Large

open Large in
/-- **Proposition 4.6 with an error.** For `a ≥ 0.655` a 5-graph with almost stationary weights is close to an odd one. -/
theorem nearLarge : NearLarge := by
  refine ⟨100000, fun V _ _ G μ A η hN hη hA ha => ?_⟩
  obtain ⟨α, β, s, j, c, hμ, hs⟩ := ctx_of_near hN hη hA ha
  set a := wt μ A with hadef
  have ha0 : 0 < a := by linarith
  have hsa : s * a = 1 - a := by rw [hs]; field_simp
  have hb0 : 0 ≤ 1 - a := by rw [← hsa]; exact mul_nonneg c.s_pos.le ha0.le
  have hη0 : 0 ≤ η := by linarith [c.h_nonneg]
  obtain ⟨h1, h2, h3⟩ := loss_terms c
  obtain ⟨⟨-, m1⟩, ⟨m2, -⟩, ⟨-, m3⟩, ⟨m4, -⟩, -⟩ := e_mem c
  have hs0 := s_ge c
  -- the three terms of `loss_terms`
  have t1 : 0 ≤ s * (1 - e1 G α β) := mul_nonneg c.s_pos.le (by linarith)
  have t3 : 0 ≤ s ^ 3 * (1 - e3 G α β) := mul_nonneg (pow_nonneg c.s_pos.le 3) (by linarith)
  have t5 := sq_nonneg (s - 1 / 2)
  have b1 : 1 - e1 G α β ≤ 2500 * η := by
    have : 4999 / 10000 * (1 - e1 G α β) ≤ s * (1 - e1 G α β) := mul_le_mul_of_nonneg_right hs0 (by linarith)
    linarith
  have b3 : 1 - e3 G α β ≤ 30 * η := by
    have h4 : (4999 / 10000 : ℝ) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (by norm_num) hs0 3
    have := mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ 1 - e3 G α β)
    norm_num at this
    linarith
  have b5 : (s - 1 / 2) ^ 2 ≤ 30 * η := by linarith
  constructor
  · rw [loss_eq c (by ring : a + (1 - a) = 1) hμ]
    have ha1 : a ≤ 1 := by linarith
    have hb1 : 1 - a ≤ 1 := by linarith
    have q : ∀ m n : ℕ, a ^ m * (1 - a) ^ n ≤ 1 := fun m n =>
      (mul_le_of_le_one_left (pow_nonneg hb0 n) (pow_le_one₀ ha0.le ha1)).trans (pow_le_one₀ hb0 hb1)
    have k1 := mul_le_mul_of_nonneg_right (q 4 1) (by linarith : 0 ≤ 1 - e1 G α β)
    have k2 := mul_le_mul_of_nonneg_right (q 3 2) m2
    have k3 := mul_le_mul_of_nonneg_right (q 2 3) (by linarith : 0 ≤ 1 - e3 G α β)
    have k4 := mul_le_mul_of_nonneg_right (q 1 4) m4
    rw [pow_one] at k1 k4
    linarith
  · have h4 : a - 2 / 3 = -(2 / 3 * a) * (s - 1 / 2) := by linear_combination (2 / 3) * hsa
    have h5 : (2 / 3 * a) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    have h6 : (a - 2 / 3) ^ 2 = (2 / 3 * a) ^ 2 * (s - 1 / 2) ^ 2 := by rw [h4]; ring
    rw [h6]
    have := mul_le_mul_of_nonneg_right h5 t5
    linarith

end Turan5
