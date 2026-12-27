import Turan5.Stable
import Turan5.Uniform

/-!
# Perturbation of the weights

* `sum_abs_prod_sub_le`: the total variation distance of `k` random vertices is at most `k ∑ |μ - ν|`.
  So `J`, `link` and `loss` are Lipschitz functions of the weights.
* `link_le_of_bound`: if `J < L` for all weights, then no link probability is much larger than `J`.
* `dist_le_loss`: `120 |G Δ O(A, V \ A)| ≤ n ^ 5 loss` for uniform weights.
-/

namespace Turan5

open Finset

variable {V : Type} [Fintype V]

/-- The total variation distance of two random tuples (not divided by `2`). -/
theorem sum_abs_prod_sub_le {μ ν : V → ℝ} (hμ0 : ∀ v, 0 ≤ μ v) (hν0 : ∀ v, 0 ≤ ν v)
    (hμ1 : ∑ v, μ v = 1) (hν1 : ∑ v, ν v = 1) (k : ℕ) :
    ∑ x : Fin k → V, |∏ i, μ (x i) - ∏ i, ν (x i)| ≤ k * ∑ v, |μ v - ν v| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_cons]
    have hterm : ∀ (v : V) (t : Fin k → V),
        |∏ i, μ ((Fin.cons v t : Fin (k + 1) → V) i) - ∏ i, ν ((Fin.cons v t : Fin (k + 1) → V) i)| ≤
          |μ v - ν v| * ∏ i, μ (t i) + ν v * |∏ i, μ (t i) - ∏ i, ν (t i)| := by
      intro v t
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hP : 0 ≤ ∏ i, μ (t i) := Finset.prod_nonneg fun _ _ => hμ0 _
      calc |μ v * ∏ i, μ (t i) - ν v * ∏ i, ν (t i)|
          = |(μ v - ν v) * ∏ i, μ (t i) + ν v * (∏ i, μ (t i) - ∏ i, ν (t i))| := by
            congr 1; ring
        _ ≤ |(μ v - ν v) * ∏ i, μ (t i)| + |ν v * (∏ i, μ (t i) - ∏ i, ν (t i))| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hP, abs_of_nonneg (hν0 v)]
    calc ∑ v, ∑ t : Fin k → V, |∏ i, μ ((Fin.cons v t : Fin (k + 1) → V) i) -
            ∏ i, ν ((Fin.cons v t : Fin (k + 1) → V) i)|
        ≤ ∑ v, ∑ t : Fin k → V,
            (|μ v - ν v| * ∏ i, μ (t i) + ν v * |∏ i, μ (t i) - ∏ i, ν (t i)|) :=
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun t _ => hterm v t
      _ = ∑ v, |μ v - ν v| + ∑ t : Fin k → V, |∏ i, μ (t i) - ∏ i, ν (t i)| := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
            sum_prod_weights hμ1, hν1, one_mul, mul_one]
      _ ≤ _ := by push_cast; linarith

/-- The mean of a function with values in `[0, 1]` changes by at most the total variation distance. -/
theorem abs_mean_sub_le {μ ν : V → ℝ} (hμ0 : ∀ v, 0 ≤ μ v) (hν0 : ∀ v, 0 ≤ ν v)
    (hμ1 : ∑ v, μ v = 1) (hν1 : ∑ v, ν v = 1) {k : ℕ} (F : (Fin k → V) → ℝ)
    (h0 : ∀ x, 0 ≤ F x) (h1 : ∀ x, F x ≤ 1) :
    |∑ x : Fin k → V, (∏ i, μ (x i)) * F x - ∑ x : Fin k → V, (∏ i, ν (x i)) * F x| ≤
      k * ∑ v, |μ v - ν v| := by
  refine le_trans ?_ (sum_abs_prod_sub_le hμ0 hν0 hμ1 hν1 k)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (h0 x)]
  exact mul_le_of_le_one_right (abs_nonneg _) (h1 x)

theorem abs_wt_sub_le (μ ν : V → ℝ) (A : Finset V) : |wt μ A - wt ν A| ≤ ∑ v, |μ v - ν v| := by
  unfold wt
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _)

variable [DecidableEq V]

theorem abs_J_sub_le (G : FiveGraph V) {μ ν : V → ℝ} (hμ0 : ∀ v, 0 ≤ μ v) (hν0 : ∀ v, 0 ≤ ν v)
    (hμ1 : ∑ v, μ v = 1) (hν1 : ∑ v, ν v = 1) :
    |G.J μ - G.J ν| ≤ 5 * ∑ v, |μ v - ν v| := by
  have := abs_mean_sub_le hμ0 hν0 hμ1 hν1 G.ind G.ind_nonneg G.ind_le_one
  exact_mod_cast this

theorem abs_link_sub_le (G : FiveGraph V) {μ ν : V → ℝ} (hμ0 : ∀ v, 0 ≤ μ v) (hν0 : ∀ v, 0 ≤ ν v)
    (hμ1 : ∑ v, μ v = 1) (hν1 : ∑ v, ν v = 1) (v : V) :
    |G.link μ v - G.link ν v| ≤ 4 * ∑ v, |μ v - ν v| := by
  have := abs_mean_sub_le hμ0 hν0 hμ1 hν1 (fun t : Fin 4 → V => G.ind (Fin.cons v t))
    (fun _ => G.ind_nonneg _) (fun _ => G.ind_le_one _)
  exact_mod_cast this

/-- The function whose mean is `loss`. -/
noncomputable def lossFun (G : FiveGraph V) (A : Finset V) (x : Fin 5 → V) : ℝ :=
  if (univ.filter fun i => x i ∉ A).card = 1 ∨ (univ.filter fun i => x i ∉ A).card = 3 then
    1 - G.ind x else G.ind x

omit [Fintype V] in
theorem lossFun_nonneg (G : FiveGraph V) (A : Finset V) (x : Fin 5 → V) : 0 ≤ lossFun G A x := by
  have := G.ind_nonneg x; have := G.ind_le_one x
  unfold lossFun; split_ifs <;> linarith

omit [Fintype V] in
theorem lossFun_le_one (G : FiveGraph V) (A : Finset V) (x : Fin 5 → V) : lossFun G A x ≤ 1 := by
  have := G.ind_nonneg x; have := G.ind_le_one x
  unfold lossFun; split_ifs <;> linarith

theorem loss_eq (G : FiveGraph V) (μ : V → ℝ) (A : Finset V) :
    G.loss μ A = ∑ x : Fin 5 → V, (∏ i, μ (x i)) * lossFun G A x := rfl

theorem abs_loss_sub_le (G : FiveGraph V) {μ ν : V → ℝ} (hμ0 : ∀ v, 0 ≤ μ v) (hν0 : ∀ v, 0 ≤ ν v)
    (hμ1 : ∑ v, μ v = 1) (hν1 : ∑ v, ν v = 1) (A : Finset V) :
    |G.loss μ A - G.loss ν A| ≤ 5 * ∑ v, |μ v - ν v| := by
  have := abs_mean_sub_le hμ0 hν0 hμ1 hν1 (lossFun G A) (lossFun_nonneg G A) (lossFun_le_one G A)
  exact_mod_cast this

/-! ### Large link probabilities -/

/-- The terms of degree at most one in `b` of a product of five sums. -/
theorem prod_add_ge {a b : Fin 5 → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∏ i, a i + ∑ i, (∏ j ∈ univ.erase i, a j) * b i ≤ ∏ i, (a i + b i) := by
  have e0 : (univ : Finset (Fin 5)).erase 0 = {1, 2, 3, 4} := by decide
  have e1 : (univ : Finset (Fin 5)).erase 1 = {0, 2, 3, 4} := by decide
  have e2 : (univ : Finset (Fin 5)).erase 2 = {0, 1, 3, 4} := by decide
  have e3 : (univ : Finset (Fin 5)).erase 3 = {0, 1, 2, 4} := by decide
  have e4 : (univ : Finset (Fin 5)).erase 4 = {0, 1, 2, 3} := by decide
  rw [Fin.sum_univ_five, e0, e1, e2, e3, e4]
  simp only [Fin.prod_univ_five]
  repeat rw [Finset.prod_insert (by decide)]
  simp only [Finset.prod_singleton]
  have h0 := ha 0; have h1 := ha 1; have h2 := ha 2; have h3 := ha 3; have h4 := ha 4
  have k0 := hb 0; have k1 := hb 1; have k2 := hb 2; have k3 := hb 3; have k4 := hb 4
  generalize a 0 = a0 at *; generalize a 1 = a1 at *; generalize a 2 = a2 at *
  generalize a 3 = a3 at *; generalize a 4 = a4 at *
  generalize b 0 = b0 at *; generalize b 1 = b1 at *; generalize b 2 = b2 at *
  generalize b 3 = b3 at *; generalize b 4 = b4 at *
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem link_smul (G : FiveGraph V) (c : ℝ) (μ : V → ℝ) (v : V) :
    G.link (fun w => c * μ w) v = c ^ 4 * G.link μ v := by
  unfold FiveGraph.link
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib]
  simp [mul_assoc]

theorem J_smul (G : FiveGraph V) (c : ℝ) (μ : V → ℝ) :
    G.J (fun w => c * μ w) = c ^ 5 * G.J μ := by
  unfold FiveGraph.J
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib]
  simp [mul_assoc]

/-- `J` of a sum of two weights is at least the part of degree at most one in the second one. -/
theorem J_add_ge (G : FiveGraph V) {p q : V → ℝ} (hp : ∀ v, 0 ≤ p v) (hq : ∀ v, 0 ≤ q v) :
    G.J p + 5 * ∑ v, q v * G.link p v ≤ G.J fun v => p v + q v := by
  have h : ∑ i : Fin 5, ∑ x : Fin 5 → V, ((∏ j ∈ univ.erase i, p (x j)) * q (x i)) * G.ind x =
      5 * ∑ v, q v * G.link p v := by
    rw [Finset.sum_congr rfl fun i _ => G.sum_erase_mul p q i]
    simp
  rw [← h, Finset.sum_comm]
  unfold FiveGraph.J
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right
    (prod_add_ge (a := fun i => p (x i)) (b := fun i => q (x i)) (fun _ => hp _) fun _ => hq _)
    (G.ind_nonneg x)

/-- Lemma 4.4, first part: if the weighted bound holds for `G` and `J ≥ 40 / 81 - τ ^ 2`, then every link probability
is at most `J + 5 τ`. -/
theorem link_le_of_bound (G : FiveGraph V)
    (hG : ∀ μ : V → ℝ, (∀ v, 0 ≤ μ v) → ∑ v, μ v = 1 → G.J μ < 40 / 81) {μ : V → ℝ}
    (h0 : ∀ v, 0 ≤ μ v) (h1 : ∑ v, μ v = 1) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hJ : 40 / 81 - τ ^ 2 ≤ G.J μ) (v : V) : G.link μ v ≤ G.J μ + 5 * τ := by
  have hτ' : 0 ≤ 1 - τ := by linarith
  have hq : ∀ w, 0 ≤ τ * (if w = v then (1 : ℝ) else 0) := fun w => by
    split_ifs <;> simp [hτ0.le]
  have h := J_add_ge G (p := fun w => (1 - τ) * μ w) (q := fun w => τ * if w = v then 1 else 0)
    (fun w => mul_nonneg hτ' (h0 w)) hq
  have hlt := hG (fun w => (1 - τ) * μ w + τ * if w = v then 1 else 0)
    (fun w => add_nonneg (mul_nonneg hτ' (h0 w)) (hq w)) (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1]; simp)
  rw [J_smul] at h
  simp only [link_smul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    mem_univ, ite_true] at h
  simp only [mul_ite, mul_one, mul_zero] at hlt
  have hl0 := G.link_nonneg h0 v
  have hl1 := G.link_le_one h0 h1 v
  have hJ0 := G.J_nonneg h0
  have b5 : 1 - 5 * τ ≤ (1 - τ) ^ 5 := by
    have := one_add_mul_le_pow (a := -τ) (by linarith) 5
    simpa [sub_eq_add_neg] using this
  have b4 : 1 - 4 * τ ≤ (1 - τ) ^ 4 := by
    have := one_add_mul_le_pow (a := -τ) (by linarith) 4
    simpa [sub_eq_add_neg] using this
  have e5 := mul_le_mul_of_nonneg_right b5 hJ0
  have e4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b4 hl0) hτ0.le
  have key : τ * G.link μ v ≤ τ * (G.J μ + 5 * τ) := by
    nlinarith [mul_le_mul_of_nonneg_left hl1 (sq_nonneg τ)]
  exact le_of_mul_le_mul_left key hτ0

/-! ### `loss` and `dist` -/

/-- The `5`-graph of the `5`-sets in which `G` and `H` differ. -/
def diffGraph (G H : FiveGraph V) : FiveGraph V where
  edges := symmDiff G.edges H.edges
  card_eq_five := fun e he => by
    rcases Finset.mem_symmDiff.1 he with h | h
    · exact G.card_eq_five e h.1
    · exact H.card_eq_five e h.1

theorem ind_diffGraph_le (G : FiveGraph V) (A : Finset V) (x : Fin 5 → V) :
    (diffGraph G (odd A)).ind x ≤ lossFun G A x := by
  by_cases hx : univ.image x ∈ (diffGraph G (odd A)).edges
  · rw [FiveGraph.ind_of_mem hx]
    have hinj := FiveGraph.injective_of_mem hx
    have h5 := (diffGraph G (odd A)).card_eq_five _ hx
    have hc : (univ.filter fun i => x i ∉ A).card = (univ.image x \ A).card := by
      rw [← Finset.card_image_of_injective _ hinj]
      congr 1
      ext v
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_sdiff]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, hi⟩
      · rintro ⟨⟨i, rfl⟩, hi⟩; exact ⟨i, hi, rfl⟩
    have hs := Finset.card_inter_add_card_sdiff (univ.image x) A
    have ho : univ.image x ∈ (odd A).edges ↔
        (univ.filter fun i => x i ∉ A).card = 1 ∨ (univ.filter fun i => x i ∉ A).card = 3 := by
      rw [mem_odd, hc]; omega
    unfold lossFun
    rcases Finset.mem_symmDiff.1 hx with h | h
    · rw [ite_eq_right fun hh => h.2 (ho.2 hh), FiveGraph.ind_of_mem h.1]
    · rw [ite_eq_left (ho.1 h.1), FiveGraph.ind_of_notMem h.2]; norm_num
  · rw [FiveGraph.ind_of_notMem hx]
    exact lossFun_nonneg G A x

/-- For uniform weights `120 |G Δ O(A, V \ A)| ≤ n ^ 5 loss`. -/
theorem dist_le_loss (G : FiveGraph V) (A : Finset V) {n : ℝ} (hn : 0 < n) :
    120 * (dist G (odd A) : ℝ) ≤ n ^ 5 * G.loss (fun _ => 1 / n) A := by
  have h := sum_ind (diffGraph G (odd A))
  have h' : (120 * (dist G (odd A) : ℝ)) = ∑ x : Fin 5 → V, (diffGraph G (odd A)).ind x := h.symm
  rw [h', loss_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have : n ^ 5 * ((∏ _i : Fin 5, 1 / n) * lossFun G A x) = lossFun G A x := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    field_simp
  rw [this]
  exact ind_diffGraph_le G A x

end Turan5
