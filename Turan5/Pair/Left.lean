import Turan5.Large.Ctx
import Turan5.Pair.Exists

/-!
# Lemma 3.14: an improvement for the left witness

The vocabulary (`M`, `S`, `L`, `adj`, `union_bound`) is that of `Turan5/Large/Basic.lean`. We divide by powers of `a`:
`s = σ = b / a`, `j = J / a ^ 4`. With `α`, `β` the distributions of a random vertex of `A` and of `B`,
`L G α α α α v`, …, `L G β β β β v` are `ℓ₀(v)`, …, `ℓ₄(v)`.
The link probabilities may be smaller than `40 / 81` by a small error; here `j = link v / a ^ 4` depends on `v`.
-/

set_option linter.unusedSectionVars false

namespace Turan5.Pair

open Finset Large

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Lemma 3.3 (iii). -/
theorem exists_edge {G : FiveGraph V} {μ : V → ℝ} {A : Finset V} (hpos : ∀ v, 0 < μ v) (hA : G.MaxIndep μ A)
    {z : V} (hz : z ∉ A) : ∃ v₁ v₂ v₃ v₄, v₁ ∈ A ∧ v₂ ∈ A ∧ v₃ ∈ A ∧ v₄ ∈ A ∧
      ({z, v₁, v₂, v₃, v₄} : Finset V) ∈ G.edges := by
  have hni : ¬ G.Indep (insert z A) := by
    intro h
    have h1 := hA.2 _ h
    unfold wt at h1
    rw [sum_insert hz] at h1
    linarith [hpos z]
  unfold FiveGraph.Indep at hni
  push Not at hni
  obtain ⟨f, hf, hsub⟩ := hni
  have hzf : z ∈ f := by
    by_contra hzf
    exact hA.1 f hf fun u hu => (mem_insert.1 (hsub hu)).resolve_left fun h => hzf (h ▸ hu)
  have hcard : (f.erase z).card = 4 := by rw [card_erase_of_mem hzf, G.card_eq_five f hf]
  obtain ⟨v₁, v₂, v₃, v₄, -, -, -, -, -, -, h4⟩ := card_eq_four.1 hcard
  have hmem : ∀ u ∈ f.erase z, u ∈ A := fun u hu =>
    (mem_insert.1 (hsub (mem_of_mem_erase hu))).resolve_left (ne_of_mem_erase hu)
  refine ⟨v₁, v₂, v₃, v₄, hmem _ (by simp [h4]), hmem _ (by simp [h4]), hmem _ (by simp [h4]),
    hmem _ (by simp [h4]), ?_⟩
  rw [← h4, insert_erase hzf]; exact hf

/-- The conditional distributions of a random vertex in `A` and in `B`. -/
theorem exists_cond {μ : V → ℝ} {A : Finset V} (hμ : IsWeight μ) (h0 : 0 < wt μ A) (h1 : wt μ A < 1) :
    ∃ α β : V → ℝ, Prob α ∧ Prob β ∧ (∀ I, wt μ (A \ I) = wt μ A * (1 - S α I)) ∧
      (∀ I, wt μ (I \ A) = (1 - wt μ A) * S β I) ∧
      ∀ f : V → ℝ, M μ f = wt μ A * M α f + (1 - wt μ A) * M β f := by
  set a := wt μ A with hadef
  have hb : 0 < 1 - a := by linarith
  let α : V → ℝ := fun v => if v ∈ A then μ v / a else 0
  let β : V → ℝ := fun v => if v ∈ A then 0 else μ v / (1 - a)
  have hM : ∀ f : V → ℝ, M μ f = a * M α f + (1 - a) * M β f := by
    intro f
    simp only [M, mul_sum, ← sum_add_distrib, α, β]
    refine sum_congr rfl fun v _ => ?_
    split_ifs
    · field_simp; ring
    · field_simp; ring
  have hα : Prob α := by
    refine ⟨fun v => ?_, ?_⟩
    · simp only [α]; split_ifs
      · exact (div_pos (hμ.pos v) h0).le
      · exact le_rfl
    · simp only [α]
      rw [← sum_filter, ← sum_div, filter_mem_eq_inter, univ_inter]
      exact div_self h0.ne'
  have hβ : Prob β := by
    refine ⟨fun v => ?_, ?_⟩
    · simp only [β]; split_ifs
      · exact le_rfl
      · exact (div_pos (hμ.pos v) hb).le
    · have h1 := hM fun _ => 1
      rw [M_const hα] at h1
      simp only [M, mul_one] at h1
      rw [hμ.sum_one] at h1
      exact mul_left_cancel₀ hb.ne' (by linarith)
  refine ⟨α, β, hα, hβ, fun I => ?_, fun I => ?_, hM⟩
  · have h2 : a * S α I = wt μ (A ∩ I) := by
      unfold S M wt
      rw [mul_sum, ← filter_mem_eq_inter, sum_filter, ← sum_filter_add_sum_filter_not univ (· ∈ A)]
      rw [filter_mem_eq_inter, univ_inter]
      rw [sum_eq_zero (s := univ.filter fun v => v ∉ A), add_zero]
      · refine sum_congr rfl fun v hv => ?_
        simp only [α, hv, ite_true]
        split_ifs
        · field_simp
        · ring
      · intro v hv
        simp only [α, (mem_filter.1 hv).2, ite_false]; ring
    have h3 : wt μ (A \ I) + wt μ (A ∩ I) = a := by
      rw [hadef]; unfold wt; rw [add_comm, sum_inter_add_sum_sdiff]
    linarith
  · unfold S M wt
    rw [mul_sum, show I \ A = univ.filter fun v => v ∈ I ∧ v ∉ A by ext v; simp, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ I <;> by_cases hvA : v ∈ A <;> simp [hv, hvA, β]
    field_simp

/-! ### Inequalities in one variable -/

/-- `δ ≤ 0.00823`, multiplied by `4 s`. -/
theorem delta_le {s j : ℝ} (h0 : 1 / 2 ≤ s) (h1 : s ≤ 9 / 16) (hj : 40 / 81 * (1 + s) ^ 4 - 1 / 10 ^ 9 ≤ j) :
    4 * s * (1 + s ^ 2) - j ≤ 4 * s * (823 / 100000) := by
  refine le_trans (sub_le_sub_left hj _) ?_
  obtain ⟨u, rfl⟩ : ∃ u, s = 9 / 16 - u := ⟨9 / 16 - s, by ring⟩
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u ≤ 1 / 16 := by linarith
  nlinarith [mul_nonneg hu0 hu0, mul_nonneg hu0 (sub_nonneg.2 hu1), mul_nonneg (mul_nonneg hu0 hu0) hu0,
    mul_nonneg (mul_nonneg hu0 hu0) (sub_nonneg.2 hu1), pow_nonneg hu0 4]

/-- `P₀ + P₂ + P₄ - J ≤ 0.074 a ^ 4` -/
theorem P024_le {s j : ℝ} (h0 : 1 / 2 ≤ s) (h1 : s ≤ 9 / 16) (hj : 40 / 81 * (1 + s) ^ 4 - 1 / 10 ^ 9 ≤ j) :
    1 + 6 * s ^ 2 + s ^ 4 - j ≤ 74 / 1000 := by
  refine le_trans (sub_le_sub_left hj _) ?_
  obtain ⟨u, rfl⟩ : ∃ u, s = 1 / 2 + u := ⟨s - 1 / 2, by ring⟩
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u ≤ 1 / 16 := by linarith
  nlinarith [mul_nonneg hu0 hu0, mul_nonneg hu0 (sub_nonneg.2 hu1), mul_nonneg (mul_nonneg hu0 hu0) hu0,
    mul_nonneg (mul_nonneg hu0 hu0) (sub_nonneg.2 hu1), pow_nonneg hu0 4]

/-- The computation for a vertex of `A`: here `θ = 15/16`, `η = 7/1000`, `k = 1 - ℓ₃`. -/
theorem vertex_A {s j l₁ l₂ l₃ l₄ : ℝ} (h0 : 1 / 2 ≤ s) (h1 : s ≤ 9 / 16)
    (hj : 40 / 81 * (1 + s) ^ 4 - 1 / 10 ^ 9 ≤ j)
    (hl : 4 * s * l₁ + 6 * s ^ 2 * l₂ + 4 * s ^ 3 * l₃ + s ^ 4 * l₄ = j) (h2 : 0 ≤ l₂) (h3 : l₃ ≤ 1)
    (r1 : l₁ + 15 / 16 * l₂ ≤ 1007 / 1000) (r2 : l₂ + 15 / 16 * l₃ ≤ 1007 / 1000)
    (r3 : l₃ + 15 / 16 * l₄ ≤ 1007 / 1000) :
    (1 - l₁) + s ^ 2 * (1 - l₃) ≤ 89 / 1000 := by
  have hs : 0 < s := by linarith
  obtain ⟨h, rfl⟩ : ∃ h, l₁ = 1 - h := ⟨1 - l₁, by ring⟩
  obtain ⟨k, rfl⟩ : ∃ k, l₃ = 1 - k := ⟨1 - l₃, by ring⟩
  obtain ⟨q, hq⟩ : ∃ q, q = s ^ 2 := ⟨_, rfl⟩
  have hq0 : 1 / 4 ≤ q := by rw [hq]; nlinarith
  have hq1 : q ≤ 81 / 256 := by rw [hq]; nlinarith
  have hk : 0 ≤ k := by linarith
  have hqk : 0 ≤ q * k := by positivity
  -- (3.24)
  have e1 : h + q * k ≤ 3 / 2 * s * l₂ + s ^ 3 / 4 * l₄ + 823 / 100000 := by
    have h4 : 4 * s * (h + q * k) ≤ 4 * s * (3 / 2 * s * l₂ + s ^ 3 / 4 * l₄ + 823 / 100000) := by
      rw [hq]
      linear_combination delta_le h0 h1 hj - hl
    exact le_of_mul_le_mul_left h4 (by linarith)
  -- (3.25)
  have e2 : s ^ 3 / 4 * l₄ ≤ 15 / 100 * (q * k) + 36 / 100000 := by
    have h4 : l₄ ≤ 16 / 15 * (k + 7 / 1000) := by linarith
    have h5 : s ^ 3 / 4 * l₄ ≤ s ^ 3 / 4 * (16 / 15 * (k + 7 / 1000)) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 : s ^ 3 / 4 * (16 / 15 * (k + 7 / 1000)) = 4 / 15 * s * (q * k) + 4 / 15 * s * q * (7 / 1000) := by
      rw [hq]; ring
    have h7 : s * (q * k) ≤ 9 / 16 * (q * k) := mul_le_mul_of_nonneg_right h1 hqk
    have h8 : s * q ≤ 9 / 16 * (81 / 256) := mul_le_mul h1 hq1 (by linarith) (by norm_num)
    linarith
  -- (3.26)
  have e3 : (15 / 16 - 3 / 2 * s) * l₂ + 85 / 100 * (q * k) ≤ 156 / 10000 := by nlinarith
  have hs2 : s * l₂ ≤ 9 / 16 * l₂ := mul_le_mul_of_nonneg_right h1 h2
  have e4 : l₂ ≤ 934 / 10000 := by
    by_contra hlt
    push Not at hlt
    have h4 : l₂ - 695 / 10000 ≤ 15 / 16 * k := by linarith
    have h5 : q * (16 / 15 * (l₂ - 695 / 10000)) ≤ q * k := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    -- the first factor is at least `0.38`
    have h6 : 38 / 100 ≤ 15 / 16 - 3 / 2 * s + 85 / 100 * (16 / 15) * q := by rw [hq]; nlinarith
    have h7 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ l₂ - 695 / 10000 by linarith)
    nlinarith
  have e5 : (1 - (1 - h)) + s ^ 2 * (1 - (1 - k)) = h + q * k := by rw [hq]; ring
  rw [e5]
  linarith

/-! ### The lemma in normalised form -/

theorem S_nonneg' {ρ : V → ℝ} (h : Prob ρ) (I : Finset V) : 0 ≤ S ρ I :=
  M_nonneg h fun v => by split_ifs <;> norm_num

variable {G : FiveGraph V} {A : Finset V} {α β : V → ℝ} {s : ℝ} {j : V → ℝ}

/-- An independent set with a vertex `z` outside `A` satisfies `X < 0.97`. -/
theorem left_core (hG : G.IndepNbhds) (hα : Prob α) (hβ : Prob β) (hA : G.Indep A) (hSA : S α A = 1)
    (hedge : ∀ z, z ∉ A → ∃ v₁ v₂ v₃ v₄, v₁ ∈ A ∧ v₂ ∈ A ∧ v₃ ∈ A ∧ v₄ ∈ A ∧
      ({z, v₁, v₂, v₃, v₄} : Finset V) ∈ G.edges)
    (hrow : ∀ I, G.Indep I → S α I + 15 / 16 * S β I ≤ 1007 / 1000)
    (hlink : ∀ v, L G α α α α v + 4 * s * L G α α α β v + 6 * s ^ 2 * L G α α β β v
      + 4 * s ^ 3 * L G α β β β v + s ^ 4 * L G β β β β v = j v)
    (h0 : 1 / 2 ≤ s) (h1 : s ≤ 9 / 16) (hj : ∀ v, 40 / 81 * (1 + s) ^ 4 - 1 / 10 ^ 9 ≤ j v)
    {I : Finset V} (hI : G.Indep I) {z : V} (hzI : z ∈ I) (hzA : z ∉ A) : S α I < 97 / 100 := by
  have hs : 0 < s := by linarith
  -- the rows for the link probabilities
  have H' : ∀ I, G.Indep I → 1 * S α I + 15 / 16 * S β I ≤ 1007 / 1000 := fun I hI => by
    rw [one_mul]; exact hrow I hI
  have t1 : ∀ v, L G α α β α v = L G α α α β v := fun v => L_swap34 ..
  have t2 : ∀ v, L G α β β α v = L G α α β β v := fun v => by rw [L_swap34, L_swap23]
  have t3 : ∀ v, L G β β β α v = L G α β β β v := fun v => by rw [L_swap34, L_swap23, L_swap12]
  have r1 : ∀ v, L G α α α β v + 15 / 16 * L G α α β β v ≤ 1007 / 1000 := fun v => by
    have := adj hG hα hα hβ α β H' v
    rwa [one_mul, t1] at this
  have r2 : ∀ v, L G α α β β v + 15 / 16 * L G α β β β v ≤ 1007 / 1000 := fun v => by
    have := adj hG hα hβ hβ α β H' v
    rwa [one_mul, t2] at this
  have r3 : ∀ v, L G α β β β v + 15 / 16 * L G β β β β v ≤ 1007 / 1000 := fun v => by
    have := adj hG hβ hβ hβ α β H' v
    rwa [one_mul, t3] at this
  -- vertices of `A`
  have hvA : ∀ v ∈ A, (1 - L G α α α β v) + s ^ 2 * (1 - L G α β β β v) ≤ 89 / 1000 := by
    intro v hv
    have h2 : L G α α α α v = 0 := by
      have h1 := one_sub_L_ge hα hα hα hα hA hv
      rw [hSA] at h1
      have h2 := L_nonneg (G := G) hα hα hα hα v
      linarith
    have h3 := hlink v
    rw [h2, zero_add] at h3
    exact vertex_A h0 h1 (hj v) h3 (L_nonneg hα hα hβ hβ v) (L_le_one hα hβ hβ hβ v) (r1 v) (r2 v) (r3 v)
  -- the vertex `z`
  obtain ⟨v₁, v₂, v₃, v₄, hv₁, hv₂, hv₃, hv₄, he⟩ := hedge z hzA
  have u1 := union_bound hG hα hα hα hβ he
  have u3 := union_bound hG hα hβ hβ hβ he
  have hz13 : L G α α α β z + s ^ 2 * L G α β β β z ≤ 356 / 1000 := by
    have h7 := mul_le_mul_of_nonneg_left u3 (sq_nonneg s)
    linarith [hvA _ hv₁, hvA _ hv₂, hvA _ hv₃, hvA _ hv₄]
  have hz0 : 1 - L G α α α α z ≤ 875 / 1000 := by
    have h2 := hlink z
    have h3 := P024_le h0 h1 (hj z)
    have h4 := mul_le_mul_of_nonneg_left (L_le_one (G := G) hα hα hβ hβ z) (show 0 ≤ 6 * s ^ 2 by positivity)
    have h5 := mul_le_mul_of_nonneg_left (L_le_one (G := G) hβ hβ hβ hβ z) (show 0 ≤ s ^ 4 by positivity)
    have h6 := mul_le_mul_of_nonneg_left hz13 (show 0 ≤ 4 * s by positivity)
    have h7 : 4 * s * (356 / 1000) ≤ 801 / 1000 := by linarith
    linarith
  have hX := one_sub_L_ge hα hα hα hα hI hzI
  by_contra hge
  push Not at hge
  have h2 : (97 / 100 : ℝ) ^ 4 ≤ S α I ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
  have h3 : S α I * S α I * S α I * S α I = S α I ^ 4 := by ring
  rw [h3] at hX
  have h4 : (875 / 1000 : ℝ) < (97 / 100) ^ 4 := by norm_num
  linarith

/-! ### The lemma -/

/-- The slope of the line and the row (3.23). -/
theorem row_of_line {a e κ r x y : ℝ} (ha : 64 / 100 ≤ a) (ha' : a ≤ 655 / 1000) (he : e ≤ 4 / 100)
    (he0 : 0 ≤ e) (h : κ * (a - e) + (1 - κ) * r = 1 - a) (hr : 0 < r) (hr' : r ≤ 5 / 1000) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) (hx : x ≤ 1)
    (hl : (1 - a) * y ≤ κ * (a * (1 - x)) + (1 - κ) * r) : x + 15 / 16 * y ≤ 1007 / 1000 := by
  have hb : 0 < 1 - a := by linarith
  have hc0 : 0 ≤ (1 - κ) * r := mul_nonneg (by linarith) hr.le
  have hκ2 : 1 / 2 ≤ κ := by
    by_contra hlt
    push Not at hlt
    have h1 : κ * (a - e) ≤ 1 / 2 * (a - e) := mul_le_mul_of_nonneg_right hlt.le (by linarith)
    have h2 : (1 - κ) * r ≤ 1 * r := mul_le_mul_of_nonneg_right (by linarith) hr.le
    linarith
  have hc1 : (1 - κ) * r ≤ 1 / 2 * (5 / 1000) := mul_le_mul (by linarith) hr' hr.le (by norm_num)
  -- `θ κ a ≤ b`
  have h1 : 15 / 16 * (κ * a) ≤ 1 - a := by
    have h2 : κ * (15 / 16 * a) ≤ κ * (a - e) := mul_le_mul_of_nonneg_left (by linarith) hκ.le
    linarith
  have h3 : 15 / 16 * (κ * a) * (1 - x) ≤ (1 - a) * (1 - x) := mul_le_mul_of_nonneg_right h1 (by linarith)
  have h4 : (1 - a) * (x + 15 / 16 * y) ≤ (1 - a) * (1007 / 1000) := by linarith
  exact le_of_mul_le_mul_left h4 hb

/-- **Lemma 3.14**, first part: an independent set that is not contained in `A` satisfies `d > 0.03 a`. -/
theorem left_of_line {μ : V → ℝ} {η : ℝ} (hc : Near G μ η) (hη : η ≤ 1 / 10 ^ 12) (hA : G.MaxIndep μ A) {κ r e : ℝ}
    (ha : 64 / 100 ≤ wt μ A) (ha' : wt μ A ≤ 655 / 1000) (he0 : 0 ≤ e) (he : e ≤ 4 / 100)
    (h : κ * (wt μ A - e) + (1 - κ) * r = 1 - wt μ A) (hr : 0 < r) (hr' : r ≤ 5 / 1000) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hline : ∀ I, G.Indep I → wt μ (I \ A) ≤ κ * wt μ (A \ I) + (1 - κ) * r)
    {I : Finset V} (hI : G.Indep I) (hy : 0 < wt μ (I \ A)) : 3 / 100 * wt μ A < wt μ (A \ I) := by
  obtain ⟨α, β, hα, hβ, hd, hy', hM⟩ := exists_cond hc.weight (A := A) (by linarith) (by linarith)
  set a := wt μ A with hadef
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < 1 - a := by linarith
  have hS1 : ∀ I, S α I ≤ 1 := fun I => M_le_const hα fun v _ => by split_ifs <;> norm_num
  have hSA : S α A = 1 := by
    have h1 := hd A
    rw [sdiff_self] at h1
    simp only [wt, bot_eq_empty, sum_empty] at h1
    rcases mul_eq_zero.1 h1.symm with h2 | h2 <;> linarith
  obtain ⟨z, hz⟩ : (I \ A).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h0
    rw [h0] at hy; simp [wt] at hy
  obtain ⟨hzI, hzA⟩ := mem_sdiff.1 hz
  have hrow : ∀ I, G.Indep I → S α I + 15 / 16 * S β I ≤ 1007 / 1000 := fun I hI => by
    have h1 := hline I hI
    rw [hd, hy'] at h1
    exact row_of_line ha ha' he he0 h hr hr' hκ hκ1 (hS1 I) h1
  have key := left_core (s := (1 - a) / a) (j := fun v => G.link μ v / a ^ 4) hc.nbhds hα hβ hA.1 hSA
    (fun z hz => exists_edge hc.weight.pos hA hz) hrow
    (fun v => by
      simp only [link_eq, L_expand G hM v]
      field_simp)
    (by rw [le_div_iff₀ ha0]; linarith) (by rw [div_le_iff₀ ha0]; linarith)
    (fun v => by
      have h1 : 1 + (1 - a) / a = 1 / a := by field_simp; ring
      have h2 : (64 / 100 : ℝ) ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ (by norm_num) ha 4
      have h3 := link_ge hc hη v
      rw [h1, div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity), sub_mul,
        div_mul_cancel₀ _ (by positivity)]
      norm_num at h2 h3 ⊢
      linarith)
    hI hzI hzA
  rw [hd]
  nlinarith

end Turan5.Pair
