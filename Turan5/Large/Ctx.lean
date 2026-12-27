import Turan5.Large.Basic

/-!
# The situation of Proposition 3.16, normalised

We divide all equations by powers of `a`. The only parameters left are `s = σ = b / a`, `j = J / a ^ 4` and an error `h`:
the link probabilities may differ from `J` by a small amount, and `J` may be a little smaller than `40 / 81`.
With `h = 0` this is the situation of Proposition 3.16; small `h` are used for the stability theorem.
-/

set_option linter.unusedSectionVars false

namespace Turan5.Large

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The assumptions of Proposition 3.16 in normalised form, with an error `h`. -/
structure Ctx (G : FiveGraph V) (A : Finset V) (α β : V → ℝ) (s j h : ℝ) : Prop where
  nbhds : G.IndepNbhds
  hα : Prob α
  hβ : Prob β
  suppα : ∀ v, 0 < α v ↔ v ∈ A
  suppβ : ∀ v, 0 < β v ↔ v ∉ A
  indepA : G.Indep A
  edge : ∀ z, z ∉ A → ∃ v₁ v₂ v₃ v₄, v₁ ∈ A ∧ v₂ ∈ A ∧ v₃ ∈ A ∧ v₄ ∈ A ∧
    ({z, v₁, v₂, v₃, v₄} : Finset V) ∈ G.edges
  max : ∀ I, G.Indep I → S α I + s * S β I ≤ 1
  link : ∀ v, |L G α α α α v + 4 * s * L G α α α β v + 6 * s ^ 2 * L G α α β β v
    + 4 * s ^ 3 * L G α β β β v + s ^ 4 * L G β β β β v - j| ≤ h
  s_pos : 0 < s
  s_le : s ≤ 527 / 1000
  j_ge : 40 / 81 * (1 + s) ^ 4 - h ≤ j
  h_nonneg : 0 ≤ h
  h_le : h ≤ 1 / 10 ^ 10

/-- Expansion of the link probability with respect to the types of the quadruples. -/
theorem L_expand (G : FiveGraph V) {μ α β : V → ℝ} {a b : ℝ}
    (h : ∀ f : V → ℝ, M μ f = a * M α f + b * M β f) (v : V) :
    L G μ μ μ μ v = a ^ 4 * L G α α α α v + 4 * a ^ 3 * b * L G α α α β v
      + 6 * a ^ 2 * b ^ 2 * L G α α β β v + 4 * a * b ^ 3 * L G α β β β v + b ^ 4 * L G β β β β v := by
  have h4 : ∀ ρ₁ ρ₂ ρ₃, L G ρ₁ ρ₂ ρ₃ μ v = a * L G ρ₁ ρ₂ ρ₃ α v + b * L G ρ₁ ρ₂ ρ₃ β v := by
    intro ρ₁ ρ₂ ρ₃; simp only [L, h, M_add, M_mul]
  have h3 : ∀ ρ₁ ρ₂ ρ₄, L G ρ₁ ρ₂ μ ρ₄ v = a * L G ρ₁ ρ₂ α ρ₄ v + b * L G ρ₁ ρ₂ β ρ₄ v := by
    intro ρ₁ ρ₂ ρ₃; simp only [L, h, M_add, M_mul]
  have h2 : ∀ ρ₁ ρ₃ ρ₄, L G ρ₁ μ ρ₃ ρ₄ v = a * L G ρ₁ α ρ₃ ρ₄ v + b * L G ρ₁ β ρ₃ ρ₄ v := by
    intro ρ₁ ρ₂ ρ₃; simp only [L, h, M_add, M_mul]
  have h1 : ∀ ρ₂ ρ₃ ρ₄, L G μ ρ₂ ρ₃ ρ₄ v = a * L G α ρ₂ ρ₃ ρ₄ v + b * L G β ρ₂ ρ₃ ρ₄ v := by
    intro ρ₁ ρ₂ ρ₃; simp only [L, h]
  simp only [h1, h2, h3, h4]
  have t1a : L G α α β α v = L G α α α β v := L_swap34 ..
  have t1b : L G α β α α v = L G α α α β v := by rw [L_swap23, t1a]
  have t1c : L G β α α α v = L G α α α β v := by rw [L_swap12, t1b]
  have t2a : L G α β α β v = L G α α β β v := L_swap23 ..
  have t2b : L G β α α β v = L G α α β β v := by rw [L_swap12, t2a]
  have t2c : L G α β β α v = L G α α β β v := by rw [L_swap34, t2a]
  have t2d : L G β α β α v = L G α α β β v := by rw [L_swap34, t2b]
  have t2e : L G β β α α v = L G α α β β v := by rw [L_swap23, t2d]
  have t3a : L G β α β β v = L G α β β β v := L_swap12 ..
  have t3b : L G β β α β v = L G α β β β v := by rw [L_swap23, t3a]
  have t3c : L G β β β α v = L G α β β β v := by rw [L_swap34, t3b]
  rw [t1a, t1b, t1c, t2a, t2b, t2c, t2d, t2e, t3a, t3b, t3c]
  ring

/-- Almost stationary weights with `a ≥ 0.655` give the normalised situation. -/
theorem ctx_of_near {G : FiveGraph V} {μ : V → ℝ} {A : Finset V} {η : ℝ} (hc : Near G μ η)
    (hη : η ≤ 1 / 10 ^ 12) (hA : G.MaxIndep μ A) (ha : 655 / 1000 ≤ wt μ A) :
    ∃ α β s j, Ctx G A α β s j (6 * η) ∧ (∀ v, μ v = wt μ A * α v + (1 - wt μ A) * β v) ∧
      s = (1 - wt μ A) / wt μ A := by
  obtain ⟨hnb, ⟨hpos, hsum⟩, hstat, hlarge⟩ := hc
  obtain ⟨hind, hmax⟩ := hA
  -- every vertex outside `A` lies in an edge with four vertices of `A`
  have hedge : ∀ z, z ∉ A → ∃ v₁ v₂ v₃ v₄, v₁ ∈ A ∧ v₂ ∈ A ∧ v₃ ∈ A ∧ v₄ ∈ A ∧
      ({z, v₁, v₂, v₃, v₄} : Finset V) ∈ G.edges := by
    intro z hz
    have hni : ¬ G.Indep (insert z A) := by
      intro h
      have h1 := hmax _ h
      unfold wt at h1
      rw [sum_insert hz] at h1
      linarith [hpos z]
    unfold FiveGraph.Indep at hni
    push Not at hni
    obtain ⟨f, hf, hsub⟩ := hni
    have hzf : z ∈ f := by
      by_contra hzf
      exact hind f hf fun u hu => (mem_insert.1 (hsub hu)).resolve_left fun h => hzf (h ▸ hu)
    have hcard : (f.erase z).card = 4 := by rw [card_erase_of_mem hzf, G.card_eq_five f hf]
    obtain ⟨v₁, v₂, v₃, v₄, -, -, -, -, -, -, h4⟩ := card_eq_four.1 hcard
    have hmem : ∀ u ∈ f.erase z, u ∈ A := fun u hu =>
      (mem_insert.1 (hsub (mem_of_mem_erase hu))).resolve_left (ne_of_mem_erase hu)
    refine ⟨v₁, v₂, v₃, v₄, hmem _ (by simp [h4]), hmem _ (by simp [h4]), hmem _ (by simp [h4]),
      hmem _ (by simp [h4]), ?_⟩
    rw [← h4, insert_erase hzf]; exact hf
  -- `A` is not everything
  obtain ⟨z₀, hz₀⟩ : ∃ z, z ∉ A := by
    by_contra h
    push Not at h
    have : G.J μ = 0 := by
      refine sum_eq_zero fun x _ => ?_
      have : G.ind x = 0 := by
        unfold FiveGraph.ind
        rw [ite_eq_right]
        exact fun hx => hind _ hx fun u _ => h u
      rw [this, mul_zero]
    rw [this] at hlarge; norm_num at hlarge hη; linarith
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hstat z₀)
  set a := wt μ A with hadef
  set b := ∑ v ∈ Aᶜ, μ v with hbdef
  have hab : a + b = 1 := by
    rw [hadef, hbdef, ← hsum]; exact sum_add_sum_compl A μ
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := sum_pos (fun v _ => hpos v) ⟨z₀, by simpa using hz₀⟩
  let α : V → ℝ := fun v => if v ∈ A then μ v / a else 0
  let β : V → ℝ := fun v => if v ∈ A then 0 else μ v / b
  have hM : ∀ f : V → ℝ, M μ f = a * M α f + b * M β f := by
    intro f
    simp only [M, mul_sum, ← sum_add_distrib, α, β]
    refine sum_congr rfl fun v _ => ?_
    split_ifs
    · field_simp; ring
    · field_simp; ring
  have hα : Prob α := by
    refine ⟨fun v => ?_, ?_⟩
    · simp only [α]; split_ifs
      · exact (div_pos (hpos v) ha0).le
      · exact le_rfl
    · simp only [α]
      rw [← sum_filter, ← sum_div, filter_mem_eq_inter, univ_inter]
      exact div_self ha0.ne'
  have hβ : Prob β := by
    refine ⟨fun v => ?_, ?_⟩
    · simp only [β]; split_ifs
      · exact le_rfl
      · exact (div_pos (hpos v) hb0).le
    · have h1 := hM fun _ => 1
      rw [M_const hα] at h1
      simp only [M, mul_one] at h1
      rw [hsum] at h1
      have h2 : b * (∑ v, β v) = b * 1 := by linarith
      exact mul_left_cancel₀ hb0.ne' h2
  have h4 : (0 : ℝ) < a ^ 4 := by positivity
  have hE : η / a ^ 4 ≤ 6 * η := by
    rw [div_le_iff₀ h4]
    have : (655 / 1000 : ℝ) ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ (by norm_num) ha 4
    norm_num at this
    nlinarith
  have hb' : 1 - a = b := by linarith
  refine ⟨α, β, b / a, G.J μ / a ^ 4, ⟨hnb, hα, hβ, ?_, ?_, hind, hedge, ?_, ?_, div_pos hb0 ha0, ?_, ?_,
    by linarith, by norm_num at hη ⊢; linarith⟩, ?_, by rw [hb']⟩
  · intro v
    simp only [α]
    split_ifs with h
    · exact iff_of_true (div_pos (hpos v) ha0) h
    · exact iff_of_false (lt_irrefl _) h
  · intro v
    simp only [β]
    split_ifs with h
    · exact iff_of_false (lt_irrefl _) (not_not.2 h)
    · exact iff_of_true (div_pos (hpos v) hb0) h
  · intro I hI
    have h1 := hmax I hI
    have h2 : wt μ I = a * S α I + b * S β I := by
      unfold S; rw [← hM]; simp [wt, M]
    rw [h2] at h1
    have : S α I + b / a * S β I = (a * S α I + b * S β I) / a := by field_simp
    rw [this, div_le_one ha0]; exact h1
  · intro v
    have h1 := hstat v
    rw [link_eq, L_expand G hM v] at h1
    refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right h1 h4.le).trans hE)
    rw [← abs_of_pos h4, ← abs_div, abs_of_pos h4]
    congr 1
    field_simp
  · rw [div_le_iff₀ ha0]; linarith
  · have : (1 + b / a) = 1 / a := by field_simp; exact hab
    rw [this, div_pow, one_pow, mul_one_div]
    have h1 := div_le_div_of_nonneg_right hlarge h4.le
    rw [sub_div] at h1
    linarith
  · intro v
    rw [hb']
    simp only [α, β]
    split_ifs
    · field_simp; ring
    · field_simp; ring

/-- A counterexample with `a ≥ 0.655` gives the normalised situation without an error. -/
theorem ctx_of_counterexample {G : FiveGraph V} {μ : V → ℝ} {A : Finset V} (hc : Counterexample G μ)
    (hA : G.MaxIndep μ A) (ha : 655 / 1000 ≤ wt μ A) :
    ∃ α β s j, Ctx G A α β s j 0 := by
  obtain ⟨α, β, s, j, c, -⟩ := ctx_of_near hc.near (by norm_num) hA ha
  exact ⟨α, β, s, j, by simpa using c⟩

end Turan5.Large
