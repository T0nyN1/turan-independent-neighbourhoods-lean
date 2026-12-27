import Turan5.Middle
import Turan5.Uniform.Basic

/-!
# Lemma 3.5: existence of a supporting pair

For an independent set `I` the paper's `d`, `y` are `dOf μ A I`, `yOf μ A I`; `t = (1 - wt μ A) / 4`.
From `Near G μ η` with `η ≤ 1 / 10 ^ 12` only the lower bound `link_ge` for the link probabilities is used.
-/

set_option linter.unusedSectionVars false

namespace Turan5

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

namespace Pair

/-! ### Weights of sets -/

theorem wt_nonneg {μ : V → ℝ} (h : ∀ v, 0 < μ v) (I : Finset V) : 0 ≤ wt μ I :=
  sum_nonneg fun v _ => (h v).le

theorem wt_sdiff_add_inter (μ : V → ℝ) (I K : Finset V) : wt μ (I \ K) + wt μ (I ∩ K) = wt μ I := by
  unfold wt
  rw [add_comm, sum_inter_add_sum_sdiff]

theorem wt_compl {μ : V → ℝ} (h : ∑ v, μ v = 1) (A : Finset V) : wt μ Aᶜ = 1 - wt μ A := by
  unfold wt
  linarith [sum_add_sum_compl A μ]

theorem dOf_nonneg {μ : V → ℝ} (h : ∀ v, 0 < μ v) (A I : Finset V) : 0 ≤ dOf μ A I := wt_nonneg h _

theorem yOf_nonneg {μ : V → ℝ} (h : ∀ v, 0 < μ v) (A I : Finset V) : 0 ≤ yOf μ A I := wt_nonneg h _

theorem dOf_le {μ : V → ℝ} (h : ∀ v, 0 < μ v) (A I : Finset V) : dOf μ A I ≤ wt μ A := by
  have h1 := wt_sdiff_add_inter μ A I
  have h2 := wt_nonneg h (A ∩ I)
  unfold dOf; linarith

theorem yOf_le {μ : V → ℝ} (h : IsWeight μ) (A I : Finset V) : yOf μ A I ≤ 1 - wt μ A := by
  rw [← wt_compl h.sum_one]
  exact sum_le_sum_of_subset_of_nonneg (fun v hv => mem_compl.2 (mem_sdiff.1 hv).2) fun v _ _ => (h.pos v).le

theorem dOf_self (μ : V → ℝ) (A : Finset V) : dOf μ A A = 0 := by simp [dOf, wt]

theorem yOf_self (μ : V → ℝ) (A : Finset V) : yOf μ A A = 0 := by simp [yOf, wt]

/-- Lemma 3.3 (i). -/
theorem yOf_le_dOf {G : FiveGraph V} {μ : V → ℝ} {A I : Finset V} (hA : G.MaxIndep μ A) (hI : G.Indep I) :
    yOf μ A I ≤ dOf μ A I := by
  have h1 := wt_sdiff_add_inter μ A I
  have h2 := wt_sdiff_add_inter μ I A
  rw [inter_comm] at h2
  have h3 := hA.2 I hI
  unfold dOf yOf; linarith

/-! ### Neighbourhoods of tuples -/

/-- The neighbourhood of a tuple is independent (it is empty if two entries coincide). -/
theorem nbhd_indep {G : FiveGraph V} (h : G.IndepNbhds) (t : Fin 4 → V) : G.Indep (G.nbhd (univ.image t)) := by
  by_cases hc : (univ.image t).card = 4
  · exact h _ hc
  · have hle : (univ.image t).card ≤ 4 := card_image_le.trans (by simp)
    intro f hf hsub
    have h5 := G.card_eq_five f hf
    obtain ⟨v, hv⟩ : f.Nonempty := card_pos.1 (by omega)
    have h6 := G.card_eq_five _ (mem_filter.1 (hsub hv)).2
    have := card_insert_le v (univ.image t)
    omega

/-- The mean of `y` over the neighbourhoods of random quadruples. -/
theorem sum_yOf (G : FiveGraph V) (μ : V → ℝ) (A : Finset V) :
    ∑ t : Fin 4 → V, (∏ i, μ (t i)) * yOf μ A (G.nbhd (univ.image t)) = ∑ v ∈ Aᶜ, μ v * G.link μ v := by
  have h : ∀ N : Finset V, yOf μ A N = ∑ v ∈ Aᶜ, μ v * (if v ∈ N then 1 else 0) := by
    intro N
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    unfold yOf wt
    refine sum_congr ?_ fun _ _ => rfl
    ext v; simp only [mem_sdiff, mem_filter, mem_compl]; tauto
  simp only [h, FiveGraph.link, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun t _ => ?_
  rw [FiveGraph.ind_cons]; ring

/-- The lower bound for all link probabilities. -/
theorem link_ge {G : FiveGraph V} {μ : V → ℝ} {η : ℝ} (hc : Near G μ η) (hη : η ≤ 1 / 10 ^ 12) (v : V) :
    40 / 81 - 2 / 10 ^ 12 ≤ G.link μ v := by
  have h1 := (abs_le.1 (hc.link v)).1
  have h2 := hc.large
  linarith

/-- If `y ≤ c` for all independent sets, then `b · 40 / 81 ≤ c` up to the error. -/
theorem mean_le {G : FiveGraph V} {μ : V → ℝ} {η : ℝ} (hc : Near G μ η) (hη : η ≤ 1 / 10 ^ 12) (A : Finset V)
    {c : ℝ} (h : ∀ I, G.Indep I → yOf μ A I ≤ c) : (1 - wt μ A) * (40 / 81 - 2 / 10 ^ 12) ≤ c := by
  rw [← wt_compl hc.weight.sum_one, wt, sum_mul]
  refine (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (link_ge hc hη v) (hc.weight.pos v).le).trans ?_
  rw [← sum_yOf]
  calc _ ≤ ∑ t : Fin 4 → V, (∏ i, μ (t i)) * c :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h _ (nbhd_indep hc.nbhds t))
          (prod_nonneg fun _ _ => (hc.weight.pos _).le)
    _ = c := by rw [← sum_mul, sum_prod_weights hc.weight.sum_one, one_mul]

/-- `A` is not everything. -/
theorem wt_lt_one {G : FiveGraph V} {μ : V → ℝ} {η : ℝ} {A : Finset V} (hc : Near G μ η) (hη : η ≤ 1 / 10 ^ 12)
    (hA : G.Indep A) : wt μ A < 1 := by
  by_contra hlt
  have hall : ∀ v, v ∈ A := by
    intro v
    by_contra hv
    have h1 := wt_compl hc.weight.sum_one A
    have h2 : μ v ≤ wt μ Aᶜ :=
      single_le_sum (f := μ) (fun w _ => (hc.weight.pos w).le) (mem_compl.2 hv)
    linarith [hc.weight.pos v]
  have h0 : G.J μ = 0 := sum_eq_zero fun x _ => by
    rw [FiveGraph.ind_of_notMem fun hx => hA _ hx fun u _ => hall u, mul_zero]
  have := hc.large
  rw [h0] at this
  norm_num at this hη
  linarith

/-- Some independent set has `y > b / 4`. -/
theorem exists_large_y {G : FiveGraph V} {μ : V → ℝ} {η : ℝ} {A : Finset V} (hc : Near G μ η)
    (hη : η ≤ 1 / 10 ^ 12) (hA : G.Indep A) : ∃ I, G.Indep I ∧ (1 - wt μ A) / 4 < yOf μ A I := by
  by_contra h
  push Not at h
  have h1 := mean_le hc hη A h
  have h2 := wt_lt_one hc hη hA
  linarith

end Pair

open Pair in
/-- **Lemma 3.5**, with the definition of `r`. -/
theorem pairExists : PairExists := by
  intro V _ _ G μ A η hc hη hA
  set t := (1 - wt μ A) / 4 with ht
  have hb := wt_lt_one hc hη hA.1
  have ht0 : 0 < t := by rw [ht]; linarith
  have hpos := hc.weight.pos
  classical
  let F : Finset (Finset V) := univ.filter fun I => G.Indep I ∧ dOf μ A I ≤ t
  let F' : Finset (Finset V) := univ.filter fun I => G.Indep I ∧ t ≤ dOf μ A I
  have hAF : A ∈ F := by
    simp only [F, mem_filter, mem_univ, true_and]
    exact ⟨hA.1, by rw [dOf_self]; exact ht0.le⟩
  obtain ⟨K, hK, hKy⟩ := exists_large_y hc hη hA.1
  have hKF : K ∈ F' := by
    simp only [F', mem_filter, mem_univ, true_and]
    exact ⟨hK, by linarith [yOf_le_dOf hA hK]⟩
  let g : Finset V → ℝ → ℝ := fun I κ => yOf μ A I - κ * dOf μ A I
  have hg : ∀ I, Continuous (g I) := fun I => by fun_prop
  let φ : ℝ → ℝ := fun κ => F.sup' ⟨A, hAF⟩ fun I => g I κ
  let ψ : ℝ → ℝ := fun κ => F'.sup' ⟨K, hKF⟩ fun I => g I κ
  have hφ : Continuous φ := Continuous.finset_sup'_apply _ fun I _ => hg I
  have hψ : Continuous ψ := Continuous.finset_sup'_apply _ fun I _ => hg I
  have h0 : φ 0 < ψ 0 := by
    have h1 : φ 0 ≤ t := by
      refine sup'_le _ _ fun I hI => ?_
      obtain ⟨h1, h2⟩ := (mem_filter.1 hI).2
      simp only [g, zero_mul, sub_zero]
      exact (yOf_le_dOf hA h1).trans h2
    have h2 : g K 0 ≤ ψ 0 := le_sup' (fun I => g I 0) hKF
    simp only [g, zero_mul, sub_zero] at h2
    linarith
  have h1 : ψ 1 ≤ φ 1 := by
    have h1 : ψ 1 ≤ 0 := by
      refine sup'_le _ _ fun I hI => ?_
      obtain ⟨h1, h2⟩ := (mem_filter.1 hI).2
      simp only [g, one_mul]
      linarith [yOf_le_dOf hA h1]
    have h2 : g A 1 ≤ φ 1 := le_sup' (fun I => g I 1) hAF
    simp only [g, dOf_self, yOf_self] at h2
    linarith
  obtain ⟨κ, ⟨hκ0, hκ1⟩, hκ⟩ : (0 : ℝ) ∈ (fun κ => ψ κ - φ κ) '' Set.Icc 0 1 :=
    intermediate_value_Icc' zero_le_one (hψ.sub hφ).continuousOn ⟨sub_nonpos.2 h1, (sub_pos.2 h0).le⟩
  have hκ' : ψ κ = φ κ := by simpa [sub_eq_zero] using hκ
  have hκpos : 0 < κ := by
    rcases hκ0.eq_or_lt with h | h
    · rw [← h] at hκ'; linarith
    · exact h
  obtain ⟨I₀, hI₀, e₀⟩ := exists_mem_eq_sup' ⟨A, hAF⟩ fun I => g I κ
  obtain ⟨I₁, hI₁, e₁⟩ := exists_mem_eq_sup' ⟨K, hKF⟩ fun I => g I κ
  change φ κ = g I₀ κ at e₀
  change ψ κ = g I₁ κ at e₁
  obtain ⟨hi₀, hd₀⟩ := (mem_filter.1 hI₀).2
  obtain ⟨hi₁, hd₁⟩ := (mem_filter.1 hI₁).2
  set c := φ κ with hcdef
  have hline : ∀ I, G.Indep I → yOf μ A I ≤ κ * dOf μ A I + c := by
    intro I hI
    rcases le_total (dOf μ A I) t with h | h
    · have : g I κ ≤ φ κ := le_sup' (fun I => g I κ) (mem_filter.2 ⟨mem_univ _, hI, h⟩)
      simp only [g] at this; linarith
    · have : g I κ ≤ ψ κ := le_sup' (fun I => g I κ) (mem_filter.2 ⟨mem_univ _, hI, h⟩)
      simp only [g] at this; linarith
  have hc0 : 0 ≤ c := by
    have := hline A hA.1
    rw [dOf_self, yOf_self] at this; linarith
  have hon₀ : yOf μ A I₀ = κ * dOf μ A I₀ + c := by simp only [g] at e₀; linarith
  have hon₁ : yOf μ A I₁ = κ * dOf μ A I₁ + c := by rw [hκ'] at e₁; simp only [g] at e₁; linarith
  have hle₀ := yOf_le_dOf hA hi₀
  -- the point `(r, r)` of the line
  obtain ⟨r, hr0, hrd, hr1, hrc⟩ : ∃ r, 0 ≤ r ∧ r ≤ dOf μ A I₀ ∧ (κ = 1 → r = 0) ∧ c = (1 - κ) * r := by
    rcases hκ1.eq_or_lt with h | h
    · refine ⟨0, le_rfl, dOf_nonneg hpos _ _, fun _ => rfl, ?_⟩
      rw [h] at hon₀; linarith
    · have h2 : 0 < 1 - κ := by linarith
      refine ⟨c / (1 - κ), div_nonneg hc0 h2.le, ?_, fun h' => absurd h' h.ne, by field_simp⟩
      rw [div_le_iff₀ h2]; linarith
  rw [hrc] at hline hon₀ hon₁
  by_cases hr : r = 0
  · refine ⟨κ, r, A, I₁, ⟨hA.1, hi₁, hκpos, hκ1, hr0, ?_, hr1, hline, ?_, hon₁, ?_, hd₁, fun _ => rfl⟩⟩
    · rw [dOf_self, hr]
    · rw [dOf_self, yOf_self, hr]; ring
    · rw [dOf_self]; exact ht0.le
  · exact ⟨κ, r, I₀, I₁, ⟨hi₀, hi₁, hκpos, hκ1, hr0, hrd, hr1, hline, hon₀, hon₁, hd₀, hd₁, fun h => absurd h hr⟩⟩

end Turan5
