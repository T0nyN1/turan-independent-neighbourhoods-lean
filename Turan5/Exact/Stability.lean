import Turan5.Exact.Perturb

/-!
# Theorem 4.1 (stability)

Let `J ≥ 40 / 81 - s ^ 4` for uniform weights. By `link_le_of_bound` no link probability is larger than `J + 5 s ^ 2`,
so all but a fraction `5 s` of the vertices have a link probability in `[J - s, J + s]`. On the remaining vertices the uniform
weights satisfy `Near` with the error `100 s`. `NearStability` gives a set `A'`; the deleted vertices are added to it.
-/

namespace Turan5

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Few vertices have a link probability far below the mean, if none is far above. -/
theorem wt_bad_le (G : FiveGraph V) {μ : V → ℝ} (h0 : ∀ v, 0 ≤ μ v) (h1 : ∑ v, μ v = 1) {t s : ℝ}
    (hup : ∀ v, G.link μ v ≤ G.J μ + t) :
    s * wt μ (univ.filter fun v => G.link μ v < G.J μ - s) ≤ t := by
  have hmean : ∑ v, μ v * (G.J μ + t - G.link μ v) = t := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, G.sum_mul_link]
    ring
  rw [← hmean]
  unfold wt
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun v hv => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ =>
      mul_nonneg (h0 v) (by linarith [hup v]))
  have hv' := (mem_filter.1 hv).2
  have ht : 0 ≤ t := by
    rw [← hmean]
    exact Finset.sum_nonneg fun v _ => mul_nonneg (h0 v) (by linarith [hup v])
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (h0 v)

/-- Uniform weights on the vertices with `P`, as weights on all vertices. -/
noncomputable def unifOn (P : V → Prop) [DecidablePred P] (v : V) : ℝ :=
  if P v then 1 / ((univ.filter P).card : ℝ) else 0

omit [DecidableEq V] in
theorem unifOn_nonneg (P : V → Prop) [DecidablePred P] (v : V) : 0 ≤ unifOn P v := by
  unfold unifOn; split_ifs <;> positivity

omit [DecidableEq V] in
theorem sum_unifOn (P : V → Prop) [DecidablePred P] (h : 0 < (univ.filter P).card) :
    ∑ v, unifOn P v = 1 := by
  unfold unifOn
  have : (0 : ℝ) < (univ.filter P).card := by exact_mod_cast h
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  field_simp

omit [DecidableEq V] in
/-- The total variation distance of uniform weights and uniform weights on the vertices with `P`. -/
theorem sum_abs_unif_sub (P : V → Prop) [DecidablePred P] (h : 0 < (univ.filter P).card) :
    ∑ v, |1 / (Fintype.card V : ℝ) - unifOn P v| =
      2 * wt (fun _ => 1 / (Fintype.card V : ℝ)) (univ.filter fun v => ¬ P v) := by
  have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset V)) P
  rw [Finset.card_univ] at hc
  have hc' : ((univ.filter P).card : ℝ) + (univ.filter fun v => ¬ P v).card = Fintype.card V := by
    exact_mod_cast hc
  have hN : (0 : ℝ) < (univ.filter P).card := by exact_mod_cast h
  have hB : (0 : ℝ) ≤ (univ.filter fun v => ¬ P v).card := Nat.cast_nonneg _
  have hn : (0 : ℝ) < Fintype.card V := by linarith
  have hle : 1 / (Fintype.card V : ℝ) ≤ 1 / (univ.filter P).card :=
    one_div_le_one_div_of_le hN (by linarith)
  rw [← Finset.sum_filter_add_sum_filter_not univ P]
  have e1 : ∀ v ∈ univ.filter P, |1 / (Fintype.card V : ℝ) - unifOn P v| =
      1 / ((univ.filter P).card : ℝ) - 1 / Fintype.card V := by
    intro v hv
    unfold unifOn
    rw [ite_eq_left (mem_filter.1 hv).2, abs_of_nonpos (by linarith)]
    ring
  have e2 : ∀ v ∈ univ.filter (fun v => ¬ P v), |1 / (Fintype.card V : ℝ) - unifOn P v| =
      1 / (Fintype.card V : ℝ) := by
    intro v hv
    unfold unifOn
    rw [ite_eq_right (mem_filter.1 hv).2, sub_zero, abs_of_nonneg (by positivity)]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
  unfold wt
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [← hc']
  rw [← hc'] at hn
  field_simp
  ring

/-- Membership in the set `A'` of vertices of the restricted graph, with the deleted vertices added. -/
def extendSet (P : V → Prop) [DecidablePred P] (A' : Finset {v // P v}) : Finset V :=
  A'.map (Function.Embedding.subtype P) ∪ univ.filter fun v => ¬ P v

theorem mem_extendSet (P : V → Prop) [DecidablePred P] (A' : Finset {v // P v}) (v : {v // P v}) :
    (v : V) ∈ extendSet P A' ↔ v ∈ A' := by
  unfold extendSet
  rw [mem_union, mem_map, mem_filter]
  constructor
  · rintro (⟨w, hw, hwv⟩ | h)
    · have : w = v := Subtype.ext hwv
      rwa [← this]
    · exact (h.2 v.2).elim
  · intro h
    exact Or.inl ⟨v, h, rfl⟩

theorem loss_restrict (G : FiveGraph V) (P : V → Prop) [DecidablePred P] {μ : V → ℝ}
    (h : ∀ v, ¬ P v → μ v = 0) (A' : Finset {v // P v}) :
    (G.restrict P).loss (fun v => μ v) A' = G.loss μ (extendSet P A') := by
  rw [loss_eq, loss_eq, ← sum_restrict P h (lossFun G (extendSet P A'))]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  unfold lossFun
  simp only [mem_extendSet, G.ind_restrict]

theorem wt_restrict (P : V → Prop) [DecidablePred P] {μ : V → ℝ} (h : ∀ v, ¬ P v → μ v = 0)
    (A' : Finset {v // P v}) : wt (fun v : {v // P v} => μ v) A' = wt μ (extendSet P A') := by
  unfold wt extendSet
  rw [Finset.sum_union, Finset.sum_map, Finset.sum_eq_zero (s := univ.filter fun v => ¬ P v), add_zero]
  · rfl
  · exact fun v hv => h v (mem_filter.1 hv).2
  · rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨w, _, rfl⟩ := mem_map.1 hv
    exact (mem_filter.1 hv').2 w.2

/-- The set of vertices for one 5-graph, with explicit errors. -/
theorem exists_set_of_near {K : ℝ} (h1 : WeightedBound)
    (h2 : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : FiveGraph V) (μ : V → ℝ) (η : ℝ),
      Near G μ η → η ≤ 1 / 10 ^ 12 → ∃ A : Finset V, G.loss μ A ≤ K * η ∧ (wt μ A - 2 / 3) ^ 2 ≤ K * η)
    (G : FiveGraph V) (hG : G.IndepNbhds) (hV : 0 < Fintype.card V) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1 / 10 ^ 14)
    (hJ : 40 / 81 - s ^ 4 ≤ G.J fun _ => 1 / (Fintype.card V : ℝ)) :
    ∃ A : Finset V, G.loss (fun _ => 1 / (Fintype.card V : ℝ)) A ≤ K * (100 * s) + 50 * s ∧
      ∃ x : ℝ, (x - 2 / 3) ^ 2 ≤ K * (100 * s) ∧
        |wt (fun _ => 1 / (Fintype.card V : ℝ)) A - x| ≤ 10 * s := by
  classical
  set μ : V → ℝ := fun _ => 1 / (Fintype.card V : ℝ) with hμ
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have hμ0 : ∀ v, 0 ≤ μ v := fun v => by simp only [hμ]; positivity
  have hμ1 : ∑ v, μ v = 1 := by simp [hμ, hn.ne']
  have hs1' : s ≤ 1 / 100 := hs1.trans (by norm_num)
  have hup : ∀ v, G.link μ v ≤ G.J μ + 5 * s ^ 2 :=
    link_le_of_bound G (h1 V G hG) hμ0 hμ1 (by positivity) (by nlinarith)
      (by rw [← pow_mul]; exact hJ)
  have hs2 : 5 * s ^ 2 ≤ s := by nlinarith
  set P : V → Prop := fun v => G.J μ - s ≤ G.link μ v with hP
  set β : ℝ := wt μ (univ.filter fun v => ¬ P v) with hβ
  have hβ1 : β ≤ 5 * s := by
    have h := wt_bad_le G hμ0 hμ1 (s := s) hup
    have h' : β = wt μ (univ.filter fun v => G.link μ v < G.J μ - s) := by
      simp only [hβ, hP, not_le]
    rw [← h'] at h
    have : s * β ≤ s * (5 * s) := by linarith [h, sq s]
    exact le_of_mul_le_mul_left this hs0
  have hcard : 0 < (univ.filter P).card := by
    rw [Finset.card_pos, Finset.filter_nonempty_iff]
    by_contra hcon
    push Not at hcon
    have : (univ.filter fun v => ¬ P v) = univ :=
      Finset.filter_true_of_mem fun v hv => hcon v hv
    have hb1 : β = 1 := by rw [hβ, this]; exact hμ1
    linarith
  set ν : V → ℝ := unifOn P with hν
  have hν0 : ∀ v, 0 ≤ ν v := unifOn_nonneg P
  have hν1 : ∑ v, ν v = 1 := sum_unifOn P hcard
  have hz : ∀ v, ¬ P v → ν v = 0 := fun v hv => by simp only [hν, unifOn]; exact ite_eq_right hv
  have hD : ∑ v, |μ v - ν v| ≤ 10 * s := by
    have := sum_abs_unif_sub P hcard
    simp only [hμ, hν]
    rw [this]
    have : wt (fun _ => 1 / (Fintype.card V : ℝ)) (univ.filter fun v => ¬ P v) = β := rfl
    linarith
  have hJd := abs_le.1 (abs_J_sub_le G hμ0 hν0 hμ1 hν1)
  have hNear : Near (G.restrict P) (fun v => ν v) (100 * s) := by
    refine ⟨hG.restrict P, ⟨fun v => ?_, ?_⟩, fun v => ?_, ?_⟩
    · have : ν v = 1 / ((univ.filter P).card : ℝ) := by
        simp only [hν, unifOn]; exact ite_eq_left v.2
      have hc : (0 : ℝ) < (univ.filter P).card := by exact_mod_cast hcard
      show 0 < ν v
      rw [this]; positivity
    · rw [← hν1]
      exact Fintype.sum_of_injective (fun v : {v // P v} => (v : V)) Subtype.val_injective _ _
        (fun v hv => hz v fun h => hv ⟨⟨v, h⟩, rfl⟩) fun _ => rfl
    · rw [G.link_restrict P hz, G.J_restrict P hz]
      have hl := abs_le.1 (abs_link_sub_le G hμ0 hν0 hμ1 hν1 v)
      have hv1 : G.J μ - s ≤ G.link μ v := v.2
      have hv2 := hup v
      rw [abs_le]
      constructor <;> linarith [hl.1, hl.2, hJd.1, hJd.2]
    · rw [G.J_restrict P hz]
      have : s ^ 4 ≤ s := by
        have := pow_le_pow_of_le_one hs0.le (hs1'.trans (by norm_num)) (show 1 ≤ 4 by norm_num)
        simpa using this
      linarith [hJd.1, hJd.2]
  obtain ⟨A', hA1, hA2⟩ := h2 _ (G.restrict P) (fun v => ν v) (100 * s) hNear (by
    calc 100 * s ≤ 100 * (1 / 10 ^ 14) := by linarith
      _ = 1 / 10 ^ 12 := by norm_num)
  rw [loss_restrict G P hz] at hA1
  rw [wt_restrict P hz] at hA2
  refine ⟨extendSet P A', ?_, wt ν (extendSet P A'), hA2, (abs_wt_sub_le μ ν _).trans hD⟩
  have := abs_le.1 (abs_loss_sub_le G hμ0 hν0 hμ1 hν1 (extendSet P A'))
  linarith [this.1, this.2]

/-- Theorem 4.1. -/
theorem stability_of' (h1 : WeightedBound) (h2 : NearStability) : Stability := by
  obtain ⟨C, hC⟩ := h2
  intro ε hε
  set K : ℝ := max C 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK0 : 0 < K := by linarith
  have h2' : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : FiveGraph V) (μ : V → ℝ) (η : ℝ),
      Near G μ η → η ≤ 1 / 10 ^ 12 →
        ∃ A : Finset V, G.loss μ A ≤ K * η ∧ (wt μ A - 2 / 3) ^ 2 ≤ K * η := by
    intro V _ _ G μ η hN hη
    have hη0 : 0 ≤ η := by
      have hne : Nonempty V := by
        by_contra hcon
        have := not_nonempty_iff.1 hcon
        have := hN.weight.sum_one
        simp at this
      exact (abs_nonneg _).trans (hN.link hne.some)
    obtain ⟨A, hA1, hA2⟩ := hC V G μ η hN hη
    have := mul_le_mul_of_nonneg_right (le_max_left C 1) hη0
    exact ⟨A, hA1.trans this, hA2.trans this⟩
  set s : ℝ := min (1 / 10 ^ 14) (min (ε / (200 * K)) (ε ^ 2 / (400 * K))) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 / 10 ^ 14 := min_le_left _ _
  have hs2 : 200 * K * s ≤ ε := by
    have : s ≤ ε / (200 * K) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hs3 : 400 * K * s ≤ ε ^ 2 := by
    have : s ≤ ε ^ 2 / (400 * K) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hsK : s ≤ K * s := by nlinarith
  refine ⟨s ^ 4, by positivity, 1, fun n hn G hG hJ => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hJ' : 40 / 81 - s ^ 4 ≤ G.J fun _ => 1 / (Fintype.card (Fin n) : ℝ) := by
    rw [J_const, Fintype.card_fin, div_pow, one_pow, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hJ
  obtain ⟨A, hA1, x, hx1, hx2⟩ := exists_set_of_near h1 h2' G hG (by rw [Fintype.card_fin]; exact hn) hs0 hs1 hJ'
  rw [Fintype.card_fin] at hA1 hx2
  refine ⟨A, ?_, ?_⟩
  · have hw : wt (fun _ : Fin n => 1 / (n : ℝ)) A = (A.card : ℝ) / n := by
      unfold wt
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hw] at hx2
    have hx3 : |x - 2 / 3| ≤ ε / 2 := by
      apply abs_le_of_sq_le_sq _ (by positivity)
      nlinarith
    calc |(A.card : ℝ) / n - 2 / 3| = |((A.card : ℝ) / n - x) + (x - 2 / 3)| := by congr 1; ring
      _ ≤ |(A.card : ℝ) / n - x| + |x - 2 / 3| := abs_add_le _ _
      _ ≤ 10 * s + ε / 2 := add_le_add hx2 hx3
      _ ≤ ε := by nlinarith
  · have h := dist_le_loss G A hn0
    have h5 : (0 : ℝ) < n ^ 5 := by positivity
    have h6 := mul_le_mul_of_nonneg_left hA1 h5.le
    have h7 : K * (100 * s) + 50 * s ≤ 120 * ε := by nlinarith
    have h8 := mul_le_mul_of_nonneg_left h7 h5.le
    linarith

end Turan5
