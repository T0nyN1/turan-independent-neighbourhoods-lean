import Powers.Local.Basic

/-!
# Local comparison: all links are close to the prescribed ones

`X` is a set of isolated vertices, contained in `R`; the parts are `R \ X` and `V \ R`. Only the triples inside of one part are used for the
links: those of type 3 for the vertices of `R \ X` and those of type 0 for the vertices of `V \ R`.
-/

namespace Powers.Local

open Finset

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem card_eq_of_mem_nbhd (G : KGraph 4 V) {T : Finset V} (hT : T.card = 3) {v : V} (hv : v ∈ G.nbhd T) : v ∉ T := by
  intro h
  have := G.card_eq _ (mem_nbhd.1 hv)
  rw [insert_eq_self.2 h] at this
  omega

/-- A triple of `S` that belongs to the links of all vertices of `e`. -/
theorem exists_common (G : KGraph 4 V) (S e : Finset V) (h : ∑ v ∈ e, miss G S v < S.card.choose 3) :
    ∃ T ∈ S.powersetCard 3, ∀ v ∈ e, insert v T ∈ G.edges := by
  by_contra hc
  push Not at hc
  have h1 : S.powersetCard 3 ⊆ e.biUnion fun v => (S.powersetCard 3).filter fun T => insert v T ∉ G.edges := by
    intro T hT
    obtain ⟨v, hv, hv'⟩ := hc T hT
    exact mem_biUnion.2 ⟨v, hv, mem_filter.2 ⟨hT, hv'⟩⟩
  have h2 := (card_le_card h1).trans card_biUnion_le
  rw [card_powersetCard] at h2
  exact absurd h (not_lt.2 h2)

/-- The triples of a neighbourhood are missing in the links of its vertices. -/
theorem few {G : KGraph 4 V} (hG : G.IndepNbhds) {T Z S : Finset V} {z : V} (hT : T.card = 3) (hz : z ∈ G.nbhd T)
    (hZ : Z ⊆ G.nbhd T) (hS : Z ⊆ S) : Z.card.choose 3 ≤ miss G S z := by
  rw [← card_powersetCard]
  refine card_le_card fun T' hT' => ?_
  obtain ⟨h1, h2⟩ := mem_powersetCard.1 hT'
  exact mem_filter.2 ⟨mem_powersetCard.2 ⟨h1.trans hS, h2⟩, fun he =>
    hG T (by omega) _ he (insert_subset hz (h1.trans hZ))⟩

/-- A bad triple. -/
theorem bad_ineq {m l u v n p P σ : ℝ} (hp : 1 ≤ p) (hpP : p ≤ P) (hn : 0 < n) (hu : 0 ≤ u) (huσ : u ≤ σ * n) (hv : 0 ≤ v) (hvl : v ≤ l)
    (huv : u + v ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n) (h2 : 2 ≤ σ * n) :
    m * m ^ (p - 1) - l ^ (p - 1) * v - 2 * P * σ * n * n ^ (p - 1) ≤ (m - 2) ^ p - (u + v) ^ p := by
  have hr : 0 ≤ p - 1 := by linarith
  have hN : 0 < n ^ (p - 1) := Real.rpow_pos_of_pos hn _
  have h3 := rpow_sub_le (u := u + v) (v := v) hv (by linarith) hp
  have h4 := rpow_sub_le (u := m) (v := m - 2) (by linarith) (by linarith) hp
  rw [rpow_eq_mul hv hp] at h3
  rw [rpow_eq_mul (by linarith : 0 ≤ m) hp] at h4
  have h5 : v * v ^ (p - 1) ≤ v * l ^ (p - 1) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv hvl hr) hv
  have h6 : (u + v) ^ (p - 1) ≤ n ^ (p - 1) := Real.rpow_le_rpow (by linarith) huv hr
  have h7 : m ^ (p - 1) ≤ n ^ (p - 1) := Real.rpow_le_rpow (by linarith) hmn hr
  have h8 : p * (u + v) ^ (p - 1) * (u + v - v) ≤ P * n ^ (p - 1) * (σ * n) := by
    have e : u + v - v = u := by ring
    rw [e]
    have : 0 ≤ (u + v) ^ (p - 1) := Real.rpow_nonneg (by linarith) _
    have hP : 0 ≤ P := by linarith
    gcongr
  have h9 : p * m ^ (p - 1) * (m - (m - 2)) ≤ P * n ^ (p - 1) * (σ * n) := by
    have e : m - (m - 2) = 2 := by ring
    rw [e]
    have : 0 ≤ m ^ (p - 1) := Real.rpow_nonneg (by linarith) _
    have hP : 0 ≤ P := by linarith
    gcongr
  linarith

/-- The final count. -/
theorem count_arith {m l n N ρA ρB β b0 P σ W M1 M3 J1 J2 : ℝ} (hn : 0 < n) (hN : 0 < N) (hβ : 0 < β)
    (hln : l ≤ n) (hm : β * n ≤ m) (hl : β * n ≤ l) (hb0 : 0 < b0) (hA : b0 * N ≤ β * ρA) (hB : b0 * N ≤ β * ρB)
    (hAB : 0 ≤ (m - l) * (ρA - ρB)) (hσ : P * σ * 32 = b0) (h2 : 2 ≤ σ * n) (hσβ : 8 * σ ≤ β) (hβ1 : β ≤ 1)
    (hW : 0 ≤ W) (hM1 : 0 ≤ M1) (hM3 : 0 ≤ M3) (hJ1 : 0 ≤ J1) (hJ2 : 0 ≤ J2)
    (h1 : 2 * W ≤ l * J1) (h3 : 2 * W ≤ m * J2) (h4 : (m - 2 - σ * n) * J1 ≤ 3 * M1) (h5 : (l - 2 - σ * n) * J2 ≤ 3 * M3) :
    b0 / 8 * N * (M1 + M3 + W) ≤ ρB * M1 + ρA * M3 - (ρA + ρB) * (2 * W) + J1 * (m * ρA - 2 * P * σ * n * N) +
      J2 * (l * ρB - 2 * P * σ * n * N) := by
  have hβn : 0 < β * n := by positivity
  have hm0 : 0 < m := by linarith
  have hl0 : 0 < l := by linarith
  have hρA : 0 < ρA := by
    have : 0 < β * ρA := lt_of_lt_of_le (by positivity) hA
    exact pos_of_mul_pos_right this hβ.le
  have hρB : 0 < ρB := by
    have : 0 < β * ρB := lt_of_lt_of_le (by positivity) hB
    exact pos_of_mul_pos_right this hβ.le
  -- the main terms
  have k1 : (ρA + ρB) * (2 * W) ≤ J1 * (m * ρA) + J2 * (l * ρB) := by
    have e1 : m * ρA * m * (2 * W) ≤ m * ρA * m * (l * J1) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have e2 : l * ρB * l * (2 * W) ≤ l * ρB * l * (m * J2) := mul_le_mul_of_nonneg_left h3 (by positivity)
    have e3 : m * l * (ρA + ρB) ≤ m * ρA * m + l * ρB * l := by
      rcases le_total l m with h | h
      · have : ρB ≤ ρA ∨ m = l := by
          rcases h.eq_or_lt with h' | h'
          · exact Or.inr h'.symm
          · left
            have := nonneg_of_mul_nonneg_right hAB (by linarith : 0 < m - l)
            linarith
        rcases this with h' | h'
        · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (mul_le_mul h h' hρB.le hm0.le))]
        · subst h'; linarith
      · have : ρA ≤ ρB ∨ m = l := by
          rcases h.eq_or_lt with h' | h'
          · exact Or.inr h'
          · left
            by_contra hc
            push Not at hc
            nlinarith [mul_pos (sub_pos.2 h') (sub_pos.2 hc)]
        rcases this with h' | h'
        · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (mul_le_mul h h' hρA.le hl0.le))]
        · subst h'; linarith
    have e4 := mul_le_mul_of_nonneg_right e3 (by positivity : 0 ≤ 2 * W)
    have e5 : m * l * ((ρA + ρB) * (2 * W)) ≤ m * l * (J1 * (m * ρA) + J2 * (l * ρB)) := by linarith
    exact le_of_mul_le_mul_left e5 (by positivity)
  -- the bad triples are few compared with the missing sets
  have k2 : 3 / 4 * (β * n) ≤ m - 2 - σ * n := by
    have : 8 * (σ * n) ≤ β * n := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hσβ hn.le
    linarith
  have k3 : 3 / 4 * (β * n) ≤ l - 2 - σ * n := by
    have : 8 * (σ * n) ≤ β * n := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hσβ hn.le
    linarith
  have k4 : β * n * J1 ≤ 4 * M1 := by
    have := mul_le_mul_of_nonneg_right k2 hJ1
    linarith
  have k5 : β * n * J2 ≤ 4 * M3 := by
    have := mul_le_mul_of_nonneg_right k3 hJ2
    linarith
  have k6 : b0 * N * (n * J1) ≤ ρB * (4 * M1) := by
    calc b0 * N * (n * J1) ≤ β * ρB * (n * J1) := mul_le_mul_of_nonneg_right hB (by positivity)
      _ = ρB * (β * n * J1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left k4 hρB.le
  have k7 : b0 * N * (n * J2) ≤ ρA * (4 * M3) := by
    calc b0 * N * (n * J2) ≤ β * ρA * (n * J2) := mul_le_mul_of_nonneg_right hA (by positivity)
      _ = ρA * (β * n * J2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left k5 hρA.le
  have k8 : b0 * N * M1 ≤ ρB * M1 := by
    refine mul_le_mul_of_nonneg_right (hB.trans ?_) hM1
    have := mul_le_mul_of_nonneg_right hβ1 hρB.le
    linarith
  have k9 : b0 * N * M3 ≤ ρA * M3 := by
    refine mul_le_mul_of_nonneg_right (hA.trans ?_) hM3
    have := mul_le_mul_of_nonneg_right hβ1 hρA.le
    linarith
  have k10 : b0 * N * (2 * W) ≤ b0 * N * (n * J1) :=
    mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hln hJ1)) (by positivity)
  have k11 : 0 ≤ b0 * N * (n * J1) := by positivity
  have k12 : 0 ≤ b0 * N * (n * J2) := by positivity
  have k13 : 0 ≤ b0 * N * M1 := by positivity
  have k14 : 0 ≤ b0 * N * M3 := by positivity
  have e1 : J1 * (2 * P * σ * n * N) = b0 * N * (n * J1) / 16 := by rw [← hσ]; ring
  have e2 : J2 * (2 * P * σ * n * N) = b0 * N * (n * J2) / 16 := by rw [← hσ]; ring
  have e3 : b0 / 8 * N * (M1 + M3 + W) = b0 * N * M1 / 8 + b0 * N * M3 / 8 + b0 * N * (2 * W) / 16 := by ring
  rw [e3]
  linarith

/-- `S_p` as a sum over the types. -/
theorem sum_tri_typ (R : Finset V) (f : Finset V → ℝ) :
    ∑ T ∈ tri V, f T = ∑ T ∈ (tri V).filter (fun T => typ R T = 0), f T + ∑ T ∈ (tri V).filter (fun T => typ R T = 1), f T +
      ∑ T ∈ (tri V).filter (fun T => typ R T = 2), f T + ∑ T ∈ (tri V).filter (fun T => typ R T = 3), f T := by
  have h : ∀ T ∈ tri V, typ R T ∈ range 4 := fun T hT => by
    have := typ_add R T
    rw [mem_tri.1 hT] at this
    rw [mem_range]; omega
  rw [← sum_fiberwise_of_maps_to h f]
  simp [sum_range_succ]

section Close

variable {G : KGraph 4 V} {R X : Finset V} {n p P β b0 σ : ℝ}

/-- The neighbourhoods in the odd 4-graph without `X`. -/
theorem nbhd_del_odd (hXR : X ⊆ R) {T : Finset V} (hT : T.card = 3) (hTX : Disjoint T X) :
    (del (odd 4 R) X).nbhd T = if Odd (typ R T) then (R \ X) \ T else (univ \ R) \ T := by
  have h := typ_add R T
  rw [nbhd_del _ hTX, nbhd_odd R (by omega : T.card + 1 = 4)]
  split_ifs with h1 h2
  · ext v; simp only [mem_sdiff]; tauto
  · ext v
    simp only [mem_sdiff, mem_univ, true_and]
    exact ⟨fun h => h.1, fun h => ⟨h, fun h' => h.1 (hXR h')⟩⟩
  · exfalso
    rw [Nat.odd_iff] at h1; omega

/-- Lemma `all4`, together with a lower bound for the distance when `G` has an edge that is not in the odd 4-graph. -/
theorem close_case_full (hG : G.IndepNbhds) (hXR : X ⊆ R) (hGX : ∀ e ∈ G.edges, Disjoint e X) (hn : ((Fintype.card V : ℕ) : ℝ) = n)
    (hp : 1 ≤ p) (hpP : p ≤ P) (hβ : 0 < β) (hβ1 : β ≤ 1) (hb0 : b0 = β ^ P) (hσ : P * σ * 32 = b0) (hσn : 4 ≤ σ * n)
    (hA : β * n ≤ (R \ X).card) (hB : β * n ≤ (univ \ R).card)
    (H1 : ∀ v ∈ R \ X, (miss G (univ \ R) v : ℝ) ≤ σ ^ 3 / 48 * n ^ 3) (H2 : ∀ v ∉ R, (miss G (R \ X) v : ℝ) ≤ σ ^ 3 / 48 * n ^ 3) :
    b0 / 8 * n ^ (p - 1) * dist G (del (odd 4 R) X) ≤ (del (odd 4 R) X).S p - G.S p ∧
      ((∃ e ∈ G.edges, e ∉ (del (odd 4 R) X).edges) → β / 4 * n ≤ dist G (del (odd 4 R) X)) := by
  have hP : 1 ≤ P := hp.trans hpP
  have hb0' : 0 < b0 := hb0 ▸ Real.rpow_pos_of_pos hβ P
  have hb0β : b0 ≤ β := by
    rw [hb0]
    calc β ^ P ≤ β ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hβ hβ1 hP
      _ = β := Real.rpow_one β
  have hσ0 : 0 < σ := by
    have : 0 < P * σ := by linarith
    exact pos_of_mul_pos_right this (by linarith)
  have hσβ : 32 * σ ≤ β := by
    have : σ ≤ P * σ := le_mul_of_one_le_left hσ0.le hP
    linarith
  have hn0 : 0 < n := by
    have : 0 < σ * n := by linarith
    exact pos_of_mul_pos_right this hσ0.le
  have hr : 0 ≤ p - 1 := by linarith
  set N := n ^ (p - 1) with hN
  have hN0 : 0 < N := Real.rpow_pos_of_pos hn0 _
  -- sizes
  have hdisj : Disjoint (R \ X) (univ \ R) := disjoint_left.2 fun v h h' => (mem_sdiff.1 h').2 (mem_sdiff.1 h).1
  have hmn : ((R \ X).card : ℝ) ≤ n := by rw [← hn]; exact_mod_cast card_le_univ _
  have hln : ((univ \ R).card : ℝ) ≤ n := by rw [← hn]; exact_mod_cast card_le_univ _
  set m : ℝ := ((R \ X).card : ℝ) with hm
  set l : ℝ := ((univ \ R).card : ℝ) with hl
  have h32 : 32 * (σ * n) ≤ β * n := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hσβ hn0.le
  have hm0 : 2 ≤ m := by linarith
  have hl0 : 2 ≤ l := by linarith
  have hρ : ∀ t : ℝ, β * n ≤ t → b0 * N ≤ β * t ^ (p - 1) := by
    intro t ht
    have h1 : (β * n) ^ (p - 1) ≤ t ^ (p - 1) := Real.rpow_le_rpow (by positivity) ht hr
    rw [Real.mul_rpow hβ.le hn0.le] at h1
    have h2 : b0 ≤ β * β ^ (p - 1) := by
      rw [← rpow_eq_mul hβ.le hp, hb0]
      exact Real.rpow_le_rpow_of_exponent_ge hβ hβ1 hpP
    calc b0 * N ≤ β * β ^ (p - 1) * N := mul_le_mul_of_nonneg_right h2 hN0.le
      _ = β * (β ^ (p - 1) * N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hβ.le
  -- both parts are independent
  have big : ∀ S : Finset V, β * n ≤ S.card → 4 * (σ ^ 3 / 48 * n ^ 3) < S.card.choose 3 := by
    intro S hS
    have h1 := choose_three_ge (z := S.card) (t := 4 * (σ * n)) (by linarith) (by linarith)
    refine lt_of_le_of_lt ?_ h1
    have : 0 ≤ σ ^ 3 * n ^ 3 := by positivity
    have e : (4 * (σ * n)) ^ 3 / 48 = 64 / 48 * (σ ^ 3 * n ^ 3) := by ring
    rw [e]; linarith
  have indep : ∀ S S' : Finset V, β * n ≤ S.card → (∀ v ∈ S', (miss G S v : ℝ) ≤ σ ^ 3 / 48 * n ^ 3) → ∀ e ∈ G.edges, ¬ e ⊆ S' := by
    intro S S' hS hm e he hs
    have h1 : ∑ v ∈ e, miss G S v < S.card.choose 3 := by
      have h2 : ∑ v ∈ e, (miss G S v : ℝ) ≤ 4 * (σ ^ 3 / 48 * n ^ 3) := by
        refine (sum_le_card_nsmul e _ _ fun v hv => hm v (hs hv)).trans (le_of_eq ?_)
        rw [G.card_eq e he]; norm_num
      have := lt_of_le_of_lt h2 (big S hS)
      exact_mod_cast this
    obtain ⟨T, hT, h2⟩ := exists_common G S e h1
    exact hG T (by rw [(mem_powersetCard.1 hT).2]) e he fun v hv => mem_nbhd.2 (h2 v hv)
  have noA : ∀ e ∈ G.edges, ¬ e ⊆ R \ X := indep _ _ hB H1
  have noB : ∀ e ∈ G.edges, ¬ e ⊆ univ \ R := indep _ _ hA fun v hv => H2 v (mem_sdiff.1 hv).2
  have noA' : ∀ e ∈ G.edges, typ R e ≠ 0 := by
    intro e he h
    refine noA e he fun v hv => mem_sdiff.2 ⟨?_, disjoint_left.1 (hGX e he) hv⟩
    exact sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h) hv
  have noB' : ∀ e ∈ G.edges, typ R e ≠ 4 := by
    intro e he h
    refine noB e he fun v hv => mem_sdiff.2 ⟨mem_univ _, fun hvR => ?_⟩
    have h1 := typ_add R e
    rw [G.card_eq e he, h] at h1
    have h2 : (e ∩ R).card = 0 := by omega
    rw [card_eq_zero] at h2
    exact notMem_empty v (h2 ▸ mem_inter.2 ⟨hv, hvR⟩)
  -- the missing sets
  let O := del (odd 4 R) X
  let D : KGraph 4 V := ⟨O.edges \ G.edges, fun e he => O.card_eq e (mem_sdiff.1 he).1⟩
  have hO : ∀ e, e ∈ O.edges ↔ e.card = 4 ∧ Disjoint e X ∧ (typ R e = 1 ∨ typ R e = 3) := by
    intro e
    show e ∈ (del (odd 4 R) X).edges ↔ _
    rw [mem_del, mem_odd4, Nat.odd_iff]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h4, by omega⟩
    · rintro ⟨h1, h4, h2⟩; exact ⟨⟨h1, by omega, by omega⟩, h4⟩
  have hdist : (dist G O : ℝ) = D.ne R 1 + D.ne R 3 + G.ne R 2 := by
    have h1 : dist G O = (G.edges \ O.edges).card + (O.edges \ G.edges).card := by
      unfold dist symmDiff
      exact card_union_of_disjoint (disjoint_left.2 fun e h h' => (mem_sdiff.1 h).2 (mem_sdiff.1 h').1)
    have h2 : (G.edges \ O.edges).card = G.ne R 2 := by
      unfold KGraph.ne
      congr 1
      ext e
      rw [mem_sdiff, mem_filter, hO]
      constructor
      · rintro ⟨h, h'⟩
        refine ⟨h, ?_⟩
        have h3 := typ_add R e
        have h4 := noA' e h
        have h5 := noB' e h
        have h6 := G.card_eq e h
        have h7 : ¬ (typ R e = 1 ∨ typ R e = 3) := fun h7 => h' ⟨h6, hGX e h, h7⟩
        omega
      · rintro ⟨h, h'⟩
        exact ⟨h, fun h3 => by have := h3.2.2; omega⟩
    have h3 : (O.edges \ G.edges).card = D.ne R 1 + D.ne R 3 := by
      unfold KGraph.ne
      rw [← card_union_of_disjoint (disjoint_left.2 fun e h h' => by
        have := (mem_filter.1 h).2; have := (mem_filter.1 h').2; omega), ← filter_or]
      show D.edges.card = _
      congr 1
      ext e
      rw [mem_filter]
      exact ⟨fun h => ⟨h, ((hO e).1 (mem_sdiff.1 h).1).2.2⟩, fun h => h.1⟩
    rw [h1, h2, h3]; push_cast; ring
  -- neighbourhoods of triples
  have hN' : ∀ T, T.card = 3 → (((G.nbhd T).card : ℕ) : ℝ) = (G.nbhd T ∩ R).card + (G.nbhd T \ R).card := by
    intro T _
    have := card_sdiff_add_card_inter (G.nbhd T) R
    have h : (G.nbhd T).card = (G.nbhd T ∩ R).card + (G.nbhd T \ R).card := by omega
    exact_mod_cast h
  have hDn : ∀ T, D.nbhd T = O.nbhd T \ G.nbhd T := by
    intro T; ext v; rw [mem_nbhd, mem_sdiff (s := O.nbhd T), mem_nbhd, mem_nbhd]; exact mem_sdiff
  have hGn : ∀ T, ¬ Disjoint T X → G.nbhd T = ∅ := by
    intro T hT
    refine eq_empty_of_forall_notMem fun v hv => hT ?_
    exact (disjoint_insert_left.1 (hGX _ (mem_nbhd.1 hv))).2
  have hGnX : ∀ T, ∀ v ∈ G.nbhd T, v ∉ X := fun T v hv => (disjoint_insert_left.1 (hGX _ (mem_nbhd.1 hv))).1
  have hGT : ∀ T, T.card = 3 → ∀ v ∈ G.nbhd T, v ∉ T := fun T hT v hv => card_eq_of_mem_nbhd G hT hv
  -- odd types
  have oddT : ∀ T, T.card = 3 → Disjoint T X → Odd (typ R T) →
      (O.nbhd T).card = (D.nbhd T ∩ R).card + (G.nbhd T ∩ R).card ∧ ((O.nbhd T).card : ℝ) = m - (T ∩ R).card := by
    intro T hT hTX hodd
    have h1 : O.nbhd T = (R \ X) \ T := by rw [nbhd_del_odd hXR hT hTX, ite_eq_left hodd]
    have h2 : D.nbhd T ∩ R = O.nbhd T \ (G.nbhd T ∩ R) := by
      rw [hDn, h1]; ext v; simp only [mem_inter, mem_sdiff]; tauto
    have h3 : G.nbhd T ∩ R ⊆ O.nbhd T := by
      rw [h1]; intro v hv
      obtain ⟨h4, h5⟩ := mem_inter.1 hv
      exact mem_sdiff.2 ⟨mem_sdiff.2 ⟨h5, hGnX T v h4⟩, hGT T hT v h4⟩
    refine ⟨?_, ?_⟩
    · rw [h2]; exact (card_sdiff_add_card_eq_card h3).symm
    · rw [h1]
      have h4 : T ∩ (R \ X) = T ∩ R := by
        ext v; simp only [mem_inter, mem_sdiff]
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, disjoint_left.1 hTX h.1⟩⟩
      have h5 := card_sdiff_add_card_inter (R \ X) T
      rw [inter_comm, h4] at h5
      rw [hm, ← h5]; push_cast; ring
  have evenT : ∀ T, T.card = 3 → Disjoint T X → ¬ Odd (typ R T) →
      (O.nbhd T).card = (D.nbhd T \ R).card + (G.nbhd T \ R).card ∧ ((O.nbhd T).card : ℝ) = l - typ R T := by
    intro T hT hTX hodd
    have h1 : O.nbhd T = (univ \ R) \ T := by rw [nbhd_del_odd hXR hT hTX, ite_eq_right hodd]
    have h2 : D.nbhd T \ R = O.nbhd T \ (G.nbhd T \ R) := by
      rw [hDn, h1]; ext v; simp only [mem_sdiff, mem_univ]; tauto
    have h3 : G.nbhd T \ R ⊆ O.nbhd T := by
      rw [h1]; intro v hv
      obtain ⟨h4, h5⟩ := mem_sdiff.1 hv
      exact mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, h5⟩, hGT T hT v h4⟩
    refine ⟨?_, ?_⟩
    · rw [h2]; exact (card_sdiff_add_card_eq_card h3).symm
    · rw [h1]
      have h4 : (univ \ R) ∩ T = T \ R := by
        ext v; simp only [mem_inter, mem_sdiff, mem_univ, true_and]; tauto
      have h5 := card_sdiff_add_card_inter (univ \ R) T
      rw [h4] at h5
      rw [hl, ← h5]; unfold typ; push_cast; ring
  -- bad triples
  have small : ∀ S : Finset V, ∀ z T, T.card = 3 → z ∈ G.nbhd T → ∀ Z ⊆ G.nbhd T, Z ⊆ S → (miss G S z : ℝ) ≤ σ ^ 3 / 48 * n ^ 3 →
      (Z.card : ℝ) ≤ σ * n := by
    intro S z T hT hz Z hZ hZS hm
    by_contra hc
    push Not at hc
    have h1 := choose_three_ge hσn hc
    have h2 : (Z.card.choose 3 : ℝ) ≤ miss G S z := by exact_mod_cast few hG hT hz hZ hZS
    have e : (σ * n) ^ 3 / 48 = σ ^ 3 / 48 * n ^ 3 := by ring
    linarith
  have bad1 : ∀ T, T.card = 3 → (G.nbhd T \ R).Nonempty → ((G.nbhd T ∩ R).card : ℝ) ≤ σ * n := by
    rintro T hT ⟨z, hz⟩
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hz
    exact small (R \ X) z T hT h1 _ inter_subset_left (fun v hv => mem_sdiff.2 ⟨(mem_inter.1 hv).2, hGnX T v (mem_inter.1 hv).1⟩) (H2 z h2)
  have bad2 : ∀ T, T.card = 3 → (G.nbhd T ∩ R).Nonempty → ((G.nbhd T \ R).card : ℝ) ≤ σ * n := by
    rintro T hT ⟨z, hz⟩
    obtain ⟨h1, h2⟩ := mem_inter.1 hz
    exact small (univ \ R) z T hT h1 _ sdiff_subset (fun v hv => mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hv).2⟩)
      (H1 z (mem_sdiff.2 ⟨h2, hGnX T z h1⟩))
  have dBl : ∀ T, ((G.nbhd T \ R).card : ℝ) ≤ l := fun T => by
    rw [hl]; exact_mod_cast card_le_card (sdiff_subset_sdiff (subset_univ _) (le_refl R))
  have dAm : ∀ T, ((G.nbhd T ∩ R).card : ℝ) ≤ m := fun T => by
    rw [hm]; exact_mod_cast card_le_card fun v hv => mem_sdiff.2 ⟨(mem_inter.1 hv).2, hGnX T v (mem_inter.1 hv).1⟩
  have dn : ∀ T, ((G.nbhd T ∩ R).card : ℝ) + (G.nbhd T \ R).card ≤ n := fun T => by
    have h1 := card_sdiff_add_card_inter (G.nbhd T) R
    have h2 := card_le_univ (G.nbhd T)
    rw [← hn]; exact_mod_cast (by omega : (G.nbhd T ∩ R).card + (G.nbhd T \ R).card ≤ Fintype.card V)
  -- the contributions of the triples
  set ρA := m ^ (p - 1) with hρA
  set ρB := l ^ (p - 1) with hρB
  have hp0 : p ≠ 0 := by linarith
  have void : ∀ T, ¬ Disjoint T X → G.nbhd T = ∅ ∧ O.nbhd T = ∅ ∧ D.nbhd T = ∅ := by
    intro T hT
    have h1 : O.nbhd T = ∅ := nbhd_del_empty _ hT
    exact ⟨hGn T hT, h1, by rw [hDn, h1, empty_sdiff]⟩
  have t0 : ∀ T, T.card = 3 → typ R T = 0 →
      ρB * (D.nbhd T \ R).card ≤ ((O.nbhd T).card : ℝ) ^ p - ((G.nbhd T).card : ℝ) ^ p := by
    intro T hT ht
    by_cases hTX : Disjoint T X
    · obtain ⟨h1, h2⟩ := evenT T hT hTX (by rw [ht]; decide)
      have h3 : G.nbhd T ∩ R = ∅ := by
        refine eq_empty_of_forall_notMem fun v hv => ?_
        obtain ⟨h4, h5⟩ := mem_inter.1 hv
        exact noA' _ (mem_nbhd.1 h4) (by rw [typ_insert_mem h5, ht])
      have h4 := hN' T hT
      rw [h3, card_empty, Nat.cast_zero, zero_add] at h4
      rw [ht, Nat.cast_zero, sub_zero] at h2
      have h5 : ((D.nbhd T \ R).card : ℝ) = l - (G.nbhd T \ R).card := by
        rw [← h2, h1]; push_cast; ring
      rw [h2, h4, h5]
      exact rpow_sub_ge (Nat.cast_nonneg _) (dBl T) hp
    · obtain ⟨h1, h2, h3⟩ := void T hTX
      rw [h1, h2, h3]; simp
  have t3 : ∀ T, T.card = 3 → typ R T = 3 →
      ρA * (D.nbhd T ∩ R).card ≤ ((O.nbhd T).card : ℝ) ^ p - ((G.nbhd T).card : ℝ) ^ p := by
    intro T hT ht
    by_cases hTX : Disjoint T X
    · obtain ⟨h1, h2⟩ := oddT T hT hTX (by rw [ht]; decide)
      have h3 : G.nbhd T \ R = ∅ := by
        refine eq_empty_of_forall_notMem fun v hv => ?_
        obtain ⟨h4, h5⟩ := mem_sdiff.1 hv
        exact noB' _ (mem_nbhd.1 h4) (by rw [typ_insert_notMem h5 (hGT T hT v h4), ht])
      have h4 := hN' T hT
      rw [h3, card_empty, Nat.cast_zero, add_zero] at h4
      have h6 := typ_add R T
      have h7 : (T ∩ R).card = 0 := by omega
      rw [h7, Nat.cast_zero, sub_zero] at h2
      have h5 : ((D.nbhd T ∩ R).card : ℝ) = m - (G.nbhd T ∩ R).card := by
        rw [← h2, h1]; push_cast; ring
      rw [h2, h4, h5]
      exact rpow_sub_ge (Nat.cast_nonneg _) (dAm T) hp
    · obtain ⟨h1, h2, h3⟩ := void T hTX
      rw [h1, h2, h3]; simp
  have t1 : ∀ T, T.card = 3 → typ R T = 1 →
      (if (G.nbhd T \ R).Nonempty then m * ρA - 2 * P * σ * n * N else 0) - ρB * (G.nbhd T \ R).card ≤
        ((O.nbhd T).card : ℝ) ^ p - ((G.nbhd T).card : ℝ) ^ p := by
    intro T hT ht
    by_cases hTX : Disjoint T X
    · obtain ⟨h1, h2⟩ := oddT T hT hTX (by rw [ht]; decide)
      have h4 := hN' T hT
      split_ifs with hb
      · have h6 := typ_add R T
        have h7 : (T ∩ R).card = 2 := by omega
        rw [h7, Nat.cast_ofNat] at h2
        rw [h2, h4]
        have := bad_ineq (l := l) hp hpP hn0 (Nat.cast_nonneg _) (bad1 T hT hb) (Nat.cast_nonneg _) (dBl T) (dn T) hm0 hmn (by linarith)
        linarith
      · rw [not_nonempty_iff_eq_empty] at hb
        rw [hb, card_empty, Nat.cast_zero, add_zero] at h4
        rw [hb, h4, card_empty, Nat.cast_zero, mul_zero, sub_zero]
        have h5 : ((G.nbhd T ∩ R).card : ℝ) ≤ (O.nbhd T).card := by exact_mod_cast h1 ▸ Nat.le_add_left _ _
        exact sub_nonneg.2 (Real.rpow_le_rpow (Nat.cast_nonneg _) h5 (by linarith))
    · obtain ⟨h1, h2, h3⟩ := void T hTX
      rw [h1, h2]; simp
  have t2 : ∀ T, T.card = 3 → typ R T = 2 →
      (if (G.nbhd T ∩ R).Nonempty then l * ρB - 2 * P * σ * n * N else 0) - ρA * (G.nbhd T ∩ R).card ≤
        ((O.nbhd T).card : ℝ) ^ p - ((G.nbhd T).card : ℝ) ^ p := by
    intro T hT ht
    by_cases hTX : Disjoint T X
    · obtain ⟨h1, h2⟩ := evenT T hT hTX (by rw [ht]; decide)
      have h4 := hN' T hT
      split_ifs with hb
      · rw [ht, Nat.cast_ofNat] at h2
        rw [h2, h4, add_comm ((G.nbhd T ∩ R).card : ℝ)]
        have := bad_ineq (l := m) hp hpP hn0 (Nat.cast_nonneg _) (bad2 T hT hb) (Nat.cast_nonneg _) (dAm T)
          (by rw [add_comm]; exact dn T) hl0 hln (by linarith)
        linarith
      · rw [not_nonempty_iff_eq_empty] at hb
        rw [hb, card_empty, Nat.cast_zero, zero_add] at h4
        rw [hb, h4, card_empty, Nat.cast_zero, mul_zero, sub_zero]
        have h5 : ((G.nbhd T \ R).card : ℝ) ≤ (O.nbhd T).card := by exact_mod_cast h1 ▸ Nat.le_add_left _ _
        exact sub_nonneg.2 (Real.rpow_le_rpow (Nat.cast_nonneg _) h5 (by linarith))
    · obtain ⟨h1, h2, h3⟩ := void T hTX
      rw [h1, h2]; simp
  -- double counting
  have cA : ∀ (H : KGraph 4 V) (j : ℕ), j ≤ 4 →
      ∑ T ∈ (tri V).filter (fun T => typ R T = j), ((H.nbhd T ∩ R).card : ℝ) = (4 - j) * H.ne R j := by
    intro H j hj
    have h := sum_codeg_A H (by norm_num) R j
    have h' : ∑ T ∈ (tri V).filter (fun T => typ R T = j), (H.nbhd T ∩ R).card = (4 - j) * H.ne R j := h
    have h2 := congrArg (Nat.cast : ℕ → ℝ) h'
    push_cast [hj] at h2
    exact h2
  have cB : ∀ (H : KGraph 4 V) (j : ℕ),
      ∑ T ∈ (tri V).filter (fun T => typ R T = j), ((H.nbhd T \ R).card : ℝ) = (j + 1) * H.ne R (j + 1) := by
    intro H j
    have h' : ∑ T ∈ (tri V).filter (fun T => typ R T = j), (H.nbhd T \ R).card = (j + 1) * H.ne R (j + 1) :=
      sum_codeg_B H (by norm_num) R j
    exact_mod_cast h'
  have mt : ∀ {T : Finset V} {j : ℕ}, T ∈ (tri V).filter (fun T => typ R T = j) → T.card = 3 ∧ typ R T = j := fun hT =>
    ⟨mem_tri.1 (mem_filter.1 hT).1, (mem_filter.1 hT).2⟩
  set J1 := (((tri V).filter fun T => typ R T = 1).filter fun T => (G.nbhd T \ R).Nonempty).card with hJ1
  set J2 := (((tri V).filter fun T => typ R T = 2).filter fun T => (G.nbhd T ∩ R).Nonempty).card with hJ2
  have w1 : 2 * (G.ne R 2 : ℝ) ≤ l * J1 := by
    have h1 := cB G 1
    have h2 : ∑ T ∈ (tri V).filter (fun T => typ R T = 1), ((G.nbhd T \ R).card : ℝ) ≤
        ∑ T ∈ (tri V).filter (fun T => typ R T = 1), if (G.nbhd T \ R).Nonempty then l else 0 := by
      refine sum_le_sum fun T _ => ?_
      split_ifs with h
      · exact dBl T
      · rw [not_nonempty_iff_eq_empty.1 h]; simp
    rw [← sum_filter, sum_const, nsmul_eq_mul, h1] at h2
    push_cast at h2
    linarith
  have w2 : 2 * (G.ne R 2 : ℝ) ≤ m * J2 := by
    have h1 := cA G 2 (by norm_num)
    have h2 : ∑ T ∈ (tri V).filter (fun T => typ R T = 2), ((G.nbhd T ∩ R).card : ℝ) ≤
        ∑ T ∈ (tri V).filter (fun T => typ R T = 2), if (G.nbhd T ∩ R).Nonempty then m else 0 := by
      refine sum_le_sum fun T _ => ?_
      split_ifs with h
      · exact dAm T
      · rw [not_nonempty_iff_eq_empty.1 h]; simp
    rw [← sum_filter, sum_const, nsmul_eq_mul, h1] at h2
    push_cast at h2
    linarith
  have w3 : (m - 2 - σ * n) * J1 ≤ 3 * D.ne R 1 := by
    have h1 := cA D 1 (by norm_num)
    have h2 : ∑ T ∈ (tri V).filter (fun T => typ R T = 1), (if (G.nbhd T \ R).Nonempty then (m - 2 - σ * n) else 0) ≤
        ∑ T ∈ (tri V).filter (fun T => typ R T = 1), ((D.nbhd T ∩ R).card : ℝ) := by
      refine sum_le_sum fun T hT => ?_
      obtain ⟨hT, ht⟩ := mt hT
      split_ifs with h
      · have hTX : Disjoint T X := by
          by_contra hc
          rw [hGn T hc, empty_sdiff] at h
          exact not_nonempty_empty h
        obtain ⟨h3, h4⟩ := oddT T hT hTX (by rw [ht]; decide)
        have h6 := typ_add R T
        have h7 : (T ∩ R).card = 2 := by omega
        rw [h7, h3] at h4
        push_cast at h4
        have := bad1 T hT h
        linarith
      · exact Nat.cast_nonneg _
    rw [← sum_filter, sum_const, nsmul_eq_mul, h1] at h2
    push_cast at h2
    linarith
  have w4 : (l - 2 - σ * n) * J2 ≤ 3 * D.ne R 3 := by
    have h1 := cB D 2
    have h2 : ∑ T ∈ (tri V).filter (fun T => typ R T = 2), (if (G.nbhd T ∩ R).Nonempty then (l - 2 - σ * n) else 0) ≤
        ∑ T ∈ (tri V).filter (fun T => typ R T = 2), ((D.nbhd T \ R).card : ℝ) := by
      refine sum_le_sum fun T hT => ?_
      obtain ⟨hT, ht⟩ := mt hT
      split_ifs with h
      · have hTX : Disjoint T X := by
          by_contra hc
          rw [hGn T hc, empty_inter] at h
          exact not_nonempty_empty h
        obtain ⟨h3, h4⟩ := evenT T hT hTX (by rw [ht]; decide)
        rw [ht, h3] at h4
        push_cast at h4
        have := bad2 T hT h
        linarith
      · exact Nat.cast_nonneg _
    rw [← sum_filter, sum_const, nsmul_eq_mul, h1] at h2
    push_cast at h2
    linarith
  -- the sum
  have hsum : ρB * D.ne R 1 + ρA * D.ne R 3 - (ρA + ρB) * (2 * G.ne R 2) + J1 * (m * ρA - 2 * P * σ * n * N) +
      J2 * (l * ρB - 2 * P * σ * n * N) ≤ O.S p - G.S p := by
    have h1 : O.S p - G.S p = ∑ T ∈ tri V, (((O.nbhd T).card : ℝ) ^ p - ((G.nbhd T).card : ℝ) ^ p) := by
      rw [sum_sub_distrib]; rfl
    rw [h1, sum_tri_typ R]
    have g0 := sum_le_sum fun T (hT : T ∈ (tri V).filter (fun T => typ R T = 0)) => t0 T (mt hT).1 (mt hT).2
    have g1 := sum_le_sum fun T (hT : T ∈ (tri V).filter (fun T => typ R T = 1)) => t1 T (mt hT).1 (mt hT).2
    have g2 := sum_le_sum fun T (hT : T ∈ (tri V).filter (fun T => typ R T = 2)) => t2 T (mt hT).1 (mt hT).2
    have g3 := sum_le_sum fun T (hT : T ∈ (tri V).filter (fun T => typ R T = 3)) => t3 T (mt hT).1 (mt hT).2
    rw [← mul_sum, cB D 0] at g0
    rw [← mul_sum, cA D 3 (by norm_num)] at g3
    rw [sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_sum, cB G 1] at g1
    rw [sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_sum, cA G 2 (by norm_num)] at g2
    push_cast at g0 g1 g2 g3
    norm_num at g0 g1 g2 g3
    rw [← hJ1] at g1
    rw [← hJ2] at g2
    simp only [sum_sub_distrib]
    linarith
  have hAB : 0 ≤ (m - l) * (ρA - ρB) := by
    rcases le_total l m with h | h
    · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (Real.rpow_le_rpow (by linarith) h hr))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 (Real.rpow_le_rpow (by linarith) h hr))
  have hfin := count_arith (W := G.ne R 2) (M1 := D.ne R 1) (M3 := D.ne R 3) (J1 := J1) (J2 := J2) hn0 hN0 hβ hln hA hB hb0'
    (hρ m hA) (hρ l hB) hAB hσ (by linarith) (by linarith) hβ1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) w1 w2 w3 w4
  have e : (dist G (del (odd 4 R) X) : ℝ) = D.ne R 1 + D.ne R 3 + G.ne R 2 := hdist
  rw [e]
  refine ⟨hfin.trans hsum, ?_⟩
  -- an edge with two vertices in each part gives a bad triple, and a bad triple gives many missing sets
  rintro ⟨e, he, he'⟩
  have a1 : typ R e = 2 := by
    have b1 := typ_add R e
    have b2 := noA' e he
    have b3 := noB' e he
    have b4 := G.card_eq e he
    have b5 : ¬ (typ R e = 1 ∨ typ R e = 3) := fun b5 => he' ((hO e).2 ⟨b4, hGX e he, b5⟩)
    omega
  have a2 : 1 ≤ G.ne R 2 := card_pos.2 ⟨e, mem_filter.2 ⟨he, a1⟩⟩
  have a3 : 1 ≤ J1 := by
    rcases Nat.eq_zero_or_pos J1 with h | h
    · rw [h, Nat.cast_zero, mul_zero] at w1
      have : (1 : ℝ) ≤ G.ne R 2 := by exact_mod_cast a2
      linarith
    · exact h
  have a4 : (1 : ℝ) ≤ J1 := by exact_mod_cast a3
  have a5 : m - 2 - σ * n ≤ (m - 2 - σ * n) * J1 := le_mul_of_one_le_right (by linarith) a4
  have a6 : (0 : ℝ) ≤ D.ne R 3 := Nat.cast_nonneg _
  have a7 : (0 : ℝ) ≤ G.ne R 2 := Nat.cast_nonneg _
  linarith

/-- Lemma `all4`. -/
theorem close_case (hG : G.IndepNbhds) (hXR : X ⊆ R) (hGX : ∀ e ∈ G.edges, Disjoint e X) (hn : ((Fintype.card V : ℕ) : ℝ) = n)
    (hp : 1 ≤ p) (hpP : p ≤ P) (hβ : 0 < β) (hβ1 : β ≤ 1) (hb0 : b0 = β ^ P) (hσ : P * σ * 32 = b0) (hσn : 4 ≤ σ * n)
    (hA : β * n ≤ (R \ X).card) (hB : β * n ≤ (univ \ R).card)
    (H1 : ∀ v ∈ R \ X, (miss G (univ \ R) v : ℝ) ≤ σ ^ 3 / 48 * n ^ 3) (H2 : ∀ v ∉ R, (miss G (R \ X) v : ℝ) ≤ σ ^ 3 / 48 * n ^ 3) :
    b0 / 8 * n ^ (p - 1) * dist G (del (odd 4 R) X) ≤ (del (odd 4 R) X).S p - G.S p :=
  (close_case_full hG hXR hGX hn hp hpP hβ hβ1 hb0 hσ hσn hA hB H1 H2).1

end Close

end Powers.Local
