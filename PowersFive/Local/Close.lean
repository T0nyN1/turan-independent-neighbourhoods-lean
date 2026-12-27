import PowersFive.Local.Quad
import PowersFive.Local.CloseArith

/-!
# Local comparison for 5-graphs: all links are close to the prescribed ones

`X` is a set of isolated vertices; the parts are `A = R \ X` and `B = (V \ R) \ X`. Only the 4-sets of type 1 are used for the links of the vertices of `A`
and those of type 0 for the links of the vertices of `B`.
-/

namespace PowersFive.Local

open Finset Powers
open Powers.Local (rpow_eq_mul typ_add typ_insert_mem typ_insert_notMem choose_three_ge)

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Double counting of the pairs `(T, v)` with `T` in a family of 4-sets of type 1: every edge is counted at most three times, or all its four
4-subsets of type 1 belong to the family. -/
theorem sum_bad_le (D : KGraph 5 V) (R : Finset V) (Bad : Finset (Finset V)) (hBad : ∀ T ∈ Bad, T.card = 4 ∧ typ R T = 1) :
    ∑ T ∈ Bad, ((D.nbhd T ∩ R).card : ℝ) ≤ 3 * D.ne R 1 +
      ((D.edges.filter fun e => typ R e = 1 ∧ ∀ v ∈ e ∩ R, e.erase v ∈ Bad).card : ℝ) := by
  have h := sum_nbhd D (by norm_num) fun T v => if T ∈ Bad ∧ v ∈ R then (1 : ℝ) else 0
  have h1 : ∑ T ∈ (univ : Finset V).powersetCard (5 - 1), ∑ v ∈ D.nbhd T, (if T ∈ Bad ∧ v ∈ R then (1 : ℝ) else 0) =
      ∑ T ∈ Bad, ((D.nbhd T ∩ R).card : ℝ) := by
    have h2 : ∀ T ∈ (univ : Finset V).powersetCard (5 - 1), ∑ v ∈ D.nbhd T, (if T ∈ Bad ∧ v ∈ R then (1 : ℝ) else 0) =
        if T ∈ Bad then ((D.nbhd T ∩ R).card : ℝ) else 0 := by
      intro T _
      split_ifs with h3
      · simp only [h3, true_and]
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter]
      · simp [h3]
    rw [sum_congr rfl h2, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext T
    rw [mem_filter, mem_powersetCard]
    exact ⟨fun h => h.2, fun h => ⟨⟨subset_univ _, (hBad T h).1⟩, h⟩⟩
  rw [h1] at h
  rw [h]
  have h2 : ∀ e ∈ D.edges, ∑ v ∈ e, (if e.erase v ∈ Bad ∧ v ∈ R then (1 : ℝ) else 0) ≤
      3 * (if typ R e = 1 then 1 else 0) + if typ R e = 1 ∧ ∀ v ∈ e ∩ R, e.erase v ∈ Bad then 1 else 0 := by
    intro e he
    have e1 : ∑ v ∈ e, (if e.erase v ∈ Bad ∧ v ∈ R then (1 : ℝ) else 0) = ((e ∩ R).filter fun v => e.erase v ∈ Bad).card := by
      rw [sum_boole]
      congr 2
      ext v; simp only [mem_filter, mem_inter]; tauto
    rw [e1]
    by_cases ht : typ R e = 1
    · have e2 := typ_add R e
      rw [D.card_eq e he, ht] at e2
      rw [ite_eq_left ht, mul_one]
      by_cases ha : ∀ v ∈ e ∩ R, e.erase v ∈ Bad
      · rw [ite_eq_left ⟨ht, ha⟩]
        have := card_le_card (filter_subset (fun v => e.erase v ∈ Bad) (e ∩ R))
        have : ((e ∩ R).filter fun v => e.erase v ∈ Bad).card ≤ 4 := by omega
        have : (((e ∩ R).filter fun v => e.erase v ∈ Bad).card : ℝ) ≤ 4 := by exact_mod_cast this
        linarith
      · rw [ite_eq_right fun h => ha h.2]
        push Not at ha
        obtain ⟨v, hv, hv'⟩ := ha
        have := card_lt_card (filter_ssubset.2 ⟨v, hv, hv'⟩ : (e ∩ R).filter (fun v => e.erase v ∈ Bad) ⊂ e ∩ R)
        have : ((e ∩ R).filter fun v => e.erase v ∈ Bad).card ≤ 3 := by omega
        have : (((e ∩ R).filter fun v => e.erase v ∈ Bad).card : ℝ) ≤ 3 := by exact_mod_cast this
        linarith
    · rw [ite_eq_right ht, ite_eq_right fun h => ht h.1]
      have : (e ∩ R).filter (fun v => e.erase v ∈ Bad) = ∅ := by
        refine filter_eq_empty_iff.2 fun v hv hv' => ht ?_
        obtain ⟨h3, h4⟩ := mem_inter.1 hv
        have h5 := typ_insert_mem (T := e.erase v) h4
        rw [insert_erase h3, (hBad _ hv').2] at h5
        exact h5
      rw [this]; simp
  refine (sum_le_sum h2).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, sum_boole, sum_boole]
  rfl

variable {G : KGraph 5 V} {R X : Finset V} {n p P β b0 σ : ℝ}

set_option maxHeartbeats 1000000 in
/-- The gain is linear in the distance if all links are close to the prescribed ones; a wrong edge gives a large distance. -/
theorem close_case_full (hG : G.IndepNbhds) (hGX : ∀ e ∈ G.edges, Disjoint e X) (hn : ((Fintype.card V : ℕ) : ℝ) = n)
    (hp : 1 ≤ p) (hpP : p ≤ P) (hσ : 0 < σ) (hσb : 400 * P * σ ≤ b0) (hb1 : b0 ≤ 1) (hσβ : 20 * σ ≤ β) (hσn : 1000 ≤ σ * n)
    (hA : n ≤ 2 * (R \ X).card) (hB : β * n ≤ ((univ \ R) \ X).card) (hlm : 100 * (((univ \ R) \ X).card : ℝ) ≤ 51 * (R \ X).card)
    (hs : 5 * (((univ \ R) \ X).card : ℝ) ≤ 2 * (R \ X).card ∨ p ≤ 2) (hbB : b0 * n ^ (p - 1) ≤ (((univ \ R) \ X).card : ℝ) ^ (p - 1))
    (H1 : ∀ v ∈ R \ X, (mis G R X 1 v : ℝ) ≤ σ ^ 4 / 384 * n ^ 4) (H2 : ∀ v ∈ (univ \ R) \ X, (mis G R X 0 v : ℝ) ≤ σ ^ 4 / 384 * n ^ 4) :
    b0 / 50 * n ^ (p - 1) * dist G (del (odd 5 R) X) ≤ (del (odd 5 R) X).S p - G.S p ∧
      ((∃ e ∈ G.edges, e ∉ (del (odd 5 R) X).edges) → n / 8 ≤ dist G (del (odd 5 R) X)) := by
  have hP : 1 ≤ P := hp.trans hpP
  have hn0 : 0 < n := by
    have : 0 < σ * n := by linarith
    exact pos_of_mul_pos_right this hσ.le
  have hr : 0 ≤ p - 1 := by linarith
  have hσ1 : 400 * σ ≤ 1 := by
    have : σ ≤ P * σ := le_mul_of_one_le_left hσ.le hP
    linarith
  set N := n ^ (p - 1) with hN
  have hN0 : 0 < N := Real.rpow_pos_of_pos hn0 _
  have hmn : ((R \ X).card : ℝ) ≤ n := by rw [← hn]; exact_mod_cast card_le_univ _
  have hln : (((univ \ R) \ X).card : ℝ) ≤ n := by rw [← hn]; exact_mod_cast card_le_univ _
  set m : ℝ := ((R \ X).card : ℝ) with hm
  set l : ℝ := (((univ \ R) \ X).card : ℝ) with hl
  have hσnn : 400 * (σ * n) ≤ n := by
    have := mul_le_mul_of_nonneg_right hσ1 hn0.le
    linarith
  have hl20 : 20 * (σ * n) ≤ l := by
    have := mul_le_mul_of_nonneg_right hσβ hn0.le
    linarith
  have hn3 : 0 < n ^ 3 := by positivity
  have hn4 : 0 < n ^ 4 := by positivity
  -- both parts are independent
  have indep : ∀ j : ℕ, (5 * (σ ^ 4 / 384 * n ^ 4) + 5 * n ^ 3 < (((quad V).filter fun T => typ R T = j ∧ Disjoint T X).card : ℝ)) →
      ∀ S' : Finset V, (∀ v ∈ S', (mis G R X j v : ℝ) ≤ σ ^ 4 / 384 * n ^ 4) → ∀ e ∈ G.edges, ¬ e ⊆ S' := by
    intro j hj S' hS e he hs
    have h1 : ∑ v ∈ e, mis G R X j v + 5 * Fintype.card V ^ 3 < ((quad V).filter fun T => typ R T = j ∧ Disjoint T X).card := by
      have h2 : ∑ v ∈ e, (mis G R X j v : ℝ) ≤ 5 * (σ ^ 4 / 384 * n ^ 4) := by
        refine (sum_le_card_nsmul e _ _ fun v hv => hS v (hs hv)).trans (le_of_eq ?_)
        rw [G.card_eq e he]; norm_num
      have h3 := lt_of_le_of_lt (add_le_add_left h2 (5 * n ^ 3)) hj
      rw [← hn] at h3
      exact_mod_cast h3
    obtain ⟨T, hT, h2⟩ := exists_common G R X e (G.card_eq e he) j h1
    exact hG T (by rw [mem_quad.1 hT]) e he fun v hv => mem_nbhd.2 (h2 v hv)
  have hσ4 : σ ^ 4 ≤ 1 / 64000000 * σ := by
    have h1 : σ ^ 3 ≤ (1 / 400) ^ 3 := pow_le_pow_left₀ hσ.le (by linarith) 3
    have h2 := mul_le_mul_of_nonneg_right h1 hσ.le
    have e : σ ^ 4 = σ ^ 3 * σ := by ring
    rw [e]; linarith
  have big1 : 5 * (σ ^ 4 / 384 * n ^ 4) + 5 * n ^ 3 < (((quad V).filter fun T => typ R T = 1 ∧ Disjoint T X).card : ℝ) := by
    rw [card_typ_sub R X 1 3 rfl, Nat.choose_one_right]
    push_cast
    rw [← hl]
    have h1 := choose_three_ge (z := (R \ X).card) (t := 2 / 5 * n) (by linarith) (by rw [← hm]; linarith)
    have h2 : 20 * (σ * n) * ((2 / 5 * n) ^ 3 / 48) ≤ l * ((R \ X).card.choose 3 : ℝ) := mul_le_mul hl20 h1.le (by positivity) (by linarith)
    refine lt_of_lt_of_le ?_ h2
    have e : 20 * (σ * n) * ((2 / 5 * n) ^ 3 / 48) = 2 / 75 * (σ * n ^ 4) := by ring
    have h3 := mul_le_mul_of_nonneg_right hσ4 hn4.le
    have h4 := mul_le_mul_of_nonneg_right hσn hn3.le
    have e2 : σ * n * n ^ 3 = σ * n ^ 4 := by ring
    rw [e2] at h4
    rw [e]
    have : 0 < σ * n ^ 4 := by positivity
    linarith
  have big0 : 5 * (σ ^ 4 / 384 * n ^ 4) + 5 * n ^ 3 < (((quad V).filter fun T => typ R T = 0 ∧ Disjoint T X).card : ℝ) := by
    rw [card_typ_sub R X 0 4 rfl, Nat.choose_zero_right, one_mul]
    have h1 := choose_four_ge (z := (R \ X).card) (t := 2 / 5 * n) (by linarith) (by rw [← hm]; linarith)
    refine lt_trans ?_ h1
    have e : (2 / 5 * n) ^ 4 / 384 = 1 / 15000 * n ^ 4 := by ring
    have h3 := mul_le_mul_of_nonneg_right hσ4 hn4.le
    have h4 := mul_le_mul_of_nonneg_right (show 400000 ≤ n by linarith) hn3.le
    have e2 : n * n ^ 3 = n ^ 4 := by ring
    rw [e2] at h4
    have h5 := mul_le_mul_of_nonneg_right hσ1 hn4.le
    rw [e]
    linarith
  have noA : ∀ e ∈ G.edges, ¬ e ⊆ R \ X := indep 1 big1 _ H1
  have noB : ∀ e ∈ G.edges, ¬ e ⊆ (univ \ R) \ X := indep 0 big0 _ H2
  have noA' : ∀ e ∈ G.edges, typ R e ≠ 0 := by
    intro e he h
    refine noA e he fun v hv => mem_sdiff.2 ⟨?_, disjoint_left.1 (hGX e he) hv⟩
    exact sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h) hv
  have noB' : ∀ e ∈ G.edges, typ R e ≠ 5 := by
    intro e he h
    refine noB e he fun v hv => mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, fun hvR => ?_⟩, disjoint_left.1 (hGX e he) hv⟩
    have h1 := typ_add R e
    rw [G.card_eq e he, h] at h1
    have h2 : (e ∩ R).card = 0 := by omega
    rw [card_eq_zero] at h2
    exact notMem_empty v (h2 ▸ mem_inter.2 ⟨hv, hvR⟩)
  -- the missing sets
  let O := del (odd 5 R) X
  let D : KGraph 5 V := lost O G
  have hO : ∀ e, e ∈ O.edges ↔ e.card = 5 ∧ Disjoint e X ∧ (typ R e = 1 ∨ typ R e = 3) := by
    intro e
    show e ∈ (del (odd 5 R) X).edges ↔ _
    rw [mem_del, mem_odd5, Nat.odd_iff]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h4, by omega⟩
    · rintro ⟨h1, h4, h2⟩; exact ⟨⟨h1, by omega, by omega⟩, h4⟩
  have hdist : (dist G O : ℝ) = D.ne R 1 + D.ne R 3 + (G.ne R 2 + G.ne R 4) := by
    have h1 : dist G O = (G.edges \ O.edges).card + (O.edges \ G.edges).card := by
      unfold Powers.dist symmDiff
      exact card_union_of_disjoint (disjoint_left.2 fun e h h' => (mem_sdiff.1 h).2 (mem_sdiff.1 h').1)
    have h2 : (G.edges \ O.edges).card = G.ne R 2 + G.ne R 4 := by
      unfold KGraph.ne
      rw [← card_union_of_disjoint (disjoint_left.2 fun e h h' => by
        have := (mem_filter.1 h).2; have := (mem_filter.1 h').2; omega), ← filter_or]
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
  -- neighbourhoods of 4-sets
  have hN' : ∀ T, (((G.nbhd T).card : ℕ) : ℝ) = (G.nbhd T ∩ R).card + (G.nbhd T \ R).card := by
    intro T
    have := card_sdiff_add_card_inter (G.nbhd T) R
    have h : (G.nbhd T).card = (G.nbhd T ∩ R).card + (G.nbhd T \ R).card := by omega
    exact_mod_cast h
  have hDn : ∀ T, D.nbhd T = O.nbhd T \ G.nbhd T := fun T => nbhd_lost O G T
  have hGn : ∀ T, ¬ Disjoint T X → G.nbhd T = ∅ := by
    intro T hT
    refine eq_empty_of_forall_notMem fun v hv => hT ?_
    exact (disjoint_insert_left.1 (hGX _ (mem_nbhd.1 hv))).2
  have hGnX : ∀ T, ∀ v ∈ G.nbhd T, v ∉ X := fun T v hv => (disjoint_insert_left.1 (hGX _ (mem_nbhd.1 hv))).1
  have hGT : ∀ T, T.card = 4 → ∀ v ∈ G.nbhd T, v ∉ T := fun T hT v hv => notMem_of_nbhd G hT hv
  have hinA : ∀ T, G.nbhd T ∩ R ⊆ R \ X := fun T v hv => mem_sdiff.2 ⟨(mem_inter.1 hv).2, hGnX T v (mem_inter.1 hv).1⟩
  have hinB : ∀ T, G.nbhd T \ R ⊆ (univ \ R) \ X := fun T v hv =>
    mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hv).2⟩, hGnX T v (mem_sdiff.1 hv).1⟩
  have oddT : ∀ T, T.card = 4 → Disjoint T X → Odd (typ R T) →
      ((O.nbhd T).card : ℝ) = (D.nbhd T ∩ R).card + (G.nbhd T ∩ R).card ∧ ((O.nbhd T).card : ℝ) = m - (T ∩ R).card := by
    intro T hT hTX hodd
    have h1 : O.nbhd T = (R \ X) \ T := by rw [nbhd_del_odd R hT hTX, ite_eq_left hodd]
    have h2 : D.nbhd T ∩ R = O.nbhd T \ (G.nbhd T ∩ R) := by
      rw [hDn, h1]; ext v; simp only [mem_inter, mem_sdiff]; tauto
    have h3 : G.nbhd T ∩ R ⊆ O.nbhd T := by
      rw [h1]; exact fun v hv => mem_sdiff.2 ⟨hinA T hv, hGT T hT v (mem_inter.1 hv).1⟩
    refine ⟨?_, ?_⟩
    · rw [h2]; exact_mod_cast (card_sdiff_add_card_eq_card h3).symm
    · rw [h1]
      have h4 : T ∩ (R \ X) = T ∩ R := by
        ext v; simp only [mem_inter, mem_sdiff]
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, disjoint_left.1 hTX h.1⟩⟩
      have h5 := card_sdiff_add_card_inter (R \ X) T
      rw [inter_comm, h4] at h5
      rw [hm, ← h5]; push_cast; ring
  have evenT : ∀ T, T.card = 4 → Disjoint T X → ¬ Odd (typ R T) → typ R T ≠ 4 →
      ((O.nbhd T).card : ℝ) = (D.nbhd T \ R).card + (G.nbhd T \ R).card ∧ ((O.nbhd T).card : ℝ) = l - typ R T := by
    intro T hT hTX hodd h4'
    have h1 : O.nbhd T = ((univ \ R) \ X) \ T := by rw [nbhd_del_odd R hT hTX, ite_eq_right hodd, ite_eq_right h4']
    have h2 : D.nbhd T \ R = O.nbhd T \ (G.nbhd T \ R) := by
      rw [hDn, h1]; ext v; simp only [mem_sdiff, mem_univ]; tauto
    have h3 : G.nbhd T \ R ⊆ O.nbhd T := by
      rw [h1]; exact fun v hv => mem_sdiff.2 ⟨hinB T hv, hGT T hT v (mem_sdiff.1 hv).1⟩
    refine ⟨?_, ?_⟩
    · rw [h2]; exact_mod_cast (card_sdiff_add_card_eq_card h3).symm
    · rw [h1]
      have h4 : ((univ \ R) \ X) ∩ T = T \ R := by
        ext v; simp only [mem_inter, mem_sdiff, mem_univ, true_and]
        exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, disjoint_left.1 hTX h.1⟩, h.1⟩⟩
      have h5 := card_sdiff_add_card_inter ((univ \ R) \ X) T
      rw [h4] at h5
      rw [hl, ← h5]; unfold typ; push_cast; ring
  -- bad 4-sets have few neighbours in `A`
  have bad1 : ∀ T, T.card = 4 → (G.nbhd T \ R).Nonempty → ((G.nbhd T ∩ R).card : ℝ) ≤ σ * n := by
    rintro T hT ⟨z, hz⟩
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hz
    by_contra hc
    push Not at hc
    have h3 := choose_four_ge (by linarith : 6 ≤ σ * n) hc
    have h4 : ((G.nbhd T ∩ R).card.choose 4 : ℝ) ≤ mis G R X 0 z := by
      exact_mod_cast few hG hT h1 inter_subset_left (fun h => h2 (mem_inter.1 h).2) inter_subset_right
        (disjoint_left.2 fun v hv => (mem_sdiff.1 (hinA T hv)).2)
    have h5 := H2 z (hinB T hz)
    have e : (σ * n) ^ 4 / 384 = σ ^ 4 / 384 * n ^ 4 := by ring
    linarith
  have dBl : ∀ T, ((G.nbhd T \ R).card : ℝ) ≤ l := fun T => by rw [hl]; exact_mod_cast card_le_card (hinB T)
  have dAm : ∀ T, ((G.nbhd T ∩ R).card : ℝ) ≤ m := fun T => by rw [hm]; exact_mod_cast card_le_card (hinA T)
  have dn : ∀ T, ((G.nbhd T ∩ R).card : ℝ) + (G.nbhd T \ R).card ≤ n := fun T => by
    rw [← hN', ← hn]; exact_mod_cast card_le_univ _
  -- the contributions of the 4-sets
  set ρA := m ^ (p - 1) with hρA
  set ρB := l ^ (p - 1) with hρB
  set ρ₁ := (m - 3) ^ (p - 1) with hρ₁
  have hm0 : 0 < m := by linarith
  have hl0 : 0 < l := by linarith
  have hlm' : l < m := by linarith
  set C := (m ^ p - l ^ p) / (m - l) with hCdef
  have hC : C * (m - l) = m ^ p - l ^ p := div_mul_cancel₀ _ (by linarith)
  have hC' : C * (m - l) = m * ρA - l * ρB := by rw [hC, rpow_eq_mul hm0.le hp, rpow_eq_mul hl0.le hp]
  -- `l ρA ≤ m ρB` for `p ≤ 2`
  have hab : p ≤ 2 → l * ρA ≤ m * ρB := fun h => by
    have h1 : (l / m) ^ (1 : ℝ) ≤ (l / m) ^ (p - 1) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hm0).2 hlm'.le) (by linarith)
    rw [Real.rpow_one, Real.div_rpow hl0.le hm0.le, div_le_div_iff₀ hm0 (Real.rpow_pos_of_pos hm0 _)] at h1
    rw [mul_comm m]; exact h1
  have hshift : (1 - 2 * P * σ) * ρA ≤ ρ₁ := by
    refine rpow_shift hp hpP (by linarith : 3 < m) ?_
    have h1 := mul_le_mul_of_nonneg_left hσn (by linarith : 0 ≤ P)
    have h2 := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ P * σ)
    linarith
  have hσm : n / 8 ≤ (m - 3 * (σ * n)) / 3 ∧ n / 8 ≤ (m - 3 - σ * n) / 2 := by constructor <;> linarith
  have hp0 : p ≠ 0 := by linarith
  have void : ∀ T, ¬ Disjoint T X → G.nbhd T = ∅ ∧ O.nbhd T = ∅ ∧ D.nbhd T = ∅ := by
    intro T hT
    have h1 : O.nbhd T = ∅ := nbhd_del_empty _ hT
    exact ⟨hGn T hT, h1, by rw [hDn, h1, empty_sdiff]⟩
  have t0 : ∀ T, T.card = 4 → typ R T = 0 →
      ρB * (D.nbhd T \ R).card ≤ ((O.nbhd T).card : ℝ) ^ p - ((G.nbhd T).card : ℝ) ^ p := by
    intro T hT ht
    by_cases hTX : Disjoint T X
    · obtain ⟨h1, h2⟩ := evenT T hT hTX (by rw [ht]; decide) (by omega)
      have h3 : G.nbhd T ∩ R = ∅ := by
        refine eq_empty_of_forall_notMem fun v hv => ?_
        obtain ⟨h4, h5⟩ := mem_inter.1 hv
        exact noA' _ (mem_nbhd.1 h4) (by rw [typ_insert_mem h5, ht])
      have h4 := hN' T
      rw [h3, card_empty, Nat.cast_zero, zero_add] at h4
      rw [ht, Nat.cast_zero, sub_zero] at h2
      have h5 : ((D.nbhd T \ R).card : ℝ) = l - (G.nbhd T \ R).card := by linarith
      rw [h2, h4, h5]
      exact rpow_sub_ge (Nat.cast_nonneg _) (dBl T) hp
    · obtain ⟨h1, h2, h3⟩ := void T hTX
      rw [h1, h2, h3]; simp
  have todd : ∀ T, T.card = 4 → Odd (typ R T) →
      (if (G.nbhd T \ R).Nonempty then m * ρA - l * ρB - 2 * P * σ * n * N else ρ₁ * (D.nbhd T ∩ R).card) ≤
        ((O.nbhd T).card : ℝ) ^ p - ((G.nbhd T).card : ℝ) ^ p := by
    intro T hT ho
    by_cases hTX : Disjoint T X
    · obtain ⟨h1, h2⟩ := oddT T hT hTX ho
      have h4 := hN' T
      have h6 := typ_add R T
      have h7 : (T ∩ R).card ≤ 3 := by rw [Nat.odd_iff] at ho; omega
      have h8 : m - 3 ≤ (O.nbhd T).card := by
        have : ((T ∩ R).card : ℝ) ≤ 3 := by exact_mod_cast h7
        rw [h2]; linarith
      split_ifs with hb
      · have h9 := bad_ineq (l := l) hp hpP hn0 (Nat.cast_nonneg _) (bad1 T hT hb) (Nat.cast_nonneg _) (dBl T) (dn T) (by linarith : 3 ≤ m) hmn
          (by linarith)
        have h10 : (m - 3) ^ p ≤ ((O.nbhd T).card : ℝ) ^ p := Real.rpow_le_rpow (by linarith) h8 (by linarith)
        rw [h4]
        linarith
      · rw [not_nonempty_iff_eq_empty] at hb
        rw [hb, card_empty, Nat.cast_zero, add_zero] at h4
        have h5 : ((D.nbhd T ∩ R).card : ℝ) = (O.nbhd T).card - (G.nbhd T).card := by rw [h4]; linarith
        have h9 := rpow_sub_ge (u := ((O.nbhd T).card : ℝ)) (v := ((G.nbhd T).card : ℝ)) (Nat.cast_nonneg _)
          (by have : (0 : ℝ) ≤ (D.nbhd T ∩ R).card := Nat.cast_nonneg _
              linarith) hp
        rw [h5]
        refine le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by linarith) h8 hr) ?_) h9
        rw [← h5]; exact Nat.cast_nonneg _
    · obtain ⟨h1, h2, h3⟩ := void T hTX
      rw [h1, h2, h3]; simp
  have t2 : ∀ T, T.card = 4 → typ R T = 2 → -(C * (G.nbhd T ∩ R).card) ≤ ((O.nbhd T).card : ℝ) ^ p - ((G.nbhd T).card : ℝ) ^ p := by
    intro T hT ht
    by_cases hTX : Disjoint T X
    · obtain ⟨h1, h2⟩ := evenT T hT hTX (by rw [ht]; decide) (by omega)
      have h4 := hN' T
      rw [ht, Nat.cast_ofNat] at h2
      have h5 : ((G.nbhd T \ R).card : ℝ) ≤ l - 2 := by
        have : (0 : ℝ) ≤ (D.nbhd T \ R).card := Nat.cast_nonneg _
        linarith
      have h6 : ((G.nbhd T ∩ R).card : ℝ) + (G.nbhd T \ R).card ≤ m := by
        rcases (G.nbhd T \ R).eq_empty_or_nonempty with h | h
        · rw [h, card_empty, Nat.cast_zero, add_zero]; exact dAm T
        · have := bad1 T hT h; linarith
      have h7 := gain_two hp (by linarith : 0 ≤ l - 2) (by linarith : l - 2 ≤ l) hlm' (Nat.cast_nonneg _) (Nat.cast_nonneg _) h5 h6 hC
      rw [h2, h4]
      linarith
    · obtain ⟨h1, h2, h3⟩ := void T hTX
      rw [h1, h2]; simp
  have t4 : ∀ T, T.card = 4 → typ R T = 4 → -(ρA * (G.nbhd T ∩ R).card) ≤ ((O.nbhd T).card : ℝ) ^ p - ((G.nbhd T).card : ℝ) ^ p := by
    intro T hT ht
    have h3 : G.nbhd T \ R = ∅ := by
      refine eq_empty_of_forall_notMem fun v hv => ?_
      obtain ⟨h4, h5⟩ := mem_sdiff.1 hv
      exact noB' _ (mem_nbhd.1 h4) (by rw [typ_insert_notMem h5 (hGT T hT v h4), ht])
    have h4 := hN' T
    rw [h3, card_empty, Nat.cast_zero, add_zero] at h4
    have h5 : 0 ≤ ((O.nbhd T).card : ℝ) ^ p := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h6 : ((G.nbhd T ∩ R).card : ℝ) ^ p ≤ (G.nbhd T ∩ R).card * ρA := by
      rw [rpow_eq_mul (Nat.cast_nonneg _) hp]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (dAm T) hr) (Nat.cast_nonneg _)
    rw [h4]
    linarith
  -- double counting
  have cA : ∀ (H : KGraph 5 V) (j : ℕ), j ≤ 5 →
      ∑ T ∈ (quad V).filter (fun T => typ R T = j), ((H.nbhd T ∩ R).card : ℝ) = (5 - j) * H.ne R j := by
    intro H j hj
    have h' : ∑ T ∈ (quad V).filter (fun T => typ R T = j), (H.nbhd T ∩ R).card = (5 - j) * H.ne R j :=
      sum_codeg_A H (by norm_num) R j
    have h2 := congrArg (Nat.cast : ℕ → ℝ) h'
    push_cast [hj] at h2
    exact h2
  have cB : ∀ (H : KGraph 5 V) (j : ℕ),
      ∑ T ∈ (quad V).filter (fun T => typ R T = j), ((H.nbhd T \ R).card : ℝ) = (j + 1) * H.ne R (j + 1) := by
    intro H j
    have h' : ∑ T ∈ (quad V).filter (fun T => typ R T = j), (H.nbhd T \ R).card = (j + 1) * H.ne R (j + 1) :=
      sum_codeg_B H (by norm_num) R j
    exact_mod_cast h'
  have mt : ∀ {T : Finset V} {j : ℕ}, T ∈ (quad V).filter (fun T => typ R T = j) → T.card = 4 ∧ typ R T = j := fun hT =>
    ⟨mem_quad.1 (mem_filter.1 hT).1, (mem_filter.1 hT).2⟩
  set Bd : ℕ → Finset (Finset V) := fun j => ((quad V).filter fun T => typ R T = j).filter fun T => (G.nbhd T \ R).Nonempty with hBd
  set Gd : ℕ → Finset (Finset V) := fun j => ((quad V).filter fun T => typ R T = j).filter fun T => ¬ (G.nbhd T \ R).Nonempty with hGd
  have mB : ∀ {T : Finset V} {j : ℕ}, T ∈ Bd j → T.card = 4 ∧ typ R T = j ∧ (G.nbhd T \ R).Nonempty ∧ Disjoint T X := by
    intro T j hT
    obtain ⟨h1, h2⟩ := mem_filter.1 hT
    refine ⟨(mt h1).1, (mt h1).2, h2, ?_⟩
    by_contra hc
    rw [hGn T hc, empty_sdiff] at h2
    exact not_nonempty_empty h2
  have splitD : ∀ j, ∑ T ∈ Bd j, ((D.nbhd T ∩ R).card : ℝ) + ∑ T ∈ Gd j, ((D.nbhd T ∩ R).card : ℝ) =
      ∑ T ∈ (quad V).filter (fun T => typ R T = j), ((D.nbhd T ∩ R).card : ℝ) := fun j =>
    sum_filter_add_sum_filter_not _ _ _
  have wrong : ∀ j : ℕ, ((j : ℝ) + 1) * G.ne R (j + 1) ≤ l * (Bd j).card := by
    intro j
    rw [← cB G j]
    have h2 : ∑ T ∈ (quad V).filter (fun T => typ R T = j), ((G.nbhd T \ R).card : ℝ) ≤
        ∑ T ∈ (quad V).filter (fun T => typ R T = j), if (G.nbhd T \ R).Nonempty then l else 0 := by
      refine sum_le_sum fun T _ => ?_
      split_ifs with h
      · exact dBl T
      · rw [not_nonempty_iff_eq_empty.1 h]; simp
    rw [← sum_filter, sum_const, nsmul_eq_mul] at h2
    rw [mul_comm]; exact h2
  have DB : ∀ j, Odd j → ∀ T ∈ Bd j, m - 3 - σ * n ≤ (D.nbhd T ∩ R).card ∧ ((D.nbhd T ∩ R).card : ℝ) ≤ m := by
    intro j hj T hT
    obtain ⟨h1, h2, h3, h4⟩ := mB hT
    obtain ⟨h5, h6⟩ := oddT T h1 h4 (by rw [h2]; exact hj)
    have h7 := bad1 T h1 h3
    have h8 := typ_add R T
    have h9 : (T ∩ R).card ≤ 3 := by rw [Nat.odd_iff] at hj; omega
    have h10 : ((T ∩ R).card : ℝ) ≤ 3 := by exact_mod_cast h9
    have h11 : (0 : ℝ) ≤ (T ∩ R).card := Nat.cast_nonneg _
    have h12 : (0 : ℝ) ≤ (G.nbhd T ∩ R).card := Nat.cast_nonneg _
    constructor <;> linarith
  have f2 : ∀ j, Odd j → ∑ T ∈ Bd j, ((D.nbhd T ∩ R).card : ℝ) ≤ m * (Bd j).card := by
    intro j hj
    refine (sum_le_card_nsmul _ _ _ fun T hT => (DB j hj T hT).2).trans (le_of_eq ?_)
    rw [nsmul_eq_mul, mul_comm]
  have f2' : ∀ j, Odd j → (m - 3 - σ * n) * (Bd j).card ≤ ∑ T ∈ Bd j, ((D.nbhd T ∩ R).card : ℝ) := by
    intro j hj
    refine le_trans (le_of_eq ?_) (card_nsmul_le_sum _ _ _ fun T hT => (DB j hj T hT).1)
    rw [nsmul_eq_mul, mul_comm]
  -- missing sets that are counted four times
  have hdisj : Disjoint (R \ X) ((univ \ R) \ X) := disjoint_left.2 fun v h h' => (mem_sdiff.1 (mem_sdiff.1 h').1).2 (mem_sdiff.1 h).1
  have interA : ∀ S : Finset V, Disjoint S X → S ∩ (R \ X) = S ∩ R := by
    intro S hS; ext v; simp only [mem_inter, mem_sdiff]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, disjoint_left.1 hS h.1⟩⟩
  have interB : ∀ S : Finset V, Disjoint S X → S ∩ ((univ \ R) \ X) = S \ R := by
    intro S hS; ext v; simp only [mem_inter, mem_sdiff, mem_univ, true_and]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, disjoint_left.1 hS h.1⟩⟩
  have hDX : ∀ e ∈ D.edges, Disjoint e X := fun e he => ((hO e).1 (mem_sdiff.1 he).1).2.1
  have five := four_bad hdisj (Bd 1) D (σ := σ) (μ := σ ^ 4 / 384) (k := m - 3 - σ * n) hn0 hσ
    (fun T hT => by
      obtain ⟨h1, h2, h3, h4⟩ := mB hT
      rw [interA T h4, interB T h4]
      have := typ_add R T
      exact ⟨h1, by omega, h2⟩)
    (by linarith)
    (by
      have : σ ^ 4 ≤ σ ^ 3 := pow_le_pow_of_le_one hσ.le (by linarith) (by norm_num)
      have : 0 < σ ^ 3 := by positivity
      linarith)
    (fun T hT => by
      have h1 : D.nbhd T ∩ (R \ X) = D.nbhd T ∩ R := by
        ext v; simp only [mem_inter, mem_sdiff]
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, (disjoint_insert_left.1 (hDX _ (mem_nbhd.1 h.1))).1⟩⟩
      rw [h1]; exact (DB 1 (by decide) T hT).1)
    (fun z hz => by
      refine le_trans (Nat.cast_le.2 (card_le_card fun Q hQ => ?_)) (H2 z hz)
      obtain ⟨h1, h2⟩ := mem_filter.1 hQ
      obtain ⟨h3, h4⟩ := mem_powersetCard.1 h1
      refine mem_filter.2 ⟨mem_quad.2 h4, ?_, disjoint_left.2 fun v hv => (mem_sdiff.1 (h3 hv)).2, fun h => ?_, (mem_sdiff.1 h2).2⟩
      · unfold typ; rw [card_eq_zero, sdiff_eq_empty_iff_subset]; exact fun v hv => (mem_sdiff.1 (h3 hv)).1
      · exact disjoint_left.1 hdisj (h3 h) hz)
  have f1 : (m - 3 * (σ * n)) * (Bd 1).card ≤ 3 * D.ne R 1 := by
    have h1 := sum_bad_le D R (Bd 1) fun T hT => ⟨(mB hT).1, (mB hT).2.1⟩
    have h2 : ((D.edges.filter fun e => typ R e = 1 ∧ ∀ v ∈ e ∩ R, e.erase v ∈ Bd 1).card : ℝ) ≤ σ * n * (Bd 1).card := by
      refine le_trans (Nat.cast_le.2 (card_le_card fun e he => ?_)) five
      obtain ⟨h3, h4, h5⟩ := mem_filter.1 he
      have h6 := hDX e h3
      have h7 := typ_add R e
      rw [D.card_eq e h3] at h7
      refine mem_filter.2 ⟨h3, ?_, ?_, ?_⟩
      · rw [interA e h6]; omega
      · rw [interB e h6]; exact h4
      · rw [interA e h6]; exact h5
    have h3 := f2' 1 (by decide)
    have h4 : (0 : ℝ) ≤ (Bd 1).card := Nat.cast_nonneg _
    have h5 := mul_le_mul_of_nonneg_right (show 3 ≤ σ * n by linarith only [hσn]) h4
    linarith only [h1, h2, h3, h5]
  have q1 := cA D 1 (by norm_num)
  have q3 := cA D 3 (by norm_num)
  rw [← splitD] at q1 q3
  push_cast at q1 q3
  have w1 : 2 * (G.ne R 2 : ℝ) ≤ l * (Bd 1).card := by
    have := wrong 1
    norm_num at this
    exact this
  have w3 : 4 * (G.ne R 4 : ℝ) ≤ l * (Bd 3).card := by
    have := wrong 3
    norm_num at this
    exact this
  -- the sum
  have hsum : ρB * D.ne R 1 + (Bd 1).card * (m * ρA - l * ρB - 2 * P * σ * n * N) + ρ₁ * ∑ T ∈ Gd 1, ((D.nbhd T ∩ R).card : ℝ) +
      (Bd 3).card * (m * ρA - l * ρB - 2 * P * σ * n * N) + ρ₁ * ∑ T ∈ Gd 3, ((D.nbhd T ∩ R).card : ℝ) - C * (3 * G.ne R 2) - ρA * G.ne R 4 ≤
        O.S p - G.S p := by
    have h1 : O.S p - G.S p = ∑ T ∈ quad V, (((O.nbhd T).card : ℝ) ^ p - ((G.nbhd T).card : ℝ) ^ p) := by
      rw [sum_sub_distrib]; rfl
    rw [h1, sum_typ R _ fun T hT => mem_quad.1 hT]
    have g0 := sum_le_sum fun T (hT : T ∈ (quad V).filter (fun T => typ R T = 0)) => t0 T (mt hT).1 (mt hT).2
    have g1 := sum_le_sum fun T (hT : T ∈ (quad V).filter (fun T => typ R T = 1)) => todd T (mt hT).1 (by rw [(mt hT).2]; decide)
    have g2 := sum_le_sum fun T (hT : T ∈ (quad V).filter (fun T => typ R T = 2)) => t2 T (mt hT).1 (mt hT).2
    have g3 := sum_le_sum fun T (hT : T ∈ (quad V).filter (fun T => typ R T = 3)) => todd T (mt hT).1 (by rw [(mt hT).2]; decide)
    have g4 := sum_le_sum fun T (hT : T ∈ (quad V).filter (fun T => typ R T = 4)) => t4 T (mt hT).1 (mt hT).2
    rw [← mul_sum, cB D 0] at g0
    rw [sum_ite, sum_const, nsmul_eq_mul, ← mul_sum] at g1 g3
    rw [sum_neg_distrib, ← mul_sum, cA G 2 (by norm_num)] at g2
    rw [sum_neg_distrib, ← mul_sum, cA G 4 (by norm_num)] at g4
    push_cast at g0 g2 g4
    norm_num at g0 g2 g4
    change ((Bd 1).card : ℝ) * _ + ρ₁ * ∑ T ∈ Gd 1, _ ≤ _ at g1
    change ((Bd 3).card : ℝ) * _ + ρ₁ * ∑ T ∈ Gd 3, _ ≤ _ at g3
    simp only [sum_sub_distrib] at g1 g3 ⊢
    linarith only [g0, g1, g2, g3, g4]
  have nn : ∀ S : Finset (Finset V), 0 ≤ ∑ T ∈ S, ((D.nbhd T ∩ R).card : ℝ) := fun S => sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hfin := count_arith (M1 := D.ne R 1) (M3 := D.ne R 3) (W2 := G.ne R 2) (W4 := G.ne R 4) (Z1 := (Bd 1).card) (Z3 := (Bd 3).card)
    (D1 := ∑ T ∈ Bd 1, ((D.nbhd T ∩ R).card : ℝ)) (D3 := ∑ T ∈ Bd 3, ((D.nbhd T ∩ R).card : ℝ))
    (S1 := ∑ T ∈ Gd 1, ((D.nbhd T ∩ R).card : ℝ)) (S3 := ∑ T ∈ Gd 3, ((D.nbhd T ∩ R).card : ℝ)) (ρ₁ := ρ₁)
    hn0 hN0 hP hσ hσb hb1 hA hl0 hlm hbB (Real.rpow_le_rpow hl0.le hlm'.le hr) hC'
    (hs.imp_right hab) hshift
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (nn _) (nn _) f1 (f2 1 (by decide)) (by linarith only [q1]) (f2 3 (by decide)) (by linarith only [q3])
    w1 w3
  have e : (dist G (del (odd 5 R) X) : ℝ) = D.ne R 1 + D.ne R 3 + (G.ne R 2 + G.ne R 4) := hdist
  rw [e]
  refine ⟨hfin.trans hsum, ?_⟩
  -- a wrong edge gives a bad 4-set, and a bad 4-set gives many missing sets
  rintro ⟨e, he, he'⟩
  have p1 : (0 : ℝ) ≤ D.ne R 1 := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ D.ne R 3 := Nat.cast_nonneg _
  have p3 : (0 : ℝ) ≤ G.ne R 2 := Nat.cast_nonneg _
  have p4 : (0 : ℝ) ≤ G.ne R 4 := Nat.cast_nonneg _
  have one : ∀ j, 1 ≤ G.ne R (j + 1) → (1 : ℝ) ≤ (Bd j).card := by
    intro j hj
    have h1 := wrong j
    rcases Nat.eq_zero_or_pos (Bd j).card with h | h
    · rw [h, Nat.cast_zero, mul_zero] at h1
      have h2 : (1 : ℝ) ≤ G.ne R (j + 1) := by exact_mod_cast hj
      have h3 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      have h4 := mul_le_mul (show (1 : ℝ) ≤ j + 1 by linarith only [h3]) h2 zero_le_one (by linarith only [h3])
      linarith only [h1, h4]
    · exact_mod_cast h
  have a1 : typ R e = 2 ∨ typ R e = 4 := by
    have b1 := typ_add R e
    have b2 := noA' e he
    have b3 := noB' e he
    have b4 := G.card_eq e he
    have b5 : ¬ (typ R e = 1 ∨ typ R e = 3) := fun b5 => he' ((hO e).2 ⟨b4, hGX e he, b5⟩)
    omega
  rcases a1 with a1 | a1
  · have a2 := one 1 (card_pos.2 ⟨e, mem_filter.2 ⟨he, a1⟩⟩)
    have a3 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ m - 3 * (σ * n) by linarith only [hσm.1, hn0])
    linarith only [a3, f1, hσm.1, p1, p2, p3, p4]
  · have a2 := one 3 (card_pos.2 ⟨e, mem_filter.2 ⟨he, a1⟩⟩)
    have a3 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ m - 3 - σ * n by linarith only [hσm.2, hn0])
    have a4 := f2' 3 (by decide)
    have a5 := nn (Gd 3)
    linarith only [a3, a4, a5, q3, hσm.2, p1, p2, p3, p4]

end PowersFive.Local
