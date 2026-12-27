import Powers.Local.MargBound
import Powers.Local.Added

/-!
# Theorem 8.3 (local comparison), for all exponents in `[1, P]` at the same time

`localFour : LocalFour`; the complete statement of the paper is `localFourFull` in `Powers/LocalFull.lean`. The proof does not use that `|A| / n` is close to the maximiser of `F_{4,p}`, only that both parts have at least `2 β n`
vertices (`local_parts_full`, `local_parts`). The exceptional vertices are deleted at once (no cloning): they go to the part in which a vertex of the odd 4-graph
contributes more.

* `Local/Basic.lean`: deletion, counts, powers;
* `Local/Close.lean`: all links are close to the prescribed ones;
* `Local/MargArith.lean`, `Local/Marg.lean`, `Local/MargBound.lean`: the contribution of an exceptional vertex;
* `Local/Added.lean`: the contribution of a vertex in the odd 4-graph.
-/

namespace Powers

open Finset Local

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Local

theorem miss_transfer (G : KGraph 4 V) {S S' X Y : Finset V} {v : V} (hS : S' \ Y ⊆ S) (hd : Disjoint S' X) (hv : v ∉ X) :
    miss (del G X) S' v ≤ miss G S v + Y.card * Fintype.card V ^ 2 := by
  refine le_trans (card_le_card (t := ((S.powersetCard 3).filter fun T => insert v T ∉ G.edges) ∪
    (((univ : Finset V).powersetCard (2 + 1)).filter fun T => ¬ Disjoint T Y)) fun T hT => ?_)
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_meet Y 2) _))
  obtain ⟨h1, h2⟩ := mem_filter.1 hT
  obtain ⟨h3, h4⟩ := mem_powersetCard.1 h1
  by_cases hY : Disjoint T Y
  · refine mem_union_left _ (mem_filter.2 ⟨mem_powersetCard.2 ⟨fun w hw => hS (mem_sdiff.2 ⟨h3 hw, disjoint_left.1 hY hw⟩), h4⟩, fun h5 => ?_⟩)
    exact h2 (mem_del.2 ⟨h5, disjoint_insert_left.2 ⟨hv, disjoint_of_subset_left h3 hd⟩⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, h4⟩, hY⟩)

theorem dist_del_le (G H : KGraph 4 V) (X : Finset V) : dist G H ≤ dist (del G X) (del H X) + X.card * Fintype.card V ^ 3 := by
  refine le_trans (card_le_card (t := symmDiff (del G X).edges (del H X).edges ∪
    (((univ : Finset V).powersetCard (3 + 1)).filter fun T => ¬ Disjoint T X)) fun e he => ?_)
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_meet X 3) _))
  by_cases hX : Disjoint e X
  · refine mem_union_left _ ?_
    rcases mem_symmDiff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mem_symmDiff.2 (Or.inl ⟨mem_del.2 ⟨h1, hX⟩, fun h => h2 (mem_del.1 h).1⟩)
    · exact mem_symmDiff.2 (Or.inr ⟨mem_del.2 ⟨h1, hX⟩, fun h => h2 (mem_del.1 h).1⟩)
  · refine mem_union_right _ (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, hX⟩)
    rcases mem_symmDiff.1 he with h | h
    · exact G.card_eq e h.1
    · exact H.card_eq e h.1

set_option maxHeartbeats 1000000 in
/-- The comparison when a vertex of the part `A` contributes at least as much as a vertex of the other part. -/
theorem local_aux {G : KGraph 4 V} (hG : G.IndepNbhds) (A : Finset V) {n p P β b0 σ τ η κ ε : ℝ}
    (hn : ((Fintype.card V : ℕ) : ℝ) = n) (hp : 1 ≤ p) (hpP : p ≤ P) (hβ : 0 < β) (hβ1 : β ≤ 1) (hb0 : b0 = β ^ P)
    (hσ : P * σ * 32 = b0) (hτ : τ = σ ^ 3 / 96) (hη0 : 0 < η) (hη : 25 * P ^ 2 * η = b0 * τ * β ^ 2)
    (hκ0 : 0 < κ) (hκ : 24 * P ^ 3 * κ = b0 * τ) (hε1 : 50 * ε ≤ η ^ 4) (hε2 : 2 * ε ≤ τ ^ 2) (hε3 : 4 * ε ≤ τ * κ * β)
    (hσn : 4 ≤ σ * n) (hηn : 4 ≤ η * n) (hκn : 4 ≤ κ * β * n)
    (hA : 2 * β * n ≤ A.card) (hB : 2 * β * n ≤ (univ \ A).card) (hd : (dist G (odd 4 A) : ℝ) ≤ ε * n ^ 4)
    (hV : val p (univ \ A).card A.card (((univ \ A).card : ℝ) ^ (p - 1)) ((A.card : ℝ) ^ (p - 1)) ≤
      val p A.card (univ \ A).card ((A.card : ℝ) ^ (p - 1)) (((univ \ A).card : ℝ) ^ (p - 1))) :
    ∃ R : Finset V, ((symmDiff A R).card : ℝ) * (τ * n ^ 3) ≤ 2 * dist G (odd 4 A) ∧
      b0 * τ / 2 * n ^ (p - 1) * (dist G (odd 4 R) : ℝ) ≤ (odd 4 R).S p - G.S p ∧
      (¬ G.edges ⊆ (odd 4 R).edges → b0 * τ / 2 * n ^ p ≤ (odd 4 R).S p - G.S p) := by
  classical
  -- constants
  have hP : 1 ≤ P := hp.trans hpP
  have hb0' : 0 < b0 := hb0 ▸ Real.rpow_pos_of_pos hβ P
  have hb1 : b0 ≤ β := by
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
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτβ : 50 * τ ≤ β ^ 3 := by
    have h1 : σ ^ 3 ≤ β ^ 3 := pow_le_pow_left₀ hσ0.le (by linarith) 3
    have : 0 < β ^ 3 := by positivity
    rw [hτ]; linarith
  have hτ1 : τ ≤ 1 / 50 := by
    have : β ^ 3 ≤ 1 := pow_le_one₀ hβ.le hβ1
    linarith
  have hP3 : 1 ≤ P ^ 3 := one_le_pow₀ hP
  have hκ1 : κ ≤ 1 / 2 := by
    have h1 : κ ≤ P ^ 3 * κ := le_mul_of_one_le_left hκ0.le hP3
    have h2 : b0 * τ ≤ 1 := (mul_le_of_le_one_left hτ0.le (hb1.trans hβ1)).trans (by linarith)
    linarith
  set N := n ^ (p - 1) with hN
  have hN0 : 0 < N := Real.rpow_pos_of_pos hn0 _
  -- the new partition
  let gA : V → Prop := fun v => (miss G (univ \ A) v : ℝ) ≤ τ * n ^ 3
  let gB : V → Prop := fun v => (miss G A v : ℝ) ≤ τ * n ^ 3
  set X : Finset V := univ.filter fun v => ¬ gA v ∧ ¬ gB v with hX
  set Y : Finset V := univ.filter fun v => (v ∈ A ∧ ¬ gA v) ∨ (v ∉ A ∧ ¬ gB v) with hY
  set A' : Finset V := univ.filter fun v => gA v ∧ (v ∈ A ∨ ¬ gB v) with hA'
  set B' : Finset V := univ.filter fun v => gB v ∧ (v ∉ A ∨ ¬ gA v) with hB'
  have mX : ∀ v, v ∈ X ↔ ¬ gA v ∧ ¬ gB v := fun v => by simp [hX]
  have mY : ∀ v, v ∈ Y ↔ (v ∈ A ∧ ¬ gA v) ∨ (v ∉ A ∧ ¬ gB v) := fun v => by simp [hY]
  have mA : ∀ v, v ∈ A' ↔ gA v ∧ (v ∈ A ∨ ¬ gB v) := fun v => by simp [hA']
  have mB : ∀ v, v ∈ B' ↔ gB v ∧ (v ∉ A ∨ ¬ gA v) := fun v => by simp [hB']
  set R := A' ∪ X with hR
  have hXR : X ⊆ R := subset_union_right
  have hRX : R \ X = A' := by
    ext v; rw [hR, mem_sdiff, mem_union, mA, mX]; tauto
  have hRc : univ \ R = B' := by
    ext v; rw [hR, mem_sdiff, mem_union, mA, mX, mB]
    simp only [mem_univ, true_and]
    by_cases h1 : gA v <;> by_cases h2 : gB v <;> by_cases h3 : v ∈ A <;> simp [h1, h2, h3]
  -- few vertices change
  have hY0 : (Y.card : ℝ) * (τ * n ^ 3) ≤ 2 * dist G (odd 4 A) := by
    have h1 : ((A.filter fun v => ¬ gA v).card : ℝ) * (τ * n ^ 3) ≤ dist G (odd 4 A) := by
      have h2 : ∀ v ∈ A.filter (fun v => ¬ gA v), τ * n ^ 3 ≤ (miss G (univ \ A) v : ℝ) := fun v hv =>
        (not_le.1 (mem_filter.1 hv).2).le
      have h3 := card_nsmul_le_sum _ _ _ h2
      rw [nsmul_eq_mul] at h3
      have h4 := (sum_le_sum_of_subset (f := fun v => miss G (univ \ A) v) (filter_subset (fun v => ¬ gA v) A)).trans (sum_miss_A G A)
      exact h3.trans (by exact_mod_cast h4)
    have h1' : (((univ \ A).filter fun v => ¬ gB v).card : ℝ) * (τ * n ^ 3) ≤ dist G (odd 4 A) := by
      have h2 : ∀ v ∈ (univ \ A).filter (fun v => ¬ gB v), τ * n ^ 3 ≤ (miss G A v : ℝ) := fun v hv =>
        (not_le.1 (mem_filter.1 hv).2).le
      have h3 := card_nsmul_le_sum _ _ _ h2
      rw [nsmul_eq_mul] at h3
      have h4 := (sum_le_sum_of_subset (f := fun v => miss G A v) (filter_subset (fun v => ¬ gB v) (univ \ A))).trans (sum_miss_B G A)
      exact h3.trans (by exact_mod_cast h4)
    have h5 : (Y.card : ℝ) ≤ (A.filter fun v => ¬ gA v).card + ((univ \ A).filter fun v => ¬ gB v).card := by
      rw [← Nat.cast_add]
      refine Nat.cast_le.2 (le_trans (card_le_card fun v hv => ?_) (card_union_le _ _))
      rcases (mY v).1 hv with h | h
      · exact mem_union_left _ (mem_filter.2 h)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, h.1⟩, h.2⟩)
    have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ τ * n ^ 3)
    linarith
  have hYc : (Y.card : ℝ) * τ ≤ 2 * ε * n := by
    have h7 : (Y.card : ℝ) * τ * n ^ 3 ≤ 2 * ε * n * n ^ 3 := by
      have e : 2 * ε * n * n ^ 3 = 2 * (ε * n ^ 4) := by ring
      rw [e]; linarith
    exact le_of_mul_le_mul_right h7 (by positivity)
  have hY1 : (Y.card : ℝ) ≤ τ * n := by
    have h1 := mul_le_mul_of_nonneg_right hε2 hn0.le
    have h2 : (Y.card : ℝ) * τ ≤ τ * n * τ := by
      have e : τ * n * τ = τ ^ 2 * n := by ring
      rw [e]; linarith
    exact le_of_mul_le_mul_right h2 hτ0
  have hY2 : (Y.card : ℝ) + 2 ≤ κ * (β * n) := by
    have h1 := mul_le_mul_of_nonneg_right hε3 hn0.le
    have h2 : (Y.card : ℝ) * τ ≤ κ * β * n / 2 * τ := by linarith
    have h3 := le_of_mul_le_mul_right h2 hτ0
    linarith
  -- the sizes
  have cA : (A.card : ℝ) ≤ A'.card + Y.card := by
    rw [← Nat.cast_add]
    refine Nat.cast_le.2 (le_trans (card_le_card fun v hv => ?_) (card_union_le _ _))
    rw [mem_union, mA, mY]; tauto
  have cB : ((univ \ A).card : ℝ) ≤ B'.card + Y.card := by
    rw [← Nat.cast_add]
    refine Nat.cast_le.2 (le_trans (card_le_card fun v hv => ?_) (card_union_le _ _))
    have := (mem_sdiff.1 hv).2
    rw [mem_union, mB, mY]; tauto
  have hκβ : κ * (β * n) ≤ β * n := mul_le_of_le_one_left (by positivity) (by linarith)
  have sA : β * n ≤ (R \ X).card := by rw [hRX]; linarith
  have sB : β * n ≤ (univ \ R).card := by rw [hRc]; linarith
  have hβn : 0 < β * n := by positivity
  have hm0 : 0 < (A.card : ℝ) := by linarith
  have hl0 : 0 < ((univ \ A).card : ℝ) := by linarith
  have hmn : (A.card : ℝ) ≤ n := by rw [← hn]; exact_mod_cast card_le_univ _
  have hln : ((univ \ A).card : ℝ) ≤ n := by rw [← hn]; exact_mod_cast card_le_univ _
  -- links without the exceptional vertices
  have hmiss : ∀ S S' : Finset V, S' \ Y ⊆ S → Disjoint S' X → ∀ v ∉ X, (miss G S v : ℝ) ≤ τ * n ^ 3 →
      (miss (del G X) S' v : ℝ) ≤ σ ^ 3 / 48 * n ^ 3 := by
    intro S S' hS hd v hv hm
    have h1 : (miss (del G X) S' v : ℝ) ≤ miss G S v + Y.card * n ^ 2 := by
      rw [← hn]; exact_mod_cast miss_transfer G hS hd hv
    have h2 := mul_le_mul_of_nonneg_right hY1 (by positivity : 0 ≤ n ^ 2)
    have e : τ * n * n ^ 2 = τ * n ^ 3 := by ring
    have e2 : σ ^ 3 / 48 * n ^ 3 = 2 * (τ * n ^ 3) := by rw [hτ]; ring
    rw [e2]; linarith
  have H1 : ∀ v ∈ R \ X, (miss (del G X) (univ \ R) v : ℝ) ≤ σ ^ 3 / 48 * n ^ 3 := by
    intro v hv
    refine hmiss (univ \ A) _ ?_ ?_ v (mem_sdiff.1 hv).2 ((mA v).1 (hRX ▸ hv)).1
    · intro w hw
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hw
      rw [hRc, mB] at h1
      rw [mY] at h2
      rw [mem_sdiff]
      exact ⟨mem_univ _, by tauto⟩
    · exact disjoint_left.2 fun w h1 h2 => (mem_sdiff.1 h1).2 (hXR h2)
  have H2 : ∀ v ∉ R, (miss (del G X) (R \ X) v : ℝ) ≤ σ ^ 3 / 48 * n ^ 3 := by
    intro v hv
    have hv' : v ∈ B' := hRc ▸ mem_sdiff.2 ⟨mem_univ _, hv⟩
    refine hmiss A _ ?_ sdiff_disjoint v (fun h => hv (hXR h)) ((mB v).1 hv').1
    intro w hw
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hw
    rw [hRX, mA] at h1
    rw [mY] at h2
    tauto
  obtain ⟨hclose, hclose'⟩ := close_case_full (del_indep hG X) hXR (fun e he => (mem_del.1 he).2) hn hp hpP hβ hβ1 hb0 hσ hσn sA sB H1 H2
  -- the exceptional vertices in `G`
  have hdel := S_del_le G hp X
  have hdn : 50 * (dist G (odd 4 A) : ℝ) ≤ η ^ 4 * n ^ 4 := by
    have := mul_le_mul_of_nonneg_right hε1 (by positivity : 0 ≤ n ^ 4)
    linarith
  have hmarg : ∑ x ∈ X, marg G p x ≤ X.card *
      (val p A.card (univ \ A).card ((A.card : ℝ) ^ (p - 1)) (((univ \ A).card : ℝ) ^ (p - 1)) - b0 * τ * (N * n ^ 3)) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x hx => ?_
    obtain ⟨h1, h2⟩ := (mX x).1 hx
    exact marg_bound hG A x hn hp hpP hβ hβ1 hb0 hη0 hτ0 hη.le hτβ hηn hdn (by linarith) (by linarith) (not_le.1 h2).le (not_le.1 h1).le hV
  -- the same vertices in the odd 4-graph
  have hadd := added_ge (R := R) (X := X) hXR (p := p) (μ := (1 - κ) * A.card) (ν := (1 - κ) * (univ \ A).card) hp
    (mul_pos (by linarith) hm0) (mul_pos (by linarith) hl0)
    (by
      rw [hRX]
      have := mul_le_mul_of_nonneg_left (show β * n ≤ A.card by linarith) hκ0.le
      linarith)
    (by
      rw [hRc]
      have := mul_le_mul_of_nonneg_left (show β * n ≤ (univ \ A).card by linarith) hκ0.le
      linarith)
  have hsc := val_scale hp hpP hn0 hm0 hl0 hmn hln hκ0.le (by linarith : κ < 1)
  have hsc' := mul_le_mul_of_nonneg_left hsc (Nat.cast_nonneg (α := ℝ) X.card)
  have e : 12 * P ^ 3 * κ * (N * n ^ 3) = b0 * τ / 2 * (N * n ^ 3) := by rw [← hκ]; ring
  rw [e] at hsc'
  -- all together
  have key : X.card * (b0 * τ / 2 * (N * n ^ 3)) + b0 / 8 * N * dist (del G X) (del (odd 4 R) X) ≤ (odd 4 R).S p - G.S p := by linarith
  have hτ2 : b0 * τ / 2 ≤ b0 / 8 := by
    have := mul_le_mul_of_nonneg_left hτ1 hb0'.le
    linarith
  refine ⟨R, ?_, ?_, ?_⟩
  · -- the vertices that change their part
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card fun v hv => ?_)) (by positivity)) hY0
    rw [mem_symmDiff, hR, mem_union, mA, mX] at hv
    rw [mY]
    by_cases h1 : gA v <;> by_cases h2 : gB v <;> by_cases h3 : v ∈ A <;> simp [h1, h2, h3] at hv ⊢
  · have hdist : (dist G (odd 4 R) : ℝ) ≤ dist (del G X) (del (odd 4 R) X) + X.card * n ^ 3 := by
      rw [← hn]; exact_mod_cast dist_del_le G (odd 4 R) X
    have h1 := mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ b0 * τ / 2 * N)
    have h2 : b0 * τ / 2 * N * (dist (del G X) (del (odd 4 R) X) : ℝ) ≤ b0 / 8 * N * dist (del G X) (del (odd 4 R) X) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ2 hN0.le) (Nat.cast_nonneg _)
    linarith
  · intro hsub
    rw [rpow_eq_mul hn0.le hp]
    have hn1 : 1 ≤ n := by
      have h1 : κ * β * n ≤ 1 * n := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hβ.le (by linarith)).trans hβ1) hn0.le
      linarith
    have q0 : 0 ≤ (X.card : ℝ) * (b0 * τ / 2 * (N * n ^ 3)) := by positivity
    have q1 : 0 ≤ b0 / 8 * N * (dist (del G X) (del (odd 4 R) X) : ℝ) := by positivity
    rcases X.eq_empty_or_nonempty with hX0 | hX0
    · -- no exceptional vertex: an edge with two vertices in each part
      obtain ⟨e', he, he'⟩ := not_subset.1 hsub
      have h1 := hclose' ⟨e', mem_del.2 ⟨he, by rw [hX0]; exact disjoint_empty_right _⟩, fun h => he' (mem_del.1 h).1⟩
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ b0 / 8 * N)
      have h3 : b0 * τ / 2 * (n * N) ≤ b0 / 8 * N * (β / 4 * n) := by
        have h4 : τ ≤ β / 16 := by
          have : β ^ 3 ≤ β := by
            calc β ^ 3 = β ^ 2 * β := by ring
              _ ≤ 1 * β := mul_le_mul_of_nonneg_right (pow_le_one₀ hβ.le hβ1) hβ.le
              _ = β := one_mul β
          linarith
        have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ b0 / 2 * (n * N))
        linarith
      change b0 * τ / 2 * (n * N) ≤ _
      linarith
    · have h1 : (1 : ℝ) ≤ X.card := by exact_mod_cast card_pos.2 hX0
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ b0 * τ / 2 * (N * n ^ 3))
      have h3 : b0 * τ / 2 * (n * N) ≤ b0 * τ / 2 * (N * n ^ 3) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (le_self_pow₀ hn1 (by norm_num)) hN0.le
      change b0 * τ / 2 * (n * N) ≤ _
      linarith

/-- The local comparison for all partitions whose parts have at least `2 β n` vertices, with all three conclusions of Theorem 8.3:
few vertices change their part, the linear gain, and a gain of order `n ^ p` if `G` is not contained in the new odd 4-graph. -/
theorem local_parts_full {P β : ℝ} (hP : 1 ≤ P) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ (ε c C : ℝ) (n₀ : ℕ), 0 < ε ∧ 0 < c ∧ 0 < C ∧ ∀ p : ℝ, 1 ≤ p → p ≤ P → ∀ n ≥ n₀, ∀ (G : KGraph 4 (Fin n)) (A : Finset (Fin n)),
      G.IndepNbhds → 2 * β * n ≤ A.card → 2 * β * n ≤ (univ \ A).card → (dist G (odd 4 A) : ℝ) ≤ ε * (n : ℝ) ^ 4 →
        ∃ R : Finset (Fin n), ((symmDiff A R).card : ℝ) ≤ C * dist G (odd 4 A) / (n : ℝ) ^ 3 ∧
          c * (n : ℝ) ^ (p - 1) * (dist G (odd 4 R) : ℝ) ≤ (odd 4 R).S p - G.S p ∧
          (¬ G.edges ⊆ (odd 4 R).edges → c * (n : ℝ) ^ p ≤ (odd 4 R).S p - G.S p) := by
  have hP0 : 0 < P := by linarith
  set b0 := β ^ P with hb0
  have hb0' : 0 < b0 := Real.rpow_pos_of_pos hβ P
  set σ := b0 / (32 * P) with hσ
  have hσ0 : 0 < σ := by positivity
  set τ := σ ^ 3 / 96 with hτ
  have hτ0 : 0 < τ := by positivity
  set η := b0 * τ * β ^ 2 / (25 * P ^ 2) with hη
  have hη0 : 0 < η := by positivity
  set κ := b0 * τ / (24 * P ^ 3) with hκ
  have hκ0 : 0 < κ := by positivity
  set ε := min (η ^ 4 / 50) (min (τ ^ 2 / 2) (τ * κ * β / 4)) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (4 / σ + 4 / η + 4 / (κ * β))
  refine ⟨ε, b0 * τ / 2, 2 / τ, n₀, hε0, by positivity, by positivity, fun p hp hpP n hn G A hG hA hB hd => ?_⟩
  have hn' : 4 / σ + 4 / η + 4 / (κ * β) ≤ n := hn₀.trans (by exact_mod_cast hn)
  have p1 : 0 < 4 / σ := by positivity
  have p2 : 0 < 4 / η := by positivity
  have p3 : 0 < 4 / (κ * β) := by positivity
  have n1 : 4 ≤ σ * n := by rw [← div_le_iff₀' hσ0]; linarith
  have n2 : 4 ≤ η * n := by rw [← div_le_iff₀' hη0]; linarith
  have n3 : 4 ≤ κ * β * n := by rw [← div_le_iff₀' (by positivity)]; linarith
  have e1 : 50 * ε ≤ η ^ 4 := by have : ε ≤ η ^ 4 / 50 := min_le_left _ _; linarith
  have e2 : 2 * ε ≤ τ ^ 2 := by have : ε ≤ τ ^ 2 / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have e3 : 4 * ε ≤ τ * κ * β := by have : ε ≤ τ * κ * β / 4 := (min_le_right _ _).trans (min_le_right _ _); linarith
  have c1 : P * σ * 32 = b0 := by rw [hσ]; field_simp
  have c2 : 25 * P ^ 2 * η = b0 * τ * β ^ 2 := by rw [hη]; field_simp
  have c3 : 24 * P ^ 3 * κ = b0 * τ := by rw [hκ]; field_simp
  have hcard : ((Fintype.card (Fin n) : ℕ) : ℝ) = n := by rw [Fintype.card_fin]
  have hn0 : (0 : ℝ) < n := by
    have : 0 < σ * n := by linarith
    exact pos_of_mul_pos_right this hσ0.le
  have hsize : ∀ s : ℝ, s * (τ * (n : ℝ) ^ 3) ≤ 2 * dist G (odd 4 A) → s ≤ 2 / τ * dist G (odd 4 A) / (n : ℝ) ^ 3 := by
    intro s hs
    rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ hτ0]
    linarith
  rcases le_total (val p (univ \ A).card A.card (((univ \ A).card : ℝ) ^ (p - 1)) ((A.card : ℝ) ^ (p - 1)))
    (val p A.card (univ \ A).card ((A.card : ℝ) ^ (p - 1)) (((univ \ A).card : ℝ) ^ (p - 1))) with hV | hV
  · obtain ⟨R, h1, h2⟩ := local_aux hG A hcard hp hpP hβ hβ1 hb0 c1 hτ hη0 c2 hκ0 c3 e1 e2 e3 n1 n2 n3 hA hB hd hV
    exact ⟨R, hsize _ h1, h2⟩
  · have hAA : univ \ (univ \ A) = A := Finset.sdiff_sdiff_eq_self (subset_univ A)
    obtain ⟨R, h1, h2⟩ := local_aux hG (univ \ A) hcard hp hpP hβ hβ1 hb0 c1 hτ hη0 c2 hκ0 c3 e1 e2 e3 n1 n2 n3 hB
      (by rw [hAA]; exact hA) (by rw [odd4_compl]; exact hd) (by rw [hAA]; exact hV)
    have e4 : symmDiff A (univ \ R) = symmDiff (univ \ A) R := by
      ext v
      simp only [mem_symmDiff, mem_sdiff, mem_univ, true_and]
      tauto
    refine ⟨univ \ R, ?_, ?_⟩
    · rw [e4]; rw [odd4_compl] at h1; exact hsize _ h1
    · rw [odd4_compl]; exact h2

/-- The local comparison for all partitions whose parts have at least `2 β n` vertices. -/
theorem local_parts {P β : ℝ} (hP : 1 ≤ P) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ (ε c : ℝ) (n₀ : ℕ), 0 < ε ∧ 0 < c ∧ ∀ p : ℝ, 1 ≤ p → p ≤ P → ∀ n ≥ n₀, ∀ (G : KGraph 4 (Fin n)) (A : Finset (Fin n)),
      G.IndepNbhds → 2 * β * n ≤ A.card → 2 * β * n ≤ (univ \ A).card → (dist G (odd 4 A) : ℝ) ≤ ε * (n : ℝ) ^ 4 →
        ∃ R : Finset (Fin n), c * (n : ℝ) ^ (p - 1) * (dist G (odd 4 R) : ℝ) ≤ (odd 4 R).S p - G.S p := by
  obtain ⟨ε, c, C, n₀, hε, hc, -, h⟩ := local_parts_full hP hβ hβ1
  refine ⟨ε, c, n₀, hε, hc, fun p hp hpP n hn G A hG hA hB hd => ?_⟩
  obtain ⟨R, -, h2, -⟩ := h p hp hpP n hn G A hG hA hB hd
  exact ⟨R, h2⟩

/-- The maximiser of `F_{4,p}` in `[1/2, 1]` stays away from `1`, so both parts are large if `|A| / n` is close to it. -/
theorem parts_large {P : ℝ} (hP : 1 ≤ P) : ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ ∀ p : ℝ, 1 ≤ p → p ≤ P → ∀ n : ℕ, 1 ≤ n → ∀ A : Finset (Fin n),
    (∀ α : ℝ, α ∈ Set.Icc (1 / 2 : ℝ) 1 → F 4 p α = lam 4 p → |ratio A - α| ≤ β) → 2 * β * n ≤ A.card ∧ 2 * β * n ≤ (univ \ A).card := by
  have hE : 0 < Real.exp 1 := Real.exp_pos 1
  set β := 3 / (Real.exp 1 * (P + 3)) / 32 with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 / 32 := by
    have h1 : 1 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have h2 : 3 / (Real.exp 1 * (P + 3)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := mul_le_mul h1 (show 3 ≤ P + 3 by linarith) (by norm_num) hE.le
      linarith
    rw [hβ]; linarith
  refine ⟨β, hβ0, by linarith, fun p hp hpP n hn1 A hα => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hp0 : 0 < p := by linarith
  -- a maximiser in `[1/2, 1]`
  obtain ⟨α, hα1, hα2⟩ : ∃ α ∈ Set.Icc (1 / 2 : ℝ) 1, F 4 p α = lam 4 p := by
    obtain ⟨a, ha, haF⟩ := exists_F_eq_lam (k := 4) hp0
    rcases le_total (1 / 2) a with h1 | h1
    · exact ⟨a, ⟨h1, ha.2⟩, haF⟩
    · refine ⟨1 - a, ⟨by linarith, by linarith [ha.1]⟩, ?_⟩
      rw [F_symm (by decide) (by norm_num) hp0, haF]
  have h1 := hα α hα1 hα2
  have h2 : 4 * β ≤ 1 - α := by
    have hα0 : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα1.1], hα1.2⟩
    have h3 := b_ge (k := 4) (by norm_num) hp hα0 (by rw [hα2]; linarith [lam_pos (k := 4) (by norm_num) hp])
    have h4 := lam_ge (k := 4) (by norm_num) hp
    have h5 : 3 / (Real.exp 1 * (P + 3)) ≤ (((4 : ℕ) : ℝ) - 1) / (Real.exp 1 * (p + (4 : ℕ) - 1)) := by
      have e1 : (((4 : ℕ) : ℝ) - 1) = 3 := by norm_num
      have e2 : p + ((4 : ℕ) : ℝ) - 1 = p + 3 := by push_cast; ring
      rw [e1, e2]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hE.le)
    have h6 : 3 / (Real.exp 1 * (P + 3)) / 8 ≤ 1 - α := by
      refine le_trans ?_ h3
      have := h5.trans h4
      have e : (2 * ((4 : ℕ) : ℝ)) = 8 := by norm_num
      rw [e]; linarith
    rw [hβ]; linarith
  obtain ⟨h4, h5⟩ := abs_le.1 h1
  have hr : ratio A * n = A.card := by
    unfold ratio; rw [Fintype.card_fin]; field_simp
  have hAB : (A.card : ℝ) + (univ \ A).card = n := by
    have := card_sdiff_add_card_inter (univ : Finset (Fin n)) A
    rw [univ_inter, card_univ, Fintype.card_fin] at this
    exact_mod_cast (by omega : A.card + (univ \ A).card = n)
  constructor
  · rw [← hr]
    exact mul_le_mul_of_nonneg_right (by linarith [hα1.1]) hn0.le
  · have := mul_le_mul_of_nonneg_right (show ratio A ≤ 1 - 2 * β by linarith) hn0.le
    linarith

end Local

/-- Theorem 8.3, the linear gain. -/
theorem localFour : LocalFour := by
  intro P hP
  obtain ⟨β, hβ0, hβ1, hβ⟩ := parts_large hP
  obtain ⟨ε, c, n₀, hε, hc, h⟩ := local_parts hP hβ0 hβ1
  refine ⟨min ε β, c, n₀ + 1, lt_min hε hβ0, hc, fun p hp hpP n hn G A hG hα hd => ?_⟩
  obtain ⟨h1, h2⟩ := hβ p hp hpP n (by omega) A fun α h1 h2 => (hα α h1 h2).trans (min_le_right _ _)
  exact h p hp hpP n (by omega) G A hG h1 h2 (hd.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))

end Powers
