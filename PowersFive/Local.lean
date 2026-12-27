import PowersFive.Local.Close
import PowersFive.Local.MargBound
import PowersFive.Sizes.Mono

/-!
# Theorem 2.5 (local comparison) for 5-graphs, for all exponents in `[1, P]` at the same time

`localFive : LocalFive`. The proof uses the position of the maximiser of `F_{5,p}` only for the sizes of the two parts: `β n < |B| ≤ 0.335 n`, and
`|B| ≤ 0.255 n` or `p ≤ 2`. The version `local_parts_five` for such partitions has explicit constants `epsL P β`, `cL P β`, `CL P β`, and it holds for all
`n ≥ 6 / etaL P β`. For `localFive` one takes `β = (1 - α_P) / 2`, where `α_P` is the maximiser for `p = P`, and `ε = min (epsL P β) (min (β / 2) (1 / 1000))`.
The exceptional vertices are deleted at once (no cloning): they go to the part in which a vertex of the odd 5-graph contributes more.

* `Local/Basic.lean`: deletion, counts, missing 4-sets;
* `Local/CloseArith.lean`, `Local/Quad.lean`, `Local/Close.lean`: all links are close to the prescribed ones;
* `Local/MargArith.lean`, `Local/Marg.lean`, `Local/MargBound.lean`: the contribution of an exceptional vertex;
* `Local/Added.lean`: the contribution of a vertex in the odd 5-graph;
-/

namespace PowersFive.Local

open Finset Powers
open Powers.Local (rpow_eq_mul card_meet)

theorem mis_transfer {V : Type*} [Fintype V] [DecidableEq V] (G : KGraph 5 V) {A R X Y : Finset V} {j : ℕ} {v : V} (hv : v ∉ X)
    (hY : ∀ w, w ∉ X → w ∉ Y → (w ∈ R ↔ w ∈ A)) : mis (del G X) R X j v ≤ mis G A ∅ j v + Y.card * Fintype.card V ^ 3 := by
  refine le_trans (card_le_card (t := ((quad V).filter fun T => typ A T = j ∧ Disjoint T ∅ ∧ v ∉ T ∧ insert v T ∉ G.edges) ∪
    (((univ : Finset V).powersetCard (3 + 1)).filter fun T => ¬ Disjoint T Y)) fun T hT => ?_)
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_meet Y 3) _))
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_filter.1 hT
  by_cases hTY : Disjoint T Y
  · refine mem_union_left _ (mem_filter.2 ⟨h1, ?_, disjoint_empty_right _, h4, fun h6 => h5 (mem_del.2 ⟨h6, disjoint_insert_left.2 ⟨hv, h3⟩⟩)⟩)
    rw [← h2]
    unfold typ
    congr 1
    ext w
    simp only [mem_sdiff]
    constructor
    · exact fun h => ⟨h.1, fun h' => h.2 ((hY w (disjoint_left.1 h3 h.1) (disjoint_left.1 hTY h.1)).1 h')⟩
    · exact fun h => ⟨h.1, fun h' => h.2 ((hY w (disjoint_left.1 h3 h.1) (disjoint_left.1 hTY h.1)).2 h')⟩
  · exact mem_union_right _ (mem_filter.2 ⟨h1, hTY⟩)

theorem dist_del_le {V : Type*} [Fintype V] [DecidableEq V] (G H : KGraph 5 V) (X : Finset V) :
    dist G H ≤ dist (del G X) (del H X) + X.card * Fintype.card V ^ 4 := by
  refine le_trans (card_le_card (t := symmDiff (del G X).edges (del H X).edges ∪
    (((univ : Finset V).powersetCard (4 + 1)).filter fun T => ¬ Disjoint T X)) fun e he => ?_)
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_meet X 4) _))
  by_cases hX : Disjoint e X
  · refine mem_union_left _ ?_
    rcases mem_symmDiff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mem_symmDiff.2 (Or.inl ⟨mem_del.2 ⟨h1, hX⟩, fun h => h2 (mem_del.1 h).1⟩)
    · exact mem_symmDiff.2 (Or.inr ⟨mem_del.2 ⟨h1, hX⟩, fun h => h2 (mem_del.1 h).1⟩)
  · refine mem_union_right _ (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, hX⟩)
    rcases mem_symmDiff.1 he with h | h
    · exact G.card_eq e h.1
    · exact H.card_eq e h.1

/-! ## The constants -/

/-- Lower bound for `(|B| / n) ^ (p - 1)`. -/
noncomputable def bL (P β : ℝ) : ℝ := β ^ (P - 1)

noncomputable def sigL (P β : ℝ) : ℝ := bL P β * β / (400 * P)

/-- A vertex is exceptional if at least `tauL * n ^ 4` sets are missing in its link for either part. -/
noncomputable def tauL (P β : ℝ) : ℝ := sigL P β ^ 4 / 768

noncomputable def etaL (P β : ℝ) : ℝ := bL P β * tauL P β * β / (400 * P ^ 2)

/-- The distance (divided by `n ^ 5`) that is allowed in the local comparison. -/
noncomputable def epsL (P β : ℝ) : ℝ := etaL P β ^ 5 / 400

/-- The factor of the linear gain. -/
noncomputable def cL (P β : ℝ) : ℝ := bL P β * tauL P β / 4

/-- The factor in the number of vertices that change their part. -/
noncomputable def CL (P β : ℝ) : ℝ := 5 / tauL P β

theorem consts {P β : ℝ} (hP : 1 ≤ P) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    0 < bL P β ∧ bL P β ≤ 1 ∧ 0 < sigL P β ∧ 400 * P * sigL P β ≤ bL P β ∧ 400 * sigL P β ≤ β ∧ 0 < tauL P β ∧ 1000 * tauL P β ≤ β ∧
      1000 * tauL P β ≤ sigL P β ∧ 0 < etaL P β ∧ 400 * P ^ 2 * etaL P β = bL P β * tauL P β * β ∧ 400 * etaL P β ≤ tauL P β := by
  have hP0 : 0 < P := by linarith
  have b0 : 0 < bL P β := Real.rpow_pos_of_pos hβ _
  have b1 : bL P β ≤ 1 := Real.rpow_le_one hβ.le hβ1 (by linarith)
  have s0 : 0 < sigL P β := by unfold sigL; positivity
  have s1 : 400 * P * sigL P β = bL P β * β := by unfold sigL; field_simp
  have s2 : sigL P β ≤ P * sigL P β := le_mul_of_one_le_left s0.le hP
  have s3 : bL P β * β ≤ β := mul_le_of_le_one_left hβ.le b1
  have s4 : 400 * sigL P β ≤ β := by linarith
  have t0 : 0 < tauL P β := by unfold tauL; positivity
  have t1 : 1000 * tauL P β ≤ sigL P β := by
    have h1 : sigL P β ^ 3 ≤ (1 / 400) ^ 3 := pow_le_pow_left₀ s0.le (by linarith) 3
    have h2 := mul_le_mul_of_nonneg_left h1 s0.le
    have e : sigL P β ^ 4 = sigL P β * sigL P β ^ 3 := by ring
    unfold tauL; rw [e]; linarith
  have e0 : 0 < etaL P β := by unfold etaL; positivity
  have e1 : 400 * P ^ 2 * etaL P β = bL P β * tauL P β * β := by unfold etaL; field_simp
  refine ⟨b0, b1, s0, s1.trans_le (mul_le_of_le_one_right b0.le hβ1), s4, t0, by linarith, t1, e0, e1, ?_⟩
  have h1 : bL P β * tauL P β * β ≤ tauL P β := (mul_le_of_le_one_right (by positivity) hβ1).trans (mul_le_of_le_one_left t0.le b1)
  have h2 : etaL P β ≤ P ^ 2 * etaL P β := le_mul_of_one_le_left e0.le (one_le_pow₀ hP)
  linarith

/-! ## The comparison -/

/-- The exceptional vertices `X` go to the part in which a vertex contributes more. The vertices that satisfy `gA` or `gB` fit into the part `A` or `B`. -/
theorem place {V : Type*} [Fintype V] [DecidableEq V] {A X Y A' B' : Finset V} {gA gB : V → Prop} (mX : ∀ v, v ∈ X ↔ ¬ gA v ∧ ¬ gB v)
    (mY : ∀ v, v ∈ Y ↔ (v ∈ A ∧ ¬ gA v) ∨ (v ∉ A ∧ ¬ gB v)) (mA : ∀ v, v ∈ A' ↔ gA v ∧ (v ∈ A ∨ ¬ gB v)) (mB : ∀ v, v ∈ B' ↔ gB v ∧ (v ∉ A ∨ ¬ gA v))
    {p μ ν vA vB δ : ℝ} (hp : 1 ≤ p) (hμ : 0 < μ) (hν : 0 < ν) (hμ' : μ ≤ (A'.card : ℝ) - 3) (hν' : ν ≤ (B'.card : ℝ) - 3)
    (sc1 : vA - δ ≤ valA p μ ν (μ ^ (p - 1)) (ν ^ (p - 1))) (sc2 : vB - δ ≤ valB p μ ν (μ ^ (p - 1)) (ν ^ (p - 1))) :
    ∃ M, vA ≤ M ∧ vB ≤ M ∧ ∃ R : Finset V, R \ X = A' ∧ (univ \ R) \ X = B' ∧ symmDiff A R ⊆ Y ∧
      X.card * (M - δ) ≤ (odd 5 R).S p - (del (odd 5 R) X).S p := by
  have hp0 : p ≠ 0 := by linarith
  have hq : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
  rcases le_total vB vA with hV | hV
  · have hRX : (A' ∪ X) \ X = A' := by
      ext v; rw [mem_sdiff, mem_union, mA, mX]; tauto
    have hRc : univ \ (A' ∪ X) = B' := by
      ext v; rw [mem_sdiff, mem_union, mA, mX, mB]
      simp only [mem_univ, true_and]
      by_cases h1 : gA v <;> by_cases h2 : gB v <;> by_cases h3 : v ∈ A <;> simp [h1, h2, h3]
    have hRc' : (univ \ (A' ∪ X)) \ X = B' := by
      rw [hRc]; ext v; rw [mem_sdiff, mB, mX]; tauto
    refine ⟨vA, le_rfl, hV, A' ∪ X, hRX, hRc', fun v hv => ?_, ?_⟩
    · rw [mem_symmDiff, mem_union, mA, mX] at hv
      rw [mY]
      by_cases h1 : gA v <;> by_cases h2 : gB v <;> by_cases h3 : v ∈ A <;> simp [h1, h2, h3] at hv ⊢
    · have h1 : (A' ∪ X).card = A'.card + X.card := card_union_of_disjoint (disjoint_left.2 fun v h2 h3 => ((mX v).1 h3).1 ((mA v).1 h2).1)
      rw [S_odd_eq _ hp0, S_del_odd _ _ hp0, hRc', hRX, hRc, h1]
      exact (mul_le_mul_of_nonneg_left sc1 hq).trans (added_A X.card hp hμ hν hμ' hν')
  · have hRX : A' \ X = A' := by
      ext v; rw [mem_sdiff, mA, mX]; tauto
    have hRc : univ \ A' = B' ∪ X := by
      ext v; rw [mem_sdiff, mem_union, mA, mX, mB]
      simp only [mem_univ, true_and]
      by_cases h1 : gA v <;> by_cases h2 : gB v <;> by_cases h3 : v ∈ A <;> simp [h1, h2, h3]
    have hRc' : (univ \ A') \ X = B' := by
      rw [hRc]; ext v; rw [mem_sdiff, mem_union, mB, mX]; tauto
    refine ⟨vB, hV, le_rfl, A', hRX, hRc', fun v hv => ?_, ?_⟩
    · rw [mem_symmDiff, mA] at hv
      rw [mY]
      by_cases h1 : gA v <;> by_cases h2 : gB v <;> by_cases h3 : v ∈ A <;> simp [h1, h2, h3] at hv ⊢
    · have h1 : (B' ∪ X).card = B'.card + X.card := card_union_of_disjoint (disjoint_left.2 fun v h2 h3 => ((mX v).1 h3).2 ((mB v).1 h2).1)
      rw [S_odd_eq _ hp0, S_del_odd _ _ hp0, hRc', hRX, hRc, h1]
      exact (mul_le_mul_of_nonneg_left sc2 hq).trans (added_B X.card hp hμ hν hμ' hν')

/-- Few vertices change their part. -/
theorem card_change {V : Type*} [Fintype V] [DecidableEq V] (G : KGraph 5 V) (A : Finset V) {Y : Finset V} {t : ℝ} (ht : 0 ≤ t)
    (mY : ∀ v ∈ Y, (v ∈ A ∧ ¬ (mis G A ∅ 1 v : ℝ) ≤ t) ∨ (v ∉ A ∧ ¬ (mis G A ∅ 0 v : ℝ) ≤ t)) : (Y.card : ℝ) * t ≤ 5 * dist G (odd 5 A) := by
  classical
  have h1 : ((A.filter fun v => ¬ (mis G A ∅ 1 v : ℝ) ≤ t).card : ℝ) * t ≤ 4 * dist G (odd 5 A) := by
    have h2 : ∀ v ∈ A.filter (fun v => ¬ (mis G A ∅ 1 v : ℝ) ≤ t), t ≤ (mis G A ∅ 1 v : ℝ) := fun v hv => (not_le.1 (mem_filter.1 hv).2).le
    have h3 := card_nsmul_le_sum _ _ _ h2
    rw [nsmul_eq_mul] at h3
    have h4 := (sum_le_sum_of_subset (f := fun v => mis G A ∅ 1 v) (filter_subset (fun v => ¬ (mis G A ∅ 1 v : ℝ) ≤ t) A)).trans (sum_mis_A G A)
    exact h3.trans (by exact_mod_cast h4)
  have h1' : (((univ \ A).filter fun v => ¬ (mis G A ∅ 0 v : ℝ) ≤ t).card : ℝ) * t ≤ dist G (odd 5 A) := by
    have h2 : ∀ v ∈ (univ \ A).filter (fun v => ¬ (mis G A ∅ 0 v : ℝ) ≤ t), t ≤ (mis G A ∅ 0 v : ℝ) := fun v hv =>
      (not_le.1 (mem_filter.1 hv).2).le
    have h3 := card_nsmul_le_sum _ _ _ h2
    rw [nsmul_eq_mul] at h3
    have h4 := (sum_le_sum_of_subset (f := fun v => mis G A ∅ 0 v) (filter_subset (fun v => ¬ (mis G A ∅ 0 v : ℝ) ≤ t) (univ \ A))).trans
      (sum_mis_B G A)
    exact h3.trans (by exact_mod_cast h4)
  have h5 : (Y.card : ℝ) ≤ (A.filter fun v => ¬ (mis G A ∅ 1 v : ℝ) ≤ t).card + ((univ \ A).filter fun v => ¬ (mis G A ∅ 0 v : ℝ) ≤ t).card := by
    rw [← Nat.cast_add]
    refine Nat.cast_le.2 (le_trans (card_le_card fun v hv => ?_) (card_union_le _ _))
    rcases mY v hv with h | h
    · exact mem_union_left _ (mem_filter.2 h)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, h.1⟩, h.2⟩)
  have h6 := mul_le_mul_of_nonneg_right h5 ht
  linarith only [h1, h1', h6]

set_option maxHeartbeats 1000000 in
theorem local_aux {V : Type} [Fintype V] [DecidableEq V] {G : KGraph 5 V} (hG : G.IndepNbhds) (A : Finset V) {n p P β b0 σ τ η κ : ℝ}
    (hn : ((Fintype.card V : ℕ) : ℝ) = n) (hp : 1 ≤ p) (hpP : p ≤ P) (hβ : 0 < β) (hβ1 : β ≤ 1) (hb0 : b0 = bL P β) (hσ : σ = sigL P β)
    (hτ : τ = tauL P β) (hη : η = etaL P β) (hκ : κ = b0 * τ / (32 * P ^ 2)) (hnη : 6 ≤ η * n)
    (hB : 101 / 100 * β * n ≤ (univ \ A).card) (hB' : ((univ \ A).card : ℝ) ≤ 335 / 1000 * n) (hs : ((univ \ A).card : ℝ) ≤ 255 / 1000 * n ∨ p ≤ 2)
    (hd : 400 * (dist G (odd 5 A) : ℝ) ≤ η ^ 5 * n ^ 5) :
    ∃ R : Finset V, ((symmDiff A R).card : ℝ) * (τ * n ^ 4) ≤ 5 * dist G (odd 5 A) ∧
      b0 * τ / 4 * n ^ (p - 1) * (dist G (odd 5 R) : ℝ) ≤ (odd 5 R).S p - G.S p ∧
      (¬ G.edges ⊆ (odd 5 R).edges → b0 * τ / 4 * n ^ p ≤ (odd 5 R).S p - G.S p) := by
  classical
  -- constants
  have hP : 1 ≤ P := hp.trans hpP
  obtain ⟨b0', b1, σ0, σ1, σ2, τ0, τ1, τ2, η0, η1, η2⟩ := consts hP hβ hβ1
  rw [← hb0] at b0' b1 σ1 η1
  rw [← hσ] at σ0 σ1 σ2 τ2
  rw [← hτ] at τ0 τ1 τ2 η1 η2
  rw [← hη] at η0 η1 η2
  have hτσ : 2 * τ = σ ^ 4 / 384 := by rw [hτ, hσ]; unfold tauL; ring
  have hη400 : 400 * η ≤ 1 := by linarith
  have hn0 : 0 < n := pos_of_mul_pos_right (by linarith : 0 < η * n) η0.le
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP
  have hκ' : 32 * P ^ 2 * κ = b0 * τ := by rw [hκ]; field_simp
  have hκ1 : κ ≤ 1 / 1000 := by
    have h1 : κ ≤ P ^ 2 * κ := le_mul_of_one_le_left hκ0.le hP2
    have h2 : b0 * τ ≤ τ := mul_le_of_le_one_left τ0.le b1
    linarith
  have hκη : κ * β = 25 / 2 * η := by
    have h1 : 32 * P ^ 2 * (κ * β) = 32 * P ^ 2 * (25 / 2 * η) := by
      calc 32 * P ^ 2 * (κ * β) = 32 * P ^ 2 * κ * β := by ring
        _ = 400 * P ^ 2 * η := by rw [hκ', η1]
        _ = 32 * P ^ 2 * (25 / 2 * η) := by ring
    exact mul_left_cancel₀ (by positivity) h1
  have hσn : 1000 ≤ σ * n := by
    have h1 := mul_le_mul_of_nonneg_right η2 hn0.le
    have h2 := mul_le_mul_of_nonneg_right τ2 hn0.le
    linarith
  set N := n ^ (p - 1) with hN
  have hN0 : 0 < N := Real.rpow_pos_of_pos hn0 _
  set D : ℝ := (dist G (odd 5 A) : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  -- the new partition
  let gA : V → Prop := fun v => (mis G A ∅ 1 v : ℝ) ≤ τ * n ^ 4
  let gB : V → Prop := fun v => (mis G A ∅ 0 v : ℝ) ≤ τ * n ^ 4
  set X : Finset V := univ.filter fun v => ¬ gA v ∧ ¬ gB v with hX
  set Y : Finset V := univ.filter fun v => (v ∈ A ∧ ¬ gA v) ∨ (v ∉ A ∧ ¬ gB v) with hY
  set A' : Finset V := univ.filter fun v => gA v ∧ (v ∈ A ∨ ¬ gB v) with hA'
  set B' : Finset V := univ.filter fun v => gB v ∧ (v ∉ A ∨ ¬ gA v) with hB''
  have mX : ∀ v, v ∈ X ↔ ¬ gA v ∧ ¬ gB v := fun v => by simp [hX]
  have mY : ∀ v, v ∈ Y ↔ (v ∈ A ∧ ¬ gA v) ∨ (v ∉ A ∧ ¬ gB v) := fun v => by simp [hY]
  have mA : ∀ v, v ∈ A' ↔ gA v ∧ (v ∈ A ∨ ¬ gB v) := fun v => by simp [hA']
  have mB : ∀ v, v ∈ B' ↔ gB v ∧ (v ∉ A ∨ ¬ gA v) := fun v => by simp [hB'']
  -- few vertices change
  have hY0 : (Y.card : ℝ) * (τ * n ^ 4) ≤ 5 * D := card_change G A (by positivity) fun v hv => (mY v).1 hv
  -- `|Y| ≤ η n`
  have hY1 : (Y.card : ℝ) ≤ η * n := by
    have h1 : 5 * D ≤ η * n * (τ * n ^ 4) := by
      have h2 : η ^ 5 ≤ η * τ := by
        have h3 : η ^ 4 ≤ η := by
          calc η ^ 4 ≤ η ^ 1 := pow_le_pow_of_le_one η0.le (by linarith) (by norm_num)
            _ = η := pow_one η
        calc η ^ 5 = η * η ^ 4 := by ring
          _ ≤ η * τ := mul_le_mul_of_nonneg_left (by linarith) η0.le
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ n ^ 5)
      have e : η * n * (τ * n ^ 4) = η * τ * n ^ 5 := by ring
      rw [e]; linarith only [h3, hd, hD0]
    exact le_of_mul_le_mul_right (hY0.trans h1) (by positivity)
  have hYτ : (Y.card : ℝ) ≤ τ * n := hY1.trans (mul_le_mul_of_nonneg_right (by linarith) hn0.le)
  have hYβ : (Y.card : ℝ) ≤ β / 1000 * n := hYτ.trans (mul_le_mul_of_nonneg_right (by linarith) hn0.le)
  have hYn : (Y.card : ℝ) ≤ 1 / 1000 * n := hYβ.trans (mul_le_mul_of_nonneg_right (by linarith) hn0.le)
  have hYκ : (Y.card : ℝ) + 3 ≤ κ * (β * n) := by
    have e : κ * (β * n) = κ * β * n := by ring
    rw [e, hκη]; linarith only [hY1, hnη]
  -- the sizes
  have hAB : (A.card : ℝ) + (univ \ A).card = n := by
    have := card_sdiff_add_card_inter (univ : Finset V) A
    rw [univ_inter, card_univ] at this
    rw [← hn]; exact_mod_cast (by omega : A.card + (univ \ A).card = Fintype.card V)
  have cA : (A.card : ℝ) ≤ A'.card + Y.card := by
    rw [← Nat.cast_add]
    refine Nat.cast_le.2 (le_trans (card_le_card fun v hv => ?_) (card_union_le _ _))
    rw [mem_union, mA, mY]; tauto
  have cB : ((univ \ A).card : ℝ) ≤ B'.card + Y.card := by
    rw [← Nat.cast_add]
    refine Nat.cast_le.2 (le_trans (card_le_card fun v hv => ?_) (card_union_le _ _))
    have := (mem_sdiff.1 hv).2
    rw [mem_union, mB, mY]; tauto
  have cB' : (B'.card : ℝ) ≤ (univ \ A).card + Y.card := by
    rw [← Nat.cast_add]
    refine Nat.cast_le.2 (le_trans (card_le_card fun v hv => ?_) (card_union_le _ _))
    rw [mB] at hv
    rw [mem_union, mem_sdiff, mY]
    have := mem_univ v
    tauto
  have hβn : 0 < β * n := by positivity
  have hm0 : 0 < (A.card : ℝ) := by linarith
  have hl0 : 0 < ((univ \ A).card : ℝ) := by linarith
  have hmn : (A.card : ℝ) ≤ n := by linarith
  have hln : ((univ \ A).card : ℝ) ≤ n := by linarith
  have hlm : ((univ \ A).card : ℝ) ≤ A.card := by linarith
  have hr : 0 ≤ p - 1 := by linarith
  have powB : ∀ l : ℝ, β * n ≤ l → b0 * N ≤ l ^ (p - 1) := by
    intro l hl
    refine le_trans ?_ (Real.rpow_le_rpow hβn.le hl hr)
    rw [Real.mul_rpow hβ.le hn0.le]
    refine mul_le_mul_of_nonneg_right ?_ hN0.le
    rw [hb0]; exact Real.rpow_le_rpow_of_exponent_ge hβ hβ1 (by linarith)
  -- the exceptional vertices in the odd 5-graph
  set vA := valA p A.card (univ \ A).card ((A.card : ℝ) ^ (p - 1)) (((univ \ A).card : ℝ) ^ (p - 1)) with hvA
  set vB := valB p A.card (univ \ A).card ((A.card : ℝ) ^ (p - 1)) (((univ \ A).card : ℝ) ^ (p - 1)) with hvB
  obtain ⟨sc1, sc2⟩ := val_scale hp hpP hn0 hm0 hl0 hmn hln hκ0.le (by linarith : κ < 1)
  have e : 8 * P ^ 2 * κ * (n ^ (p - 1) * n ^ 4) = b0 * τ / 4 * (N * n ^ 4) := by rw [← hκ', hN]; ring
  rw [e] at sc1 sc2
  have hμ' : (1 - κ) * (A.card : ℝ) ≤ (A'.card : ℝ) - 3 := by
    have := mul_le_mul_of_nonneg_left (show β * n ≤ A.card by linarith) hκ0.le
    linarith only [this, hYκ, cA]
  have hν' : (1 - κ) * ((univ \ A).card : ℝ) ≤ (B'.card : ℝ) - 3 := by
    have := mul_le_mul_of_nonneg_left (show β * n ≤ (univ \ A).card by linarith) hκ0.le
    linarith only [this, hYκ, cB]
  obtain ⟨M, hMA, hMB, R, hRX, hRc, hRs, hadd⟩ := place mX mY mA mB hp (mul_pos (by linarith) hm0) (mul_pos (by linarith) hl0) hμ' hν' sc1 sc2
  -- links without the exceptional vertices
  have hYR : ∀ w, w ∉ X → w ∉ Y → (w ∈ R ↔ w ∈ A) := by
    intro w _ h2
    have h3 : w ∉ symmDiff A R := fun h => h2 (hRs h)
    rw [mem_symmDiff] at h3
    tauto
  have hmis : ∀ j : ℕ, ∀ v ∉ X, (mis G A ∅ j v : ℝ) ≤ τ * n ^ 4 → (mis (del G X) R X j v : ℝ) ≤ σ ^ 4 / 384 * n ^ 4 := by
    intro j v hv hm
    have h1 : (mis (del G X) R X j v : ℝ) ≤ mis G A ∅ j v + Y.card * n ^ 3 := by
      rw [← hn]; exact_mod_cast mis_transfer G hv hYR
    have h2 := mul_le_mul_of_nonneg_right hYτ (by positivity : 0 ≤ n ^ 3)
    have e : τ * n * n ^ 3 = τ * n ^ 4 := by ring
    rw [← hτσ]; linarith only [h1, h2, e, hm]
  have H1 : ∀ v ∈ R \ X, (mis (del G X) R X 1 v : ℝ) ≤ σ ^ 4 / 384 * n ^ 4 := fun v hv =>
    hmis 1 v (mem_sdiff.1 hv).2 ((mA v).1 (hRX ▸ hv)).1
  have H2 : ∀ v ∈ (univ \ R) \ X, (mis (del G X) R X 0 v : ℝ) ≤ σ ^ 4 / 384 * n ^ 4 := fun v hv =>
    hmis 0 v (mem_sdiff.1 hv).2 ((mB v).1 (hRc ▸ hv)).1
  obtain ⟨hclose, hclose'⟩ := close_case_full (β := β) (del_indep hG X) (fun e he => (mem_del.1 he).2) hn hp hpP σ0 σ1 b1 (by linarith) hσn
    (by rw [hRX]; linarith only [cA, hYn, hAB, hB', hn0]) (by rw [hRc]; linarith only [cB, hYβ, hB, hβn])
    (by rw [hRX, hRc]; linarith only [cA, cB', hYn, hAB, hB', hn0])
    (by
      rw [hRX, hRc]
      rcases hs with hs | hs
      · left; linarith only [cA, cB', hYn, hAB, hs, hn0]
      · exact Or.inr hs)
    (powB _ (by rw [hRc]; linarith only [cB, hYβ, hB, hβn])) H1 H2
  -- the exceptional vertices in `G`
  have hdel := S_del_le G hp X
  have hmarg : ∑ x ∈ X, marg G p x ≤ X.card * (M - b0 * τ / 2 * (N * n ^ 4)) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x hx => ?_
    obtain ⟨h1, h2⟩ := (mX x).1 hx
    exact marg_bound hG A x hn hp hpP hβ hβ1 b0' b1 η0 τ0 (by linarith) η1.le hnη hd (by linarith) hlm (powB _ (by linarith)) (not_le.1 h2).le
      (not_le.1 h1).le hMA hMB
  -- all together
  have key : X.card * (b0 * τ / 4 * (N * n ^ 4)) + b0 / 50 * N * dist (del G X) (del (odd 5 R) X) ≤ (odd 5 R).S p - G.S p := by
    linarith only [hdel, hmarg, hadd, hclose]
  have hτ2 : b0 * τ / 4 ≤ b0 / 400 := by
    have := mul_le_mul_of_nonneg_left (show τ ≤ 1 / 1000 by linarith) b0'.le
    linarith only [this, b0']
  refine ⟨R, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card hRs)) (by positivity)).trans hY0
  · have hdist : (dist G (odd 5 R) : ℝ) ≤ dist (del G X) (del (odd 5 R) X) + X.card * n ^ 4 := by
      rw [← hn]; exact_mod_cast dist_del_le G (odd 5 R) X
    have h1 := mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ b0 * τ / 4 * N)
    have h2 : b0 * τ / 4 * N * (dist (del G X) (del (odd 5 R) X) : ℝ) ≤ b0 / 50 * N * dist (del G X) (del (odd 5 R) X) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hN0.le) (Nat.cast_nonneg _)
    linarith only [h1, h2, key]
  · intro hsub
    rw [rpow_eq_mul hn0.le hp]
    have hn1 : 1 ≤ n := by
      have h1 : η * n ≤ 1 * n := mul_le_mul_of_nonneg_right (by linarith) hn0.le
      linarith
    have q0 : 0 ≤ (X.card : ℝ) * (b0 * τ / 4 * (N * n ^ 4)) := by positivity
    have q1 : 0 ≤ b0 / 50 * N * (dist (del G X) (del (odd 5 R) X) : ℝ) := by positivity
    rcases X.eq_empty_or_nonempty with hX0 | hX0
    · -- no exceptional vertex
      obtain ⟨e', he, he'⟩ := not_subset.1 hsub
      have h1 := hclose' ⟨e', mem_del.2 ⟨he, by rw [hX0]; exact disjoint_empty_right _⟩, fun h => he' (mem_del.1 h).1⟩
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ b0 / 50 * N)
      have h3 := mul_le_mul_of_nonneg_right hτ2 (by positivity : 0 ≤ n * N)
      change b0 * τ / 4 * (n * N) ≤ _
      linarith only [h2, h3, key, q0]
    · have h1 : (1 : ℝ) ≤ X.card := by exact_mod_cast card_pos.2 hX0
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ b0 * τ / 4 * (N * n ^ 4))
      have h3 : b0 * τ / 4 * (n * N) ≤ b0 * τ / 4 * (N * n ^ 4) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (le_self_pow₀ hn1 (by norm_num)) hN0.le
      change b0 * τ / 4 * (n * N) ≤ _
      linarith only [h1, h2, h3, key, q1]

/-- The local comparison with explicit constants, for all partitions whose smaller part has more than `β n` and at most `0.335 n` vertices, and at most
`0.255 n` if `p > 2`: few vertices change their part, the linear gain, and a gain of order `n ^ p` if `G` is not contained in the new odd 5-graph. -/
theorem local_parts_five {p P β : ℝ} (hp : 1 ≤ p) (hpP : p ≤ P) (hβ : 0 < β) (hβ1 : β ≤ 1) {n : ℕ} (hn : 6 ≤ etaL P β * n) {G : KGraph 5 (Fin n)}
    (hG : G.IndepNbhds) (A : Finset (Fin n)) (hB : 101 / 100 * β * n ≤ (univ \ A).card) (hB' : ((univ \ A).card : ℝ) ≤ 335 / 1000 * n)
    (hs : ((univ \ A).card : ℝ) ≤ 255 / 1000 * n ∨ p ≤ 2) (hd : (dist G (odd 5 A) : ℝ) ≤ epsL P β * (n : ℝ) ^ 5) :
    ∃ R : Finset (Fin n), ((symmDiff A R).card : ℝ) ≤ CL P β * dist G (odd 5 A) / (n : ℝ) ^ 4 ∧
      cL P β * (n : ℝ) ^ (p - 1) * (dist G (odd 5 R) : ℝ) ≤ (odd 5 R).S p - G.S p ∧
      (¬ G.edges ⊆ (odd 5 R).edges → cL P β * (n : ℝ) ^ p ≤ (odd 5 R).S p - G.S p) := by
  obtain ⟨-, -, -, -, -, τ0, -, -, η0, -, -⟩ := consts (hp.trans hpP) hβ hβ1
  have hn0 : (0 : ℝ) < n := pos_of_mul_pos_right (by linarith : 0 < etaL P β * n) η0.le
  obtain ⟨R, h1, h2⟩ := local_aux hG A (n := n) (by rw [Fintype.card_fin]) hp hpP hβ hβ1 rfl rfl rfl rfl rfl hn hB hB' hs
    (by unfold epsL at hd; linarith)
  refine ⟨R, ?_, h2⟩
  unfold CL
  rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ τ0]
  linarith

theorem exists_isSplit : ∃ α : ℝ → ℝ, IsSplit α := by
  have hch : ∀ p : ℝ, ∃ a : ℝ, 1 ≤ p → a ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ a' ∈ Set.Icc (0 : ℝ) 1, F 5 p a' ≤ F 5 p a := by
    intro p
    by_cases h : 1 ≤ p
    · obtain ⟨a, ha, -⟩ := splitFive.1 p h
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose α hα using hch
  exact ⟨α, hα⟩

/-- The sizes of the two parts if `|A| / n` is close to the maximiser. -/
theorem parts_five {α : ℝ → ℝ} (hα : IsSplit α) {p P β ε : ℝ} (hp : 1 ≤ p) (hpP : p ≤ P) (hβ : α P + ε + 101 / 100 * β ≤ 1) (hε : ε ≤ 1 / 1000)
    {n : ℕ} (hn : 1 ≤ n) (A : Finset (Fin n)) (hA : ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 → F 5 p α = lam 5 p → |ratio A - α| ≤ ε) :
    101 / 100 * β * n ≤ (univ \ A).card ∧ ((univ \ A).card : ℝ) ≤ 335 / 1000 * n ∧ (((univ \ A).card : ℝ) ≤ 255 / 1000 * n ∨ p ≤ 2) := by
  obtain ⟨-, -, -, h34, hmono, hb⟩ := splitFive.2 α hα
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hmax : F 5 p (α p) = lam 5 p := by
    obtain ⟨a, ha, haF⟩ := exists_F_eq_lam (k := 5) (by linarith : 0 < p)
    exact le_antisymm (F_le_lam (by linarith) (hα p hp).1) (haF ▸ (hα p hp).2 a ha)
  obtain ⟨h4, h5⟩ := abs_le.1 (hA (α p) (hα p hp).1 hmax)
  have hαP : α p ≤ α P := hmono.monotoneOn (Set.mem_Ici.2 hp) (Set.mem_Ici.2 (hp.trans hpP)) hpP
  have h23 := (hb p hp).1
  have hr : ratio A * n = A.card := by
    unfold ratio; rw [Fintype.card_fin]; field_simp
  have hAB : (A.card : ℝ) + (univ \ A).card = n := by
    have := card_sdiff_add_card_inter (univ : Finset (Fin n)) A
    rw [univ_inter, card_univ, Fintype.card_fin] at this
    exact_mod_cast (by omega : A.card + (univ \ A).card = n)
  have hB : ((univ \ A).card : ℝ) = (1 - ratio A) * n := by linarith
  rw [hB]
  refine ⟨mul_le_mul_of_nonneg_right (by linarith) hn0.le, mul_le_mul_of_nonneg_right (by linarith) hn0.le, ?_⟩
  rcases le_total p 2 with h | h
  · exact Or.inr h
  · have := h34 p (by linarith)
    exact Or.inl (mul_le_mul_of_nonneg_right (by linarith) hn0.le)

end PowersFive.Local

namespace PowersFive

open Powers Local

/-- Theorem 2.5. -/
theorem localFive : LocalFive := by
  intro P hP
  obtain ⟨α, hα⟩ := exists_isSplit
  have hα1 := ((splitFive.2 α hα).2.2.2.2.2 P hP).2.1
  have hα0 := ((splitFive.2 α hα).2.2.2.2.2 P hP).1
  obtain ⟨β, hβe⟩ : ∃ β, β = (1 - α P) / 2 := ⟨_, rfl⟩
  have hβ : 0 < β := by linarith
  have hβ1 : β ≤ 1 := by linarith
  obtain ⟨b0, -, -, -, -, τ0, -, -, η0, -, -⟩ := consts hP hβ hβ1
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (6 / etaL P β)
  have e0 : 0 < epsL P β := by unfold epsL; positivity
  refine ⟨min (epsL P β) (min (β / 2) (1 / 1000)), cL P β, CL P β, n₀ + 1, lt_min e0 (lt_min (by linarith) (by norm_num)), by unfold cL; positivity,
    by unfold CL; positivity, fun p hp hpP n hn G A hG hA hd => ?_⟩
  have m1 : min (epsL P β) (min (β / 2) (1 / 1000)) ≤ β / 2 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨h1, h2, h3⟩ := parts_five hα hp hpP (β := β) (by linarith) ((min_le_right _ _).trans (min_le_right _ _)) (by omega) A hA
  refine local_parts_five hp hpP hβ hβ1 ?_ hG A h1 h2 h3 (hd.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))
  rw [← div_le_iff₀' η0]
  exact hn₀.trans (by exact_mod_cast (by omega : n₀ ≤ n))

end PowersFive
