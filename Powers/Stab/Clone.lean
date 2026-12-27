import Powers.Stab.Edges

/-!
# Deleting and cloning vertices

`gain G p z` is the derivative of `S_p` with respect to the number of copies of `z`. As `S_p` is convex in that number, `gain` bounds the loss
when `z` is deleted from above and the gain when copies are added from below. The sum of all gains is exactly `(k - 1 + p) S_p`. So in a best
`k`-graph on `n + 1` vertices every gain is at least `(k - 1 + p) M(n) / n`, where `M(n)` is the maximum for `n` vertices. This holds for all `p ≥ 1`
(the paper compares with a clone of a best vertex and needs `p ≥ 2`).
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Powers.Stab

open Finset

variable {k : ℕ} {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The derivative of `S_p` with respect to the number of copies of `z`. -/
noncomputable def gain (G : KGraph k V) (p : ℝ) (z : V) : ℝ :=
  ∑ T ∈ (univ : Finset V).powersetCard (k - 1),
    ((if z ∈ T then ((G.nbhd T).card : ℝ) ^ p else 0) + if z ∈ G.nbhd T then p * ((G.nbhd T).card : ℝ) ^ (p - 1) else 0)

theorem sum_gain (G : KGraph k V) (hk : 1 ≤ k) {p : ℝ} (hp : 1 ≤ p) : ∑ z, gain G p z = ((k : ℝ) - 1 + p) * G.S p := by
  unfold gain KGraph.S
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  have hT' := (mem_powersetCard.1 hT).2
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, filter_mem_eq_inter, filter_mem_eq_inter, univ_inter, univ_inter,
    hT', nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hk, Nat.cast_one]
  have := mul_rpow_sub_one (Nat.cast_nonneg (α := ℝ) (G.nbhd T).card) hp
  rw [← this]; ring

/-- The sum over the image of an injective map. -/
theorem sum_inj_le {ι κ : Type*} {s : Finset ι} {t : Finset κ} (φ : ι → κ) (F : κ → ℝ) (h1 : ∀ x ∈ s, φ x ∈ t)
    (h2 : ∀ x ∈ s, ∀ y ∈ s, φ x = φ y → x = y) (h3 : ∀ y, 0 ≤ F y) : ∑ x ∈ s, F (φ x) ≤ ∑ y ∈ t, F y := by
  classical
  rw [← sum_image (f := F) (g := φ) h2]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 h1) fun y _ _ => h3 y

/-! ## Deletion -/

theorem delete_ge (G : KGraph k V) (hk : 1 ≤ k) {p : ℝ} (hp : 1 ≤ p) (z : V) (f : W → V) (hf : Function.Injective f)
    (hr : ∀ v, v ≠ z → ∃ w, f w = v) (hz : ∀ w, f w ≠ z) : G.S p - gain G p z ≤ (G.pull f).S p := by
  classical
  have h1 : G.S p - gain G p z ≤ ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter (fun T => z ∉ T), (((G.nbhd T).erase z).card : ℝ) ^ p := by
    unfold gain KGraph.S
    rw [← sum_sub_distrib, sum_filter]
    refine sum_le_sum fun T _ => ?_
    by_cases hzT : z ∈ T
    · rw [if_pos hzT, if_neg (not_not.2 hzT)]
      have : (0 : ℝ) ≤ if z ∈ G.nbhd T then p * ((G.nbhd T).card : ℝ) ^ (p - 1) else 0 := by
        split_ifs
        · have := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (G.nbhd T).card) (p - 1); positivity
        · exact le_rfl
      linarith
    · rw [if_neg hzT, if_pos hzT]
      by_cases hN : z ∈ G.nbhd T
      · rw [if_pos hN, card_erase_of_mem hN]
        have h1 : 1 ≤ (G.nbhd T).card := card_pos.2 ⟨z, hN⟩
        rw [Nat.cast_sub h1, Nat.cast_one]
        have h1' : (1 : ℝ) ≤ (G.nbhd T).card := by exact_mod_cast h1
        have := rpow_sub_le (u := ((G.nbhd T).card : ℝ)) (v := (G.nbhd T).card - 1) (by linarith) (by linarith) hp
        linarith
      · rw [if_neg hN, erase_eq_of_notMem hN]; linarith
  refine h1.trans ?_
  unfold KGraph.S
  -- a set without `z` is the image of its preimage
  have himg : ∀ T : Finset V, z ∉ T → (univ.filter fun w => f w ∈ T).image f = T := by
    intro T hT
    ext v
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hv
      obtain ⟨w, rfl⟩ := hr v fun h => hT (h ▸ hv)
      exact ⟨w, hv, rfl⟩
  have hcard : ∀ T : Finset V, z ∉ T → (univ.filter fun w => f w ∈ T).card = T.card := fun T hT => by
    conv_rhs => rw [← himg T hT]
    rw [card_image_of_injective _ hf]
  refine le_trans (sum_le_sum fun T hT => ?_) (sum_inj_le (fun T => univ.filter fun w => f w ∈ T) (fun T => (((G.pull f).nbhd T).card : ℝ) ^ p)
    ?_ ?_ fun T => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · obtain ⟨hT, hzT⟩ := mem_filter.1 hT
    have hTc := card_pred hk hT
    refine le_of_eq ?_
    rw [nbhd_pull G f (by rw [hcard T hzT, hTc]) (by rw [himg T hzT, hcard T hzT]), himg T hzT]
    congr 2
    rw [← hcard _ (notMem_erase z (G.nbhd T))]
    congr 1
    ext w
    simp [hz w]
  · intro T hT
    obtain ⟨hT, hzT⟩ := mem_filter.1 hT
    exact mem_powersetCard.2 ⟨subset_univ _, by rw [hcard T hzT, (mem_powersetCard.1 hT).2]⟩
  · intro T hT T' hT' h
    rw [← himg T (mem_filter.1 hT).2, ← himg T' (mem_filter.1 hT').2, h]

/-! ## Cloning -/

/-- The map that sends `m` new vertices to `z`. -/
def cl (z : V) (m : ℕ) : V ⊕ Fin m → V := Sum.elim id fun _ => z

/-- The copies of `V` in the new vertex set: `z` is replaced by one of the new vertices. -/
def emb (z : V) {m : ℕ} (i : Fin m) (v : V) : V ⊕ Fin m := if v = z then Sum.inr i else Sum.inl v

theorem cl_emb (z : V) {m : ℕ} (i : Fin m) (v : V) : cl z m (emb z i v) = v := by
  unfold emb; split_ifs with h
  · exact h.symm
  · rfl

theorem emb_inj (z : V) {m : ℕ} (i : Fin m) : Function.Injective (emb z i) := fun v w h => by
  rw [← cl_emb z i v, h, cl_emb]

theorem image_cl_emb (z : V) {m : ℕ} (i : Fin m) (T : Finset V) : (T.image (emb z i)).image (cl z m) = T := by
  rw [image_image]
  have : cl z m ∘ emb z i = id := funext (cl_emb z i)
  rw [this, image_id]

theorem image_cl_inl (z : V) (m : ℕ) (T : Finset V) : (T.image (Sum.inl : V → V ⊕ Fin m)).image (cl z m) = T := by
  rw [image_image]
  have : cl z m ∘ Sum.inl = id := rfl
  rw [this, image_id]

theorem card_fibre (z : V) (m : ℕ) (N : Finset V) :
    ((univ.filter fun w => cl z m w ∈ N).card : ℝ) = N.card + if z ∈ N then (m : ℝ) else 0 := by
  rw [card_filter, Fintype.sum_sum_type]
  push_cast
  have h1 : ∑ v : V, (if cl z m (Sum.inl v) ∈ N then (1 : ℝ) else 0) = N.card := by
    have e : ∀ v : V, (if cl z m (Sum.inl v) ∈ N then (1 : ℝ) else 0) = if v ∈ N then (1 : ℝ) else 0 := fun v => if_congr Iff.rfl rfl rfl
    rw [Fintype.sum_congr _ _ e, sum_boole, filter_mem_eq_inter, univ_inter]
  have h2 : ∑ i : Fin m, (if cl z m (Sum.inr i) ∈ N then (1 : ℝ) else 0) = if z ∈ N then (m : ℝ) else 0 := by
    have e : ∀ i : Fin m, (if cl z m (Sum.inr i) ∈ N then (1 : ℝ) else 0) = if z ∈ N then (1 : ℝ) else 0 := fun v => if_congr Iff.rfl rfl rfl
    rw [Fintype.sum_congr _ _ e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    split_ifs <;> simp
  rw [h1, h2]

theorem clone_ge (G : KGraph k V) (hk : 1 ≤ k) {p : ℝ} (hp : 1 ≤ p) (z : V) (m : ℕ) :
    G.S p + m * gain G p z ≤ (G.pull (cl z m)).S p := by
  classical
  set P := (univ : Finset V).powersetCard (k - 1) with hP
  set P' := (univ : Finset (V ⊕ Fin m)).powersetCard (k - 1) with hP'
  set F : Finset (V ⊕ Fin m) → ℝ := fun T => (((G.pull (cl z m)).nbhd T).card : ℝ) ^ p with hF
  have hF0 : ∀ T, 0 ≤ F T := fun T => Real.rpow_nonneg (Nat.cast_nonneg _) _
  -- the old sets
  have e1 : ∀ T ∈ P, ((G.nbhd T).card : ℝ) ^ p + m * (if z ∈ G.nbhd T then p * ((G.nbhd T).card : ℝ) ^ (p - 1) else 0) ≤
      F (T.image Sum.inl) := by
    intro T hT
    have hT' := card_pred hk hT
    have hc : (T.image (Sum.inl : V → V ⊕ Fin m)).card = T.card := card_image_of_injective _ Sum.inl_injective
    simp only [hF]
    rw [nbhd_pull G _ (by rw [hc, hT']) (by rw [image_cl_inl, hc]), image_cl_inl, card_fibre]
    split_ifs with h
    · exact bernoulli hp (card_pos.2 ⟨z, h⟩) (Nat.cast_nonneg _)
    · simp
  -- the new sets
  have e2 : ∀ i : Fin m, ∀ T ∈ P, ((G.nbhd T).card : ℝ) ^ p ≤ F (T.image (emb z i)) := by
    intro i T hT
    have hT' := card_pred hk hT
    have hc : (T.image (emb z i)).card = T.card := card_image_of_injective _ (emb_inj z i)
    simp only [hF]
    rw [nbhd_pull G _ (by rw [hc, hT']) (by rw [image_cl_emb, hc]), image_cl_emb, card_fibre]
    refine rpow_mono (Nat.cast_nonneg _) ?_ (by linarith)
    have : (0 : ℝ) ≤ if z ∈ G.nbhd T then (m : ℝ) else 0 := by split_ifs <;> positivity
    linarith
  -- all these sets are different
  set Q : Finset (Option (Fin m) × Finset V) := (univ ×ˢ P).filter fun x => x.1 = none ∨ z ∈ x.2 with hQ
  set φ : Option (Fin m) × Finset V → Finset (V ⊕ Fin m) := fun x => x.1.elim (x.2.image Sum.inl) fun i => x.2.image (emb z i) with hφ
  have hcl : ∀ x, (φ x).image (cl z m) = x.2 := by
    rintro ⟨_ | i, T⟩
    · exact image_cl_inl z m T
    · exact image_cl_emb z i T
  have hnone : ∀ (T : Finset V) (i : Fin m), Sum.inr i ∉ φ (none, T) := by
    intro T i h
    obtain ⟨v, -, hv⟩ := mem_image.1 h
    simp at hv
  have hsome : ∀ (T : Finset V) (i j : Fin m), z ∈ T → (Sum.inr j ∈ φ (some i, T) ↔ j = i) := by
    intro T i j hz
    constructor
    · intro h
      obtain ⟨v, -, hv⟩ := mem_image.1 h
      unfold emb at hv
      split_ifs at hv
      exact (Sum.inr_injective hv).symm
    · rintro rfl
      exact mem_image.2 ⟨z, hz, by simp [emb]⟩
  have key : ∑ x ∈ Q, F (φ x) ≤ ∑ T ∈ P', F T := by
    refine sum_inj_le φ F ?_ ?_ hF0
    · rintro ⟨o, T⟩ hx
      have hT := (mem_product.1 (mem_filter.1 hx).1).2
      have hT := (mem_powersetCard.1 hT).2
      refine mem_powersetCard.2 ⟨subset_univ _, ?_⟩
      rcases o with _ | i
      · exact (card_image_of_injective _ Sum.inl_injective).trans hT
      · exact (card_image_of_injective _ (emb_inj z i)).trans hT
    · rintro ⟨o, T⟩ hx ⟨o', T'⟩ hx' h
      have hTT : T = T' := by
        have e1 := hcl (o, T)
        rw [h] at e1
        exact e1.symm.trans (hcl (o', T'))
      subst hTT
      have h1 := (mem_filter.1 hx).2
      have h2 := (mem_filter.1 hx').2
      rcases o with _ | i <;> rcases o' with _ | j
      · rfl
      · have hz : z ∈ T := by simpa using h2
        exact absurd (h ▸ (hsome T j j hz).2 rfl) (hnone T j)
      · have hz : z ∈ T := by simpa using h1
        exact absurd (h ▸ (hsome T i i hz).2 rfl) (hnone T i)
      · have hz : z ∈ T := by simpa using h1
        have : i = j := (hsome T j i hz).1 (h ▸ (hsome T i i hz).2 rfl)
        rw [this]
  refine le_trans ?_ key
  rw [hQ, sum_filter, sum_product, Fintype.sum_option]
  have e3 : ∑ T ∈ P, (((G.nbhd T).card : ℝ) ^ p + m * (if z ∈ G.nbhd T then p * ((G.nbhd T).card : ℝ) ^ (p - 1) else 0)) ≤
      ∑ T ∈ P, if (none : Option (Fin m)) = none ∨ z ∈ T then F (φ (none, T)) else 0 := by
    refine sum_le_sum fun T hT => ?_
    rw [if_pos (Or.inl rfl)]; exact e1 T hT
  have e4 : m * ∑ T ∈ P, (if z ∈ T then ((G.nbhd T).card : ℝ) ^ p else 0) ≤
      ∑ i : Fin m, ∑ T ∈ P, if (some i : Option (Fin m)) = none ∨ z ∈ T then F (φ (some i, T)) else 0 := by
    calc _ = ∑ _i : Fin m, ∑ T ∈ P, (if z ∈ T then ((G.nbhd T).card : ℝ) ^ p else 0) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun i _ => sum_le_sum fun T hT => ?_
        by_cases hz : z ∈ T
        · rw [if_pos hz, if_pos (Or.inr hz)]; exact e2 i T hT
        · rw [if_neg hz, if_neg (by simpa using hz)]
  refine le_trans (le_of_eq ?_) (add_le_add e3 e4)
  unfold gain KGraph.S
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← hP]
  ring

/-! ## Best `k`-graphs -/

/-- A best `k`-graph beats all others on a vertex set with the same number of elements. -/
theorem best_ge {n : ℕ} {G : KGraph k (Fin n)} {p : ℝ} (hG : G.Best p) {H : KGraph k V} (hH : H.IndepNbhds) (hc : Fintype.card V = n) :
    H.S p ≤ G.S p := by
  have e : Fin n ≃ V := (Fintype.equivFinOfCardEq hc).symm
  rw [← S_pull_equiv H e p]
  exact hG.2 _ (pull_indep hH _)

/-- All gains are large in a best `k`-graph. -/
theorem gain_ge {n : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : 1 ≤ p) {G : KGraph k (Fin (n + 1))} (hG : G.Best p) (z : Fin (n + 1))
    {H : KGraph k (Fin n)} (hH : H.IndepNbhds) : ((k : ℝ) - 1 + p) * H.S p ≤ n * gain G p z := by
  obtain ⟨H₀, hH₀⟩ := exists_best k n hk p
  have h1 := delete_ge G hk hp z z.succAbove Fin.succAbove_right_injective (fun v hv => Fin.exists_succAbove_eq hv) fun w => Fin.succAbove_ne z w
  have h2 := hH₀.2 _ (pull_indep hG.1 z.succAbove)
  have h3 : ∀ v, gain H₀ p v ≤ gain G p z := fun v => by
    have e1 := clone_ge H₀ hk hp v 1
    have e2 := best_ge hG (pull_indep hH₀.1 (cl v 1)) (by simp)
    rw [Nat.cast_one, one_mul] at e1
    linarith
  have h4 : ∑ v, gain H₀ p v ≤ n * gain G p z := by
    calc _ ≤ ∑ _v : Fin n, gain G p z := sum_le_sum fun v _ => h3 v
      _ = _ := by simp
  rw [sum_gain H₀ hk hp] at h4
  refine le_trans (mul_le_mul_of_nonneg_left (hH₀.2 H hH) ?_) h4
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

end Powers.Stab
