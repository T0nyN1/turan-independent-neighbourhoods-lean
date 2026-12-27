import Powers.Stab.Linear
import Powers.Stab.Dz

/-!
# Stability on any vertex set, and the value of `S_p` after cloning a vertex of a best `k`-graph

The paper takes `τ n` copies of a vertex with a small constant `τ`. Here `m` copies with `m (m + 1) ≤ 6 n` are taken; then the new `k`-graph is again within
`O(n ^ (k - 2 + p))` of the upper bound.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Powers.Stab

open Finset

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- A largest neighbourhood. -/
theorem exists_setup (hk : 1 ≤ k) {G : KGraph k V} (hG : G.IndepNbhds) (he : G.edges.Nonempty) : ∃ A, Setup G A := by
  obtain ⟨e, he⟩ := he
  have hc := G.card_eq e he
  obtain ⟨v, hv⟩ : e.Nonempty := card_pos.1 (by omega)
  have hP : (((univ : Finset V).powersetCard (k - 1))).Nonempty :=
    ⟨e.erase v, mem_powersetCard.2 ⟨subset_univ _, by rw [card_erase_of_mem hv, hc]⟩⟩
  obtain ⟨T, hT, hmax⟩ := exists_max_image _ (fun T => (G.nbhd T).card) hP
  have hmem : ∀ T : Finset V, T.card + 1 = k → T ∈ (univ : Finset V).powersetCard (k - 1) := fun T hT =>
    mem_powersetCard.2 ⟨subset_univ _, by omega⟩
  refine ⟨G.nbhd T, hG, ⟨T, card_pred hk hT, rfl⟩, fun T' hT' => hmax T' (hmem T' hT'), ?_⟩
  have h1 : 0 < (G.nbhd (e.erase v)).card := card_pos.2 ⟨v, mem_nbhd.2 (by rw [insert_erase hv]; exact he)⟩
  exact card_pos.1 (h1.trans_le (hmax _ (hmem _ (by rw [card_erase_of_mem hv, hc]; omega))))

theorem S_eq_zero {G : KGraph k V} {p : ℝ} (hp : 0 < p) (h : G.edges = ∅) : G.S p = 0 := by
  unfold KGraph.S
  refine sum_eq_zero fun T _ => ?_
  have : G.nbhd T = ∅ := by ext v; simp [mem_nbhd, h]
  rw [this, card_empty, Nat.cast_zero, Real.zero_rpow hp.ne']

/-- Stability for `k`-graphs that miss the bound by `O(n ^ (k - 2 + p))`, on any vertex set. -/
theorem stab_near (h : StabStep) {p η : ℝ} (hk : 3 ≤ k) (hp : 1 ≤ p) (hη : 0 < η) (hadm : Adm k p η) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : KGraph k V), n₀ ≤ Fintype.card V → G.IndepNbhds →
      lam k p * (Fintype.card V : ℝ) ^ ((k : ℝ) - 1 + p) - C₁ * (Fintype.card V : ℝ) ^ ((k : ℝ) - 2 + p) ≤ G.S p →
        ∃ A : Finset V, (∀ T : Finset V, T.card + 1 = k → (G.nbhd T).card ≤ A.card) ∧ CondB k p η (ratio A) ∧
          ((k - 1).factorial : ℝ) * lam k p / (2 * k) ≤ 1 - ratio A ∧ (dist G (odd k A) : ℝ) ≤ K * (Fintype.card V : ℝ) ^ (k - 1) := by
  have hlam := lam_pos hk hp
  obtain ⟨C, n₁, h⟩ := h k p η hk hp hη hadm
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (C₁ / lam k p)
  obtain ⟨n₃, hn₃⟩ := exists_nat_gt (C₁ / (η / 2 * lam k p))
  refine ⟨|C| * (C₁ + 1) + 1, by positivity, max (max n₁ 1) (max n₂ n₃), ?_⟩
  intro V _ _ G hn hG hS
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card V := ⟨_, rfl⟩
  rw [← hN] at hn hS ⊢
  have hn1 : 1 ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hnn₁ : n₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hq2 := hn₂.trans_le (show (n₂ : ℝ) ≤ N by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hq3 := hn₃.trans_le (show (n₃ : ℝ) ≤ N by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn0 : (0 : ℝ) < N := by exact_mod_cast hn1
  rw [div_lt_iff₀ (by positivity)] at hq2 hq3
  have hE' : 0 < (N : ℝ) ^ ((k : ℝ) - 2 + p) := Real.rpow_pos_of_pos hn0 _
  have hstep := pow_step (k := k) hn1 p
  have e : Fin N ≃ V := (Fintype.equivFinOfCardEq hN.symm).symm
  have hSe := S_pull_equiv G e p
  have hG' := pull_indep hG e
  have hpos : 0 < (G.pull e).S p := by
    rw [hSe]
    refine lt_of_lt_of_le ?_ hS
    rw [hstep]
    have := mul_lt_mul_of_pos_right hq2 hE'
    linarith
  have hne : (G.pull e).edges.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h0
    rw [S_eq_zero (by linarith) h0] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨A', hA'⟩ := exists_setup (by omega) hG' hne
  obtain ⟨h1, h2, h3⟩ := h N hnn₁ (G.pull e) A' hA' (by
    rw [hSe]
    refine le_trans ?_ hS
    rw [hstep]
    have := mul_lt_mul_of_pos_right hq3 hE'
    linarith)
  have hr : ratio (A'.map e.toEmbedding) = ratio A' := by
    unfold ratio; rw [card_map, Fintype.card_fin, ← hN]
  refine ⟨A'.map e.toEmbedding, fun T hT => ?_, by rw [hr]; exact h1, by rw [hr]; exact h2, ?_⟩
  · have hc : (T.map e.symm.toEmbedding).card = T.card := card_map _
    have him : (T.map e.symm.toEmbedding).image e = T := by
      ext v
      simp only [mem_image, mem_map_equiv, Equiv.symm_symm]
      exact ⟨by rintro ⟨a, h, rfl⟩; exact h, fun h => ⟨e.symm v, by simpa using h, by simp⟩⟩
    have := hA'.max (T.map e.symm.toEmbedding) (by rw [hc, hT])
    rw [nbhd_pull G e (by rw [hc, hT]) (by rw [him, hc]), him] at this
    rw [card_map]
    refine le_trans (le_of_eq ?_) this
    rw [← card_map e.symm.toEmbedding]
    congr 1
    ext w; simp
  · have hd : dist G (odd k (A'.map e.toEmbedding)) = dist (G.pull e) (odd k A') := by
      rw [← dist_pull_equiv _ _ e, odd_pull_equiv]
      congr 2
      ext w; simp
    rw [hd]
    refine h3.trans ?_
    rw [hSe]
    have hν : 0 ≤ (N : ℝ) ^ (1 - p) := Real.rpow_nonneg hn0.le _
    have e1 : max (lam k p * (N : ℝ) ^ ((k : ℝ) - 1 + p) - G.S p) 0 * (N : ℝ) ^ (1 - p) ≤ C₁ * (N : ℝ) ^ (k - 1) := by
      have e2 : max (lam k p * (N : ℝ) ^ ((k : ℝ) - 1 + p) - G.S p) 0 ≤ C₁ * (N : ℝ) ^ ((k : ℝ) - 2 + p) :=
        max_le (by linarith) (by positivity)
      refine (mul_le_mul_of_nonneg_right e2 hν).trans (le_of_eq ?_)
      have e3 : (N : ℝ) ^ (k - 1) = (N : ℝ) ^ (k - 2) * N := by rw [← pow_succ]; congr 1; omega
      rw [pow_split_two (by omega) hn1, e3, mul_assoc, mul_assoc, mul_comm ((N : ℝ) ^ p), pow_one_sub hn1]
    have e4 : 0 ≤ max (lam k p * (N : ℝ) ^ ((k : ℝ) - 1 + p) - G.S p) 0 * (N : ℝ) ^ (1 - p) := mul_nonneg (le_max_right _ _) hν
    have e5 : (0 : ℝ) ≤ (N : ℝ) ^ (k - 1) := by positivity
    calc _ ≤ |C| * (max (lam k p * (N : ℝ) ^ ((k : ℝ) - 1 + p) - G.S p) 0 * (N : ℝ) ^ (1 - p) + (N : ℝ) ^ (k - 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
      _ ≤ |C| * (C₁ * (N : ℝ) ^ (k - 1) + (N : ℝ) ^ (k - 1)) := by gcongr
      _ ≤ _ := by nlinarith [abs_nonneg C]

/-! ## The value after cloning -/

theorem taylor {r n m : ℝ} (hr : 2 ≤ r) (hn : 1 ≤ n) (hm : 0 ≤ m) (hmn : m ≤ n) (hm2 : m * (m + 1) ≤ 6 * n) :
    (n + m) ^ r - n ^ r - m * (r * (n - 1) ^ (r - 1)) ≤ 6 * r * (r - 1) * 2 ^ (r - 2) * n ^ (r - 1) := by
  have h1 := rpow_sub_le (u := n + m) (v := n) (p := r) (by linarith) (by linarith) (by linarith)
  have h2 := rpow_sub_le (u := n + m) (v := n - 1) (p := r - 1) (by linarith) (by linarith) (by linarith)
  have e : r - 1 - 1 = r - 2 := by ring
  rw [e] at h2
  have h3 : (n + m) ^ (r - 2) ≤ 2 ^ (r - 2) * n ^ (r - 2) := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have h4 : n * n ^ (r - 2) = n ^ (r - 1) := by
    have := mul_rpow_sub_one (x := n) (p := r - 1) (by linarith) (by linarith)
    rwa [e] at this
  have h5 : 0 ≤ (2 : ℝ) ^ (r - 2) * n ^ (r - 2) := by positivity
  have h6 : (n + m) ^ (r - 1) - (n - 1) ^ (r - 1) ≤ (r - 1) * (2 ^ (r - 2) * n ^ (r - 2)) * (m + 1) := by
    refine h2.trans ?_
    have : n + m - (n - 1) = m + 1 := by ring
    rw [this]
    gcongr
    linarith
  have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ m * r by positivity)
  calc _ ≤ m * r * ((n + m) ^ (r - 1) - (n - 1) ^ (r - 1)) := by linarith
    _ ≤ m * r * ((r - 1) * (2 ^ (r - 2) * n ^ (r - 2)) * (m + 1)) := h7
    _ = r * (r - 1) * (2 ^ (r - 2) * n ^ (r - 2)) * (m * (m + 1)) := by ring
    _ ≤ r * (r - 1) * (2 ^ (r - 2) * n ^ (r - 2)) * (6 * n) := by
        refine mul_le_mul_of_nonneg_left hm2 (mul_nonneg (mul_nonneg (by linarith) (by linarith)) h5)
    _ = 6 * r * (r - 1) * 2 ^ (r - 2) * (n * n ^ (r - 2)) := by ring
    _ = _ := by rw [h4]

theorem clone_value (hk : 3 ≤ k) {p : ℝ} (hp : 1 ≤ p) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ n : ℕ, 2 ≤ n → ∀ G : KGraph k (Fin n), G.Best p →
    lam k p * (n : ℝ) ^ ((k : ℝ) - 1 + p) - C₁ * (n : ℝ) ^ ((k : ℝ) - 2 + p) ≤ G.S p ∧
    ∀ (z : Fin n) (m : ℕ), m ≤ n → m * (m + 1) ≤ 6 * n →
      lam k p * ((n : ℝ) + m) ^ ((k : ℝ) - 1 + p) - C₁ * (n : ℝ) ^ ((k : ℝ) - 2 + p) ≤ (G.pull (cl z m)).S p := by
  have hlam := lam_pos hk hp
  obtain ⟨C₀, hC₀, h₀⟩ := exists_odd_ge hk p
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (k : ℝ) - 1 + p := ⟨_, rfl⟩
  have hr' : (k : ℝ) - 2 + p = r - 1 := by rw [hr]; ring
  have hr2 : 2 ≤ r := by linarith
  have hr1 : 0 ≤ r - 1 := by linarith
  have hT : 0 ≤ lam k p * (6 * r * (r - 1) * 2 ^ (r - 2)) := by positivity
  refine ⟨lam k p * (6 * r * (r - 1) * 2 ^ (r - 2)) + C₀ + r * C₀, by positivity, fun n hn G hG => ?_⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨A, hA⟩ := h₀ p hp le_rfl (n' + 1) (by omega)
  obtain ⟨A', hA'⟩ := h₀ p hp le_rfl n' (by omega)
  have hS := hA.trans (hG.2 _ (odd_indep k A))
  rw [← hr, hr'] at hS hA' ⊢
  have hn0 : (0 : ℝ) < ((n' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hn'0 : (1 : ℝ) ≤ n' := by exact_mod_cast (show 1 ≤ n' by omega)
  have hE : 0 < ((n' + 1 : ℕ) : ℝ) ^ (r - 1) := Real.rpow_pos_of_pos hn0 _
  have hT' := mul_nonneg hT hE.le
  have hC₀' : 0 ≤ r * C₀ * ((n' + 1 : ℕ) : ℝ) ^ (r - 1) := by positivity
  refine ⟨by linarith, fun z m hm hm2 => ?_⟩
  have h1 := clone_ge G (by omega) hp z m
  have h2 := gain_ge (by omega) hp hG z (odd_indep k A')
  rw [← hr] at h2
  -- a lower bound for the gain
  have h3 : r * (lam k p * (n' : ℝ) ^ (r - 1) - C₀ * (n' : ℝ) ^ (r - 2)) ≤ gain G p z := by
    have e1 : (n' : ℝ) ^ r = n' * (n' : ℝ) ^ (r - 1) := (mul_rpow_sub_one (by linarith) (by linarith)).symm
    have e2 : (n' : ℝ) ^ (r - 1) = n' * (n' : ℝ) ^ (r - 2) := by
      have := mul_rpow_sub_one (x := (n' : ℝ)) (p := r - 1) (by linarith) (by linarith)
      rw [← this]; congr 2; ring
    have e3 : (n' : ℝ) * (r * (lam k p * (n' : ℝ) ^ (r - 1) - C₀ * (n' : ℝ) ^ (r - 2))) ≤ n' * gain G p z := by
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hA' (by linarith : 0 ≤ r)).trans h2)
      rw [e1]
      nth_rewrite 3 [e2]
      ring
    exact le_of_mul_le_mul_left e3 (by linarith)
  have hm' : (m : ℝ) ≤ ((n' + 1 : ℕ) : ℝ) := by exact_mod_cast hm
  have hm2' : (m : ℝ) * (m + 1) ≤ 6 * ((n' + 1 : ℕ) : ℝ) := by exact_mod_cast hm2
  have h4 := taylor hr2 (by push_cast; linarith : (1 : ℝ) ≤ ((n' + 1 : ℕ) : ℝ)) (Nat.cast_nonneg m) hm' hm2'
  have e4 : ((n' + 1 : ℕ) : ℝ) - 1 = n' := by push_cast; ring
  rw [e4] at h4
  have h5 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) m)
  have h6 : (m : ℝ) * (n' : ℝ) ^ (r - 2) ≤ ((n' + 1 : ℕ) : ℝ) ^ (r - 1) := by
    have e1 : ((n' + 1 : ℕ) : ℝ) * ((n' + 1 : ℕ) : ℝ) ^ (r - 2) = ((n' + 1 : ℕ) : ℝ) ^ (r - 1) := by
      have := mul_rpow_sub_one (x := ((n' + 1 : ℕ) : ℝ)) (p := r - 1) hn0.le (by linarith)
      rw [← this]; congr 2; ring
    rw [← e1]
    refine mul_le_mul hm' (Real.rpow_le_rpow (by linarith) (by push_cast; linarith) (by linarith)) (by positivity) hn0.le
  have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ r * C₀ by positivity)
  have h8 := mul_le_mul_of_nonneg_left h4 hlam.le
  linarith

end Powers.Stab
