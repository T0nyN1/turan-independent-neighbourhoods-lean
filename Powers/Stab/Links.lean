import Powers.Stab.Near

/-!
# Every link in a best `k`-graph is close to an ideal link, and a better partition (Steps 3 and 4 of Theorem 4.5)
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Powers.Stab

open Finset

variable {k : ℕ}

theorem two_thirds {p η a : ℝ} (hη : 0 < η) (h : CondB k p η a) : 2 / 3 ≤ a := by
  obtain ⟨-, ξ, -, -, h3, h4, -⟩ := h
  linarith

/-- The number of copies. -/
theorem copies {n : ℕ} (hn : 180 ≤ n) : Nat.sqrt n + 1 ≤ n ∧ (Nat.sqrt n + 1) * (Nat.sqrt n + 1 + 1) ≤ 6 * n ∧ 12 * (Nat.sqrt n + 2) ≤ n ∧
    √(n : ℝ) ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) := by
  have h1 := Nat.sqrt_le n
  have h2 : 12 * (Nat.sqrt n + 2) ≤ n := by
    rcases Nat.lt_or_ge (Nat.sqrt n) 14 with h | h
    · omega
    · nlinarith
  refine ⟨by omega, by nlinarith, h2, ?_⟩
  rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
  exact_mod_cast (Nat.lt_succ_sqrt' n).le

/-- The link of `z` is close to its link in some odd `k`-graph that is close to `G`. -/
theorem link_one (h : StabStep) {p η : ℝ} (hk : 3 ≤ k) (hp : 1 ≤ p) (hη : 0 < η) (hadm : Adm k p η) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, 180 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ G : KGraph k (Fin n), G.Best p →
      (∃ A : Finset (Fin n), (∀ T : Finset (Fin n), T.card + 1 = k → (G.nbhd T).card ≤ A.card) ∧ CondB k p η (ratio A) ∧
          ((k - 1).factorial : ℝ) * lam k p / (2 * k) ≤ 1 - ratio A ∧ (dist G (odd k A) : ℝ) ≤ K * (n : ℝ) ^ (k - 1)) ∧
      ∀ z : Fin n, ∃ A₁ : Finset (Fin n), 7 * (n : ℝ) ≤ 12 * A₁.card ∧ (dist G (odd k A₁) : ℝ) ≤ K * (n : ℝ) ^ (k - 1) ∧
        (dz G (odd k A₁) z : ℝ) * √n ≤ K * (n : ℝ) ^ (k - 1) := by
  obtain ⟨C₁, hC₁, hclone⟩ := clone_value hk hp
  obtain ⟨K, hK, n₀, hstab⟩ := stab_near h hk hp hη hadm hC₁
  have hlam := lam_pos hk hp
  refine ⟨K * 2 ^ (k - 1), by positivity, max 180 n₀, le_max_left _ _, fun n hn G hG => ?_⟩
  have hn180 : 180 ≤ n := (le_max_left _ _).trans hn
  have hnn₀ : n₀ ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hv1, hv2⟩ := hclone n (by omega) G hG
  have h2k : (1 : ℝ) ≤ 2 ^ (k - 1) := one_le_pow₀ (by norm_num)
  have hNk : (0 : ℝ) < (n : ℝ) ^ (k - 1) := by positivity
  constructor
  · obtain ⟨A, h1, h2, h3, h4⟩ := hstab G (by rw [Fintype.card_fin]; exact hnn₀) hG.1 (by rw [Fintype.card_fin]; exact hv1)
    rw [Fintype.card_fin] at h4
    refine ⟨A, h1, h2, h3, h4.trans ?_⟩
    have := mul_le_mul_of_nonneg_left h2k (mul_pos hK hNk).le
    linarith
  intro z
  obtain ⟨m1, m2, m3, m4⟩ := copies hn180
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.sqrt n + 1 := ⟨_, rfl⟩
  rw [← hm] at m1 m2 m4
  have hcard : Fintype.card (Fin n ⊕ Fin m) = n + m := by simp
  have hm1 : (m : ℝ) ≤ n := by exact_mod_cast m1
  have hv := hv2 z m m1 m2
  obtain ⟨A', -, h2, -, h4⟩ := hstab (G.pull (cl z m)) (by rw [hcard]; omega) (pull_indep hG.1 _) (by
    rw [hcard]
    push_cast
    refine le_trans ?_ hv
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have : (n : ℝ) ^ ((k : ℝ) - 2 + p) ≤ ((n : ℝ) + m) ^ ((k : ℝ) - 2 + p) :=
      Real.rpow_le_rpow hn0.le (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith)
    have := mul_le_mul_of_nonneg_left this hC₁
    linarith)
  rw [hcard] at h4
  have hD : (dist (G.pull (cl z m)) (odd k A') : ℝ) ≤ K * 2 ^ (k - 1) * (n : ℝ) ^ (k - 1) := by
    refine h4.trans ?_
    rw [mul_assoc, ← mul_pow]
    push_cast
    gcongr
    linarith
  have hA' : 2 / 3 * (n : ℝ) ≤ A'.card := by
    have h5 := two_thirds hη h2
    unfold ratio at h5
    rw [hcard, le_div_iff₀ (by push_cast; positivity)] at h5
    push_cast at h5
    linarith [Nat.cast_nonneg (α := ℝ) m]
  -- the best copy
  have hmpos : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, hmpos⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_min fun i => dz G (odd k (part A' z i)) z
  have hsum : m * dz G (odd k (part A' z i)) z ≤ dist (G.pull (cl z m)) (odd k A') := by
    refine le_trans ?_ (sum_dz_part_le G z A')
    calc _ = ∑ _j : Fin m, dz G (odd k (part A' z i)) z := by simp
      _ ≤ _ := sum_le_sum fun j _ => hi j
  refine ⟨part A' z i, ?_, ?_, ?_⟩
  · have h6 : (A'.card : ℝ) ≤ (part A' z i).card + 1 + m := by exact_mod_cast card_part_ge A' z i
    have h7 : 12 * ((m : ℝ) + 1) ≤ n := by
      have : 12 * (m + 1) ≤ n := by omega
      exact_mod_cast this
    linarith
  · have : (dist G (odd k (part A' z i)) : ℝ) ≤ dist (G.pull (cl z m)) (odd k A') := by exact_mod_cast dist_part_le G z A' i
    exact this.trans hD
  · have h8 : (m : ℝ) * dz G (odd k (part A' z i)) z ≤ dist (G.pull (cl z m)) (odd k A') := by exact_mod_cast hsum
    have h9 := mul_le_mul_of_nonneg_right m4 (Nat.cast_nonneg (α := ℝ) (dz G (odd k (part A' z i)) z))
    linarith

/-- The two partitions differ in few vertices. -/
theorem few_moved (hk : 3 ≤ k) {K : ℝ} (hK : 0 < K) : ∃ K' : ℝ, 0 < K' ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ A A₁ : Finset (Fin n),
    2 / 3 * (n : ℝ) ≤ A.card → 7 * (n : ℝ) ≤ 12 * A₁.card → (dist (odd k A) (odd k A₁) : ℝ) ≤ K * (n : ℝ) ^ (k - 1) →
      ((symmDiff A A₁).card : ℝ) ≤ K' := by
  obtain ⟨c, hc, n₀, h⟩ := choose_lower (k - 1) (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨K / c, by positivity, max n₀ 1, fun n hn A A₁ h1 h2 h3 => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from (le_max_right _ _).trans hn)
  have h4 : (A.card : ℝ) + A₁.card ≤ n + (A ∩ A₁).card := by
    have e1 := card_union_add_card_inter A A₁
    have e2 := (card_le_univ (A ∪ A₁)).trans_eq (Fintype.card_fin n)
    exact_mod_cast (by omega : A.card + A₁.card ≤ n + (A ∩ A₁).card)
  have h5 := h n ((le_max_left _ _).trans hn) (A ∩ A₁).card (by linarith)
  have h6 : ((symmDiff A A₁).card : ℝ) * (A ∩ A₁).card.choose (k - 1) ≤ dist (odd k A) (odd k A₁) := by
    exact_mod_cast two_parts (by omega) A A₁
  have h7 : ((symmDiff A A₁).card : ℝ) * (c * (n : ℝ) ^ (k - 1)) ≤ K * (n : ℝ) ^ (k - 1) :=
    (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)).trans (h6.trans h3)
  rw [le_div_iff₀ hc]
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < (n : ℝ) ^ (k - 1) by positivity)
  linarith

theorem pow_sqrt_le {n : ℕ} (hk : 2 ≤ k) : (n : ℝ) ^ (k - 2) * √n ≤ (n : ℝ) ^ (k - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e : (n : ℝ) ^ (k - 1) = (n : ℝ) ^ (k - 2) * n := by rw [← pow_succ]; congr 1; omega
  rw [e]
  gcongr
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

/-- Moving few vertices, other than `z`, does not change the estimate for the link of `z`. -/
theorem dz_move {n : ℕ} (hk : 2 ≤ k) {G : KGraph k (Fin n)} {A A' : Finset (Fin n)} {z : Fin n} (hz : z ∉ symmDiff A A') {K K' : ℝ}
    (h1 : (dz G (odd k A) z : ℝ) * √n ≤ K * (n : ℝ) ^ (k - 1)) (h2 : ((symmDiff A A').card : ℝ) ≤ K') :
    (dz G (odd k A') z : ℝ) * √n ≤ (K + K') * (n : ℝ) ^ (k - 1) := by
  have hK' : 0 ≤ K' := (Nat.cast_nonneg _).trans h2
  have e1 : (dz G (odd k A') z : ℝ) ≤ dz G (odd k A) z + dz (odd k A) (odd k A') z := by exact_mod_cast dz_triangle _ _ _ z
  have e2 : (dz (odd k A) (odd k A') z : ℝ) ≤ (symmDiff A A').card * (n : ℝ) ^ (k - 2) := by
    have := dz_odd_le (k := k) hk hz
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have e3 : (dz (odd k A) (odd k A') z : ℝ) ≤ K' * (n : ℝ) ^ (k - 2) := e2.trans (by gcongr)
  have e4 : (dz G (odd k A') z : ℝ) * √n ≤ (dz G (odd k A) z + K' * (n : ℝ) ^ (k - 2)) * √n :=
    mul_le_mul_of_nonneg_right (e1.trans (by linarith)) (Real.sqrt_nonneg _)
  have e5 := mul_le_mul_of_nonneg_left (pow_sqrt_le (n := n) hk) hK'
  calc _ ≤ _ := e4
    _ = (dz G (odd k A) z : ℝ) * √n + K' * ((n : ℝ) ^ (k - 2) * √n) := by ring
    _ ≤ _ := by linarith

/-- The link of `z` is close to its link in `odd k (insert z A)` or in `odd k (A.erase z)`. -/
theorem link_two {n : ℕ} (hk : 2 ≤ k) {G : KGraph k (Fin n)} {A A₁ : Finset (Fin n)} {z : Fin n} {K K' : ℝ}
    (h1 : (dz G (odd k A₁) z : ℝ) * √n ≤ K * (n : ℝ) ^ (k - 1)) (h2 : ((symmDiff A A₁).card : ℝ) ≤ K') :
    (dz G (odd k (insert z A)) z : ℝ) * √n ≤ (K + K') * (n : ℝ) ^ (k - 1) ∨
      (dz G (odd k (A.erase z)) z : ℝ) * √n ≤ (K + K') * (n : ℝ) ^ (k - 1) := by
  by_cases hz : z ∈ A₁
  · refine Or.inl (dz_move hk ?_ h1 (le_trans ?_ h2))
    · simp [mem_symmDiff, hz]
    · exact_mod_cast card_le_card fun y hy => by
        simp only [mem_symmDiff, mem_insert] at hy ⊢
        by_cases hyz : y = z
        · subst hyz; tauto
        · tauto
  · refine Or.inr (dz_move hk ?_ h1 (le_trans ?_ h2))
    · simp [mem_symmDiff, hz]
    · exact_mod_cast card_le_card fun y hy => by
        simp only [mem_symmDiff, mem_erase] at hy ⊢
        by_cases hyz : y = z
        · subst hyz; tauto
        · tauto

/-- The better partition. -/
noncomputable def better {n : ℕ} (G : KGraph k (Fin n)) (A : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun z => dz G (odd k (insert z A)) z ≤ dz G (odd k (A.erase z)) z

/-- Only few vertices are moved. -/
theorem few_better (hk : 3 ≤ k) {K : ℝ} (hK : 0 < K) : ∃ K' : ℝ, 0 < K' ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : KGraph k (Fin n)) (A : Finset (Fin n)),
    2 / 3 * (n : ℝ) ≤ A.card → (dist G (odd k A) : ℝ) ≤ K * (n : ℝ) ^ (k - 1) → ((symmDiff A (better G A)).card : ℝ) ≤ K' := by
  obtain ⟨c, hc, n₀, h⟩ := choose_lower (k - 1) (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨2 * k * K / c, by have : 0 < k := by omega
                            positivity, max n₀ 3, fun n hn G A h1 h2 => ?_⟩
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hcard : 1 / 4 * (n : ℝ) ≤ ((A.card - 1 : ℕ) : ℝ) := by
    have e : (A.card : ℝ) ≤ ((A.card - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : A.card ≤ A.card - 1 + 1)
    linarith
  have h5 := h n ((le_max_left _ _).trans hn) _ hcard
  have key : ∀ z ∈ symmDiff A (better G A), (A.card - 1).choose (k - 1) ≤ 2 * dz G (odd k A) z := by
    intro z hz
    have e1 : (A.card - 1).choose (k - 1) ≤ dz (odd k (insert z A)) (odd k (A.erase z)) z := by
      refine le_trans (Nat.choose_le_choose _ ?_) (le_dz_odd (by omega) (mem_symmDiff.2 (Or.inl ⟨mem_insert_self _ _, notMem_erase _ _⟩)))
      refine le_trans ?_ (card_le_card (show A.erase z ⊆ insert z A ∩ A.erase z from
        fun y hy => mem_inter.2 ⟨mem_insert_of_mem (mem_of_mem_erase hy), hy⟩))
      exact pred_card_le_card_erase
    have e2 := dz_triangle (odd k (insert z A)) G (odd k (A.erase z)) z
    rw [dz_comm (odd k (insert z A)) G] at e2
    rcases mem_symmDiff.1 hz with ⟨a, b⟩ | ⟨a, b⟩
    · have e3 : dz G (odd k (A.erase z)) z < dz G (odd k (insert z A)) z := by
        by_contra hcon
        exact b (mem_filter.2 ⟨mem_univ _, not_lt.1 hcon⟩)
      rw [insert_eq_of_mem a] at e1 e2 e3
      omega
    · have e3 := (mem_filter.1 a).2
      rw [erase_eq_of_notMem b] at e1 e2 e3
      omega
  have h6 : (symmDiff A (better G A)).card * (A.card - 1).choose (k - 1) ≤ 2 * (k * dist G (odd k A)) := by
    calc _ = ∑ _z ∈ symmDiff A (better G A), (A.card - 1).choose (k - 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ z ∈ symmDiff A (better G A), 2 * dz G (odd k A) z := sum_le_sum key
      _ ≤ ∑ z, 2 * dz G (odd k A) z := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
      _ = _ := by rw [← mul_sum, sum_dz]
  have h6' : ((symmDiff A (better G A)).card : ℝ) * (A.card - 1).choose (k - 1) ≤ 2 * (k * dist G (odd k A)) := by exact_mod_cast h6
  have h7 := (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) (symmDiff A (better G A)).card)).trans h6'
  have h8 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * k by positivity)
  rw [le_div_iff₀ hc]
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < (n : ℝ) ^ (k - 1) by positivity)
  linarith

/-- Step 4: a partition in which every vertex has the right link up to a small error. -/
theorem good_partition (h : StabStep) {p η : ℝ} (hk : 3 ≤ k) (hp : 1 ≤ p) (hη : 0 < η) (hadm : Adm k p η) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : KGraph k (Fin n), G.Best p →
      ∃ A V₁ : Finset (Fin n), (∀ T : Finset (Fin n), T.card + 1 = k → (G.nbhd T).card ≤ A.card) ∧ CondB k p η (ratio A) ∧
          ((k - 1).factorial : ℝ) * lam k p / (2 * k) ≤ 1 - ratio A ∧ ((symmDiff A V₁).card : ℝ) ≤ K ∧
          ∀ z, (dz G (odd k V₁) z : ℝ) * √n ≤ K * (n : ℝ) ^ (k - 1) := by
  obtain ⟨K₁, hK₁, n₁, hn180, h1⟩ := link_one h hk hp hη hadm
  obtain ⟨K₂, hK₂, n₂, h2⟩ := few_moved (k := k) hk (show 0 < K₁ + K₁ by positivity)
  obtain ⟨K₃, hK₃, n₃, h3⟩ := few_better (k := k) hk hK₁
  refine ⟨K₁ + K₂ + K₃, by positivity, max n₁ (max n₂ n₃), fun n hn G hG => ?_⟩
  have hnn₁ : n₁ ≤ n := (le_max_left _ _).trans hn
  have hnn₂ : n₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnn₃ : n₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨⟨A, hmax, hB, hb, hd⟩, hl⟩ := h1 n hnn₁ G hG
  have hA : 2 / 3 * (n : ℝ) ≤ A.card := by
    rw [← ratio_mul (by omega) A]
    exact mul_le_mul_of_nonneg_right (two_thirds hη hB) (Nat.cast_nonneg _)
  have hf := h3 n hnn₃ G A hA hd
  refine ⟨A, better G A, hmax, hB, hb, by linarith, fun z => ?_⟩
  obtain ⟨A₁, i1, i2, i3⟩ := hl z
  have hdd : (dist (odd k A) (odd k A₁) : ℝ) ≤ (K₁ + K₁) * (n : ℝ) ^ (k - 1) := by
    have e1 : (dist (odd k A) (odd k A₁) : ℝ) ≤ dist (odd k A) G + dist G (odd k A₁) := by exact_mod_cast dist_triangle' _ _ _
    rw [dist_comm' (odd k A) G] at e1
    linarith
  have h4 := link_two (by omega) i3 (h2 n hnn₂ A A₁ hA i1 hdd)
  by_cases hz : z ∈ better G A
  · have e1 : (dz G (odd k (insert z A)) z : ℝ) * √n ≤ (K₁ + K₂) * (n : ℝ) ^ (k - 1) := by
      rcases h4 with h4 | h4
      · exact h4
      · refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) h4
        exact_mod_cast (mem_filter.1 hz).2
    refine dz_move (by omega) ?_ e1 (le_trans ?_ hf)
    · simp [mem_symmDiff, hz]
    · exact_mod_cast card_le_card fun y hy => by
        simp only [mem_symmDiff, mem_insert] at hy ⊢
        by_cases hyz : y = z
        · subst hyz; tauto
        · tauto
  · have e1 : (dz G (odd k (A.erase z)) z : ℝ) * √n ≤ (K₁ + K₂) * (n : ℝ) ^ (k - 1) := by
      rcases h4 with h4 | h4
      · refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) h4
        have : ¬ dz G (odd k (insert z A)) z ≤ dz G (odd k (A.erase z)) z := fun h => hz (mem_filter.2 ⟨mem_univ _, h⟩)
        exact_mod_cast (not_le.1 this).le
      · exact h4
    refine dz_move (by omega) ?_ e1 (le_trans ?_ hf)
    · simp [mem_symmDiff, hz]
    · exact_mod_cast card_le_card fun y hy => by
        simp only [mem_symmDiff, mem_erase] at hy ⊢
        by_cases hyz : y = z
        · subst hyz; tauto
        · tauto

end Powers.Stab
