import Powers.Stable.Equal

/-!
# At most `n ^ 4 / 48` edges

For `p = 1` equal contributions mean equal degrees, and no certificate is needed.
-/

namespace Powers

open Finset

theorem exists_setup_four {k n : ℕ} (hk : 1 ≤ k) (G : KGraph k (Fin n)) (hG : G.IndepNbhds) (hne : G.edges.Nonempty) : ∃ A, Setup G A := by
  obtain ⟨e, he⟩ := hne
  have hec := G.card_eq e he
  obtain ⟨v, hv⟩ : e.Nonempty := card_pos.1 (by omega)
  have hT : (e.erase v).card + 1 = k := by rw [card_erase_of_mem hv]; omega
  have hmem : e.erase v ∈ (univ : Finset (Fin n)).powersetCard (k - 1) := mem_powersetCard.2 ⟨subset_univ _, by omega⟩
  obtain ⟨T, hT1, hT2⟩ := exists_max_image _ (fun T => (G.nbhd T).card) ⟨_, hmem⟩
  have hTc := (mem_powersetCard.1 hT1).2
  refine ⟨G.nbhd T, hG, ⟨T, by omega, rfl⟩, fun T' hT' => hT2 T' (mem_powersetCard.2 ⟨subset_univ _, by omega⟩), ?_⟩
  refine card_pos.1 (lt_of_lt_of_le ?_ (hT2 _ hmem))
  exact card_pos.2 ⟨v, mem_nbhd.2 (by rw [insert_erase hv]; exact he)⟩

/-- An edge with a vertex outside `A` contains at least `|e ∩ A|` vertices whose removal leaves an odd number of vertices outside `A`. -/
theorem card_inter_le_odd {n : ℕ} (A e : Finset (Fin n)) (he : e.card = 4) (h : ¬ e ⊆ A) :
    (e ∩ A).card ≤ (e.filter fun v => Odd (typ A (e.erase v))).card := by
  have hs : (e ∩ A).card + (e \ A).card = 4 := by rw [card_inter_add_card_sdiff, he]
  have hpos : 1 ≤ (e \ A).card := card_pos.2 (sdiff_nonempty.2 h)
  rcases Nat.even_or_odd (e \ A).card with h2 | h1
  · have hsub : e \ A ⊆ e.filter fun v => Odd (typ A (e.erase v)) := by
      intro v hv
      obtain ⟨hv1, hv2⟩ := mem_sdiff.1 hv
      refine mem_filter.2 ⟨hv1, ?_⟩
      have : e.erase v \ A = (e \ A).erase v := by ext x; simp only [mem_sdiff, mem_erase]; tauto
      rw [typ, this, card_erase_of_mem hv]
      exact Nat.Even.sub_odd hpos h2 odd_one
    refine le_trans ?_ (card_le_card hsub)
    obtain ⟨m, hm⟩ := h2
    omega
  · refine card_le_card fun v hv => ?_
    obtain ⟨hv1, hv2⟩ := mem_inter.1 hv
    refine mem_filter.2 ⟨hv1, ?_⟩
    have : e.erase v \ A = e \ A := by
      ext x; simp only [mem_sdiff, mem_erase]
      constructor
      · tauto
      · rintro ⟨a, b⟩; exact ⟨⟨fun h => b (h ▸ hv2), a⟩, b⟩
    rw [typ, this]
    exact h1

theorem not_subset_of_setup {k n : ℕ} {G : KGraph k (Fin n)} {A : Finset (Fin n)} (h : Setup G A) {e : Finset (Fin n)} (he : e ∈ G.edges) :
    ¬ e ⊆ A := by
  obtain ⟨T, hT, rfl⟩ := h.nbhd
  exact h.indep T hT e he

/-- The number of triples with an odd number of vertices outside `A`. -/
theorem card_odd_triples {n : ℕ} (hn : 1 ≤ n) (A : Finset (Fin n)) (h : 1 / 2 ≤ (A.card : ℝ) / n) :
    ((((univ : Finset (Fin n)).powersetCard 3).filter fun T => Odd (typ A T)).card : ℝ) ≤ (n : ℝ) ^ 3 / 12 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : ((univ : Finset (Fin n)).powersetCard 3).filter (fun T => Odd (typ A T)) =
      ((univ : Finset (Fin n)).powersetCard 3).filter (fun T => typ A T = 1) ∪ ((univ : Finset (Fin n)).powersetCard 3).filter (fun T => typ A T = 3) := by
    ext T
    simp only [mem_filter, mem_union, ← and_or_left]
    refine and_congr_right fun hT => ?_
    have h3 : typ A T ≤ 3 := (card_le_card sdiff_subset).trans (mem_powersetCard.1 hT).2.le
    interval_cases typ A T <;> simp +decide
  have hle := card_union_le (((univ : Finset (Fin n)).powersetCard 3).filter (fun T => typ A T = 1)) (((univ : Finset (Fin n)).powersetCard 3).filter (fun T => typ A T = 3))
  rw [← hs, card_typ A 3 1 (by norm_num), card_typ A 3 3 (by norm_num)] at hle
  have hle' : ((((univ : Finset (Fin n)).powersetCard 3).filter fun T => Odd (typ A T)).card : ℝ) ≤
      ((univ \ A).card : ℝ) * (A.card.choose 2 : ℝ) + ((univ \ A).card.choose 3 : ℝ) := by
    have : ((((univ : Finset (Fin n)).powersetCard 3).filter fun T => Odd (typ A T)).card) ≤
      (univ \ A).card * (A.card.choose 2) + ((univ \ A).card.choose 3) := by simpa using hle
    exact_mod_cast this
  have h2 := choose_le A.card 2
  have h3 := choose_le (univ \ A).card 3
  have hab : ((univ \ A).card : ℝ) = n - A.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, Nat.cast_sub]
    exact (card_le_univ A).trans (Fintype.card_fin n).le
  norm_num [Nat.factorial] at h2 h3
  have hb0 : (0 : ℝ) ≤ (univ \ A).card := Nat.cast_nonneg _
  rw [le_div_iff₀ hnR] at h
  have h4 := mul_le_mul_of_nonneg_left h2 hb0
  refine hle'.trans ((add_le_add h4 h3).trans ?_)
  have hn3 : (n : ℝ) = A.card + (univ \ A).card := by rw [hab]; ring
  rw [hn3] at h ⊢
  have h5 : 0 ≤ ((A.card : ℝ) - (univ \ A).card) ^ 3 := by
    have : 0 ≤ (A.card : ℝ) - (univ \ A).card := by linarith
    positivity
  nlinarith

theorem boundM_one : BoundM (1 / 2) 1 := by
  refine boundM_of le_rfl (show (0 : ℝ) ≤ 3 by norm_num) 1 fun n _ hn G hG e he hX => ?_
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  have hbase : 1 / 2 * (n : ℝ) ^ 3 ≤ (1 / 2 + 3 * (e + 1 / n)) * (n : ℝ) ^ 3 := by
    refine mul_le_mul_of_nonneg_right ?_ hn3.le
    have : 0 ≤ 3 * (e + 1 / (n : ℝ)) := by positivity
    linarith
  rcases G.edges.eq_empty_or_nonempty with h0 | hne
  · have : Sn G 1 = 0 := by
      refine sum_eq_zero fun T _ => ?_
      have : G.nbhd T = ∅ := by simp [KGraph.nbhd, h0]
      rw [this]; simp
    rw [this, mul_zero]
    exact le_trans (by positivity) hbase
  obtain ⟨A, hA⟩ := exists_setup_four (by norm_num) G hG hne
  have hd : ∀ T ∈ (univ : Finset (Fin n)).powersetCard 3, ((G.nbhd T).card : ℝ) ≤ A.card := fun T hT => by
    exact_mod_cast hA.max T (by rw [(mem_powersetCard.1 hT).2])
  have hSn : Sn G 1 * n = ∑ T ∈ (univ : Finset (Fin n)).powersetCard 3, ((G.nbhd T).card : ℝ) := by
    unfold Sn
    rw [sum_mul]
    refine sum_congr rfl fun T _ => ?_
    rw [Real.rpow_one, div_mul_cancel₀ _ hnR.ne']
  rcases lt_or_ge ((A.card : ℝ) / n) (1 / 2) with ha | ha
  · refine le_trans ?_ hbase
    rw [div_lt_iff₀ hnR] at ha
    have h1 : Sn G 1 * n ≤ (n : ℝ) ^ 3 / 6 * (1 / 2 * n) := by
      rw [hSn]
      refine (sum_le_card_nsmul _ _ (1 / 2 * (n : ℝ)) fun T hT => (hd T hT).trans ha.le).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_triples n) (by positivity)
    have h2 : Sn G 1 ≤ (n : ℝ) ^ 3 / 12 := le_of_mul_le_mul_right (by linarith) hnR
    linarith
  · have hE := (abs_le.1 (hX A)).1
    set a := (A.card : ℝ) / n with haa
    have hAn : (A.card : ℝ) = a * n := by rw [haa, div_mul_cancel₀ _ hnR.ne']
    -- the sum of the degrees over `A`, times 4
    have hdeg : ∑ T ∈ (univ : Finset (Fin n)).powersetCard 3, (((T ∩ A).card : ℝ) * (G.nbhd T).card + ((G.nbhd T ∩ A).card : ℝ)) =
        ∑ e ∈ G.edges, 4 * ((e ∩ A).card : ℝ) := by
      have h := sum_nbhd G (by norm_num) (fun T v => ((T ∩ A).card : ℝ) + if v ∈ A then 1 else 0)
      refine Eq.trans (sum_congr rfl fun T _ => ?_) (h.trans (sum_congr rfl fun e he => ?_))
      · rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter]
        ring
      · have hc : ∀ v ∈ e, (((e.erase v ∩ A).card : ℝ) + if v ∈ A then 1 else 0) = ((e ∩ A).card : ℝ) := by
          intro v hv
          split_ifs with hvA
          · have : e.erase v ∩ A = (e ∩ A).erase v := by ext x; simp only [mem_inter, mem_erase]; tauto
            have h2 := card_erase_add_one (mem_inter.2 ⟨hv, hvA⟩)
            rw [this, ← h2]; push_cast; ring
          · have : e.erase v ∩ A = e ∩ A := by
              ext x; simp only [mem_inter, mem_erase]
              constructor
              · tauto
              · rintro ⟨a, b⟩; exact ⟨⟨fun h => hvA (h ▸ b), a⟩, b⟩
            rw [this, add_zero]
        rw [sum_congr rfl hc, sum_const, G.card_eq e he, nsmul_eq_mul]; norm_num
    have hodd : ∑ e ∈ G.edges, ((e ∩ A).card : ℝ) ≤ a * n * ((n : ℝ) ^ 3 / 12) := by
      have h := sum_nbhd G (by norm_num) (fun T _ => if Odd (typ A T) then (1 : ℝ) else 0)
      have h1 : ∑ e ∈ G.edges, ((e ∩ A).card : ℝ) ≤ ∑ e ∈ G.edges, ∑ v ∈ e, (if Odd (typ A (e.erase v)) then (1 : ℝ) else 0) := by
        refine sum_le_sum fun e he => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast card_inter_le_odd A e (G.card_eq e he) (not_subset_of_setup hA he)
      refine h1.trans (h.symm.le.trans ?_)
      have h2 : ∀ T ∈ (univ : Finset (Fin n)).powersetCard (4 - 1), ∑ _v ∈ G.nbhd T, (if Odd (typ A T) then (1 : ℝ) else 0) ≤
          if Odd (typ A T) then (A.card : ℝ) else 0 := by
        intro T hT
        split_ifs
        · rw [sum_const, nsmul_eq_mul, mul_one]; exact hd T hT
        · simp
      refine (sum_le_sum h2).trans ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, hAn, mul_comm]
      exact mul_le_mul_of_nonneg_left (card_odd_triples hn A ha) (by rw [← hAn]; exact Nat.cast_nonneg _)
    have hEe : equalErr G 1 A * n = ∑ e ∈ G.edges, 4 * ((e ∩ A).card : ℝ) - 4 * a * (Sn G 1 * n) := by
      rw [← hdeg, hSn, mul_sum, ← sum_sub_distrib]
      unfold equalErr
      rw [sum_mul]
      refine sum_congr rfl fun T _ => ?_
      rw [Real.rpow_one, sub_self, Real.rpow_zero, ← haa]
      field_simp
      ring
    rw [← mul_sum] at hEe
    have h1 : 4 * a * (Sn G 1 * n) ≤ 4 * (a * n * ((n : ℝ) ^ 3 / 12)) + e * (n : ℝ) ^ 3 * n := by
      have := mul_le_mul_of_nonneg_right hE hnR.le
      linarith
    have h2 : 4 * a * Sn G 1 ≤ 4 * a * ((n : ℝ) ^ 3 / 12) + e * (n : ℝ) ^ 3 := le_of_mul_le_mul_right (by linarith) hnR
    have h3 : e * (n : ℝ) ^ 3 ≤ 4 * a * (e * (n : ℝ) ^ 3 / 2) := by
      have : 0 ≤ e * (n : ℝ) ^ 3 := by positivity
      nlinarith
    have h4 : Sn G 1 ≤ (n : ℝ) ^ 3 / 12 + e * (n : ℝ) ^ 3 / 2 := le_of_mul_le_mul_left (by linarith) (show 0 < 4 * a by linarith)
    have h5 : 0 ≤ 1 / (n : ℝ) * (n : ℝ) ^ 3 := by positivity
    linarith

theorem edgeDensity : EdgeDensity := by
  intro n G hG
  have h := boundM_one n G hG
  rw [S_one G (by norm_num), show (3 : ℝ) + 1 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  push_cast at h
  linarith

end Powers
