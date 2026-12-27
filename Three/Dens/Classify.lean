import Three.Dens.Bits
import Three.Dens.Wit5
import Three.Dens.Wit6a
import Three.Dens.Wit6b

/-!
# Classification of the free `3`-graphs on six vertices

Every good edge indicator on six vertices is the pullback of one of the 426 representatives
`rep6 r` under a permutation.  The proof goes through five vertices: the restriction to
`{0, …, 4}` is the pullback of one of 22 representatives (`w5_ok`), and every free extension of
such a representative by a sixth vertex is the pullback of one of the 426 (`w6_ok_*`).
-/

namespace Three.Dens

theorem anyForb_spec {m : ℕ} {L : List ℕ} (h : anyForb m L = true) :
    ∃ w ∈ L, forbAt m w = true := by
  induction L with
  | nil => simp [anyForb] at h
  | cons w ws ih =>
    simp only [anyForb, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨w, by simp, h⟩
    · obtain ⟨w', hw', h'⟩ := ih h
      exact ⟨w', by simp [hw'], h'⟩

theorem forb5_digits : ∀ w ∈ FORB5,
    dig w 0 < 5 ∧ dig w 1 < 5 ∧ dig w 2 < 5 ∧ dig w 3 < 5 ∧ dig w 4 < 5 := by
  decide +kernel

theorem forb6_digits : ∀ w ∈ FORB6,
    dig w 0 < 6 ∧ dig w 1 < 6 ∧ dig w 2 < 6 ∧ dig w 3 < 6 ∧ dig w 4 < 6 := by
  decide +kernel

/-- A mask that agrees on `{0, …, n - 1}` with a good indicator contains none of the
configurations on these vertices. -/
theorem not_anyForb {β : ℕ → ℕ → ℕ → ℕ} (hβ : Good β) {m n : ℕ} {L : List ℕ}
    (hL : ∀ w ∈ L, dig w 0 < n ∧ dig w 1 < n ∧ dig w 2 < n ∧ dig w 3 < n ∧ dig w 4 < n)
    (hm : ∀ i j k, i < n → j < n → k < n → bit m i j k = β i j k) : anyForb m L = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  obtain ⟨w, hw, h⟩ := anyForb_spec h
  obtain ⟨h0, h1, h2, h3, h4⟩ := hL w hw
  simp only [forbAt, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨a, b, c, d⟩ := h
  rw [hm _ _ _ h0 h1 h2] at a
  rw [hm _ _ _ h0 h1 h3] at b
  rw [hm _ _ _ h0 h1 h4] at c
  rw [hm _ _ _ h2 h3 h4] at d
  have := hβ.free _ _ _ _ _ a b c
  omega

/-- The digits of a word that passes `permOK` form a permutation. -/
theorem perm_of_permOK {w : ℕ} (h : permOK w = true) :
    ∃ σ : Equiv.Perm (Fin 6), ∀ i : Fin 6, (σ i : ℕ) = dig w i := by
  simp only [permOK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', nbeq] at h
  obtain ⟨a0, a1, a2, a3, a4, a5, b01, b02, b03, b04, b05, b12, b13, b14, b15, b23, b24, b25,
    b34, b35, b45⟩ := h
  have hlt : ∀ i < 6, dig w i < 6 := by
    intro i hi; interval_cases i <;> assumption
  have hne : ∀ i < 6, ∀ j < 6, dig w i = dig w j → i = j := by
    intro i hi j hj; interval_cases i <;> interval_cases j <;> omega
  let f : Fin 6 → Fin 6 := fun i => ⟨dig w i, hlt i i.2⟩
  have hf : Function.Injective f := fun i j hij =>
    Fin.ext (hne i i.2 j j.2 (congrArg Fin.val hij))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun i => rfl⟩

theorem eq5_spec {m r w : ℕ} (h : eq5 m r w = true) : ∀ i j k, i < j → j < k → k < 5 →
    bit m i j k = bit r (dig w i) (dig w j) (dig w k) := by
  simp only [eq5, e3, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  intro i j k hij hjk hk
  interval_cases k <;> interval_cases j <;> interval_cases i <;> assumption

theorem eq6_spec {m r w : ℕ} (h : eq6 m r w = true) : ∀ i j k, i < j → j < k → k < 6 →
    bit m i j k = bit r (dig w i) (dig w j) (dig w k) := by
  simp only [eq6, Bool.and_eq_true] at h
  obtain ⟨h5, h⟩ := h
  simp only [e3, Nat.beq_eq] at h
  obtain ⟨h1, h2, h3, h4, h5', h6, h7, h8, h9, h10⟩ := h
  intro i j k hij hjk hk
  by_cases hk5 : k < 5
  · exact eq5_spec h5 i j k hij hjk hk5
  · obtain rfl : k = 5 := by omega
    interval_cases j <;> interval_cases i <;> assumption

/-- A pullback relation that is known for increasing triples holds for all triples. -/
theorem ext_sym {m r n : ℕ} {d : ℕ → ℕ} (hn : n ≤ 6) (hm : m < 2 ^ 31) (hr : r < 2 ^ 31)
    (hd : ∀ i < n, d i < 6)
    (h : ∀ i j k, i < j → j < k → k < n → bit m i j k = bit r (d i) (d j) (d k)) :
    ∀ i j k, i < n → j < n → k < n → bit m i j k = bit r (d i) (d j) (d k) := by
  intro i j k
  refine sym3
    (P := fun i j k => i < n → j < n → k < n → bit m i j k = bit r (d i) (d j) (d k))
    ?_ ?_ ?_ ?_ i j k
  · intro i j k h hj hi hk
    rw [bit_s12 m (by omega) (by omega) (by omega), bit_s12 r (hd j hj) (hd i hi) (hd k hk)]
    exact h hi hj hk
  · intro i j k h hi hk hj
    rw [bit_s23 m (by omega) (by omega) (by omega), bit_s23 r (hd i hi) (hd k hk) (hd j hj)]
    exact h hi hj hk
  · intro i j k hij hjk _ _ hk
    exact h i j k hij hjk hk
  · intro i k hi _ hk
    rw [bit_irr hm (by omega) (by omega), bit_irr hr (hd i hi) (hd k hk)]

theorem idx_lt5 : ∀ i < 5, ∀ j < 5, ∀ k < 5, idx i j k < 10 ∨ idx i j k = 31 := by
  decide +kernel

/-- The low ten bits of a mask describe its restriction to `{0, …, 4}`. -/
theorem bit_mod {m : ℕ} (hm : m < 2 ^ 20) {i j k : ℕ} (hi : i < 5) (hj : j < 5) (hk : k < 5) :
    bit (m % 1024) i j k = bit m i j k := by
  rw [bit_eq_testBit, bit_eq_testBit, show (1024 : ℕ) = 2 ^ 10 by norm_num,
    Nat.testBit_mod_two_pow]
  rcases idx_lt5 i hi j hj k hk with h | h
  · simp [h]
  · rw [h, Nat.testBit_lt_two_pow (lt_trans hm (by norm_num))]; simp

theorem rep5_lt (i : ℕ) : rep5 i < 1024 := Nat.mod_lt _ (by norm_num)

theorem rep6_lt (i : ℕ) : rep6 i < 2 ^ 20 := Nat.mod_lt _ (by norm_num)

theorem w6_all : ∀ ri < 22, ∀ link < 1024, ∃ W, w6chk W (rep5 ri) link = true := by
  intro ri hri link hl
  interval_cases ri
  · exact ⟨W6_0, allFrom_spec w6_ok_0 link (Nat.zero_le _) (by omega)⟩
  · exact ⟨W6_1, allFrom_spec w6_ok_1 link (Nat.zero_le _) (by omega)⟩
  · exact ⟨W6_2, allFrom_spec w6_ok_2 link (Nat.zero_le _) (by omega)⟩
  · exact ⟨W6_3, allFrom_spec w6_ok_3 link (Nat.zero_le _) (by omega)⟩
  · exact ⟨W6_4, allFrom_spec w6_ok_4 link (Nat.zero_le _) (by omega)⟩
  · exact ⟨W6_5, allFrom_spec w6_ok_5 link (Nat.zero_le _) (by omega)⟩
  · exact ⟨W6_6, allFrom_spec w6_ok_6 link (Nat.zero_le _) (by omega)⟩
  · exact ⟨W6_7, allFrom_spec w6_ok_7 link (Nat.zero_le _) (by omega)⟩
  · exact ⟨W6_8, allFrom_spec w6_ok_8 link (Nat.zero_le _) (by omega)⟩
  · exact ⟨W6_9, allFrom_spec w6_ok_9 link (Nat.zero_le _) (by omega)⟩
  · exact ⟨W6_10, allFrom_spec w6_ok_10 link (Nat.zero_le _) (by omega)⟩
  · exact ⟨W6_11, allFrom_spec w6_ok_11 link (Nat.zero_le _) (by omega)⟩
  · exact ⟨W6_12, allFrom_spec w6_ok_12 link (Nat.zero_le _) (by omega)⟩
  · exact ⟨W6_13, allFrom_spec w6_ok_13 link (Nat.zero_le _) (by omega)⟩
  · exact ⟨W6_14, allFrom_spec w6_ok_14 link (Nat.zero_le _) (by omega)⟩
  · exact ⟨W6_15, allFrom_spec w6_ok_15 link (Nat.zero_le _) (by omega)⟩
  · exact ⟨W6_16, allFrom_spec w6_ok_16 link (Nat.zero_le _) (by omega)⟩
  · exact ⟨W6_17, allFrom_spec w6_ok_17 link (Nat.zero_le _) (by omega)⟩
  · exact ⟨W6_18, allFrom_spec w6_ok_18 link (Nat.zero_le _) (by omega)⟩
  · exact ⟨W6_19, allFrom_spec w6_ok_19 link (Nat.zero_le _) (by omega)⟩
  · exact ⟨W6_20, allFrom_spec w6_ok_20 link (Nat.zero_le _) (by omega)⟩
  · exact ⟨W6_21, allFrom_spec w6_ok_21 link (Nat.zero_le _) (by omega)⟩

/-- The classification, for indicators on the natural numbers. -/
theorem classify' {β : ℕ → ℕ → ℕ → ℕ} (hβ : Good β) :
    ∃ r < 426, ∃ σ : Equiv.Perm (Fin 6), ∀ i j k : Fin 6,
      β i j k = bit (rep6 r) (σ i) (σ j) (σ k) := by
  obtain ⟨m, hm, hmβ⟩ := exists_mask hβ
  -- five vertices
  have h5 := allFrom_spec w5_ok (m % 1024) (Nat.zero_le _) (by omega)
  simp only [w5chk, Bool.or_eq_true] at h5
  have hnf5 : anyForb (m % 1024) FORB5 = false :=
    not_anyForb hβ forb5_digits fun i j k hi hj hk => by
      rw [bit_mod hm hi hj hk]; exact hmβ i j k (by omega) (by omega) (by omega)
  rcases h5 with h5 | h5
  · rw [hnf5] at h5; exact absurd h5 (by simp)
  generalize field32 W5 (m % 1024) = e at h5
  simp only [wOK5, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.shiftRight_eq] at h5
  obtain ⟨hri, hperm, hfix, heq⟩ := h5
  obtain ⟨σ', hσ'⟩ := perm_of_permOK hperm
  have hσ5 : σ' 5 = 5 := Fin.ext (by rw [hσ' 5]; exact hfix)
  have hd5 : ∀ i < 5, dig e i < 6 := fun i hi => by
    rw [← hσ' ⟨i, by omega⟩]; exact (σ' _).2
  have h5all := ext_sym (n := 5) (by norm_num)
    (lt_of_lt_of_le (Nat.mod_lt m (by norm_num : 0 < 1024)) (by norm_num))
    (lt_trans (rep5_lt _) (by norm_num)) hd5 (eq5_spec heq)
  -- move the five-vertex part to its representative
  let s : ℕ → ℕ := fun i => (σ'.symm (toF i) : ℕ)
  have hs : ∀ i, i < 5 → s i < 5 ∧ dig e (s i) = i := by
    intro i hi
    have h1 : σ'.symm (toF i) ≠ 5 := fun h => by
      have h2 : toF i = σ' 5 := by rw [← h]; simp
      rw [hσ5] at h2
      have := congrArg Fin.val h2
      rw [val_toF (by omega)] at this
      simp at this; omega
    have h3 : (σ'.symm (toF i) : ℕ) ≠ 5 := fun h => h1 (Fin.ext h)
    have h4 := (σ'.symm (toF i)).2
    refine ⟨by simp only [s]; omega, ?_⟩
    simp only [s]
    rw [← hσ', Equiv.apply_symm_apply, val_toF (by omega)]
  have hs6 : ∀ i, s i < 6 := fun i => (σ'.symm (toF i)).2
  have hβ'' : Good fun i j k => β (s i) (s j) (s k) := hβ.comp s
  obtain ⟨m'', hm'', hmβ''⟩ := exists_mask hβ''
  have hlow : ∀ i j k, i < 5 → j < 5 → k < 5 →
      bit m'' i j k = bit (rep5 (e >>> 18)) i j k := by
    intro i j k hi hj hk
    rw [hmβ'' i j k (by omega) (by omega) (by omega),
      ← hmβ (s i) (s j) (s k) (hs6 i) (hs6 j) (hs6 k),
      ← bit_mod hm (hs i hi).1 (hs j hj).1 (hs k hk).1,
      h5all _ _ _ (hs i hi).1 (hs j hj).1 (hs k hk).1, (hs i hi).2, (hs j hj).2, (hs k hk).2]
  have hmod : m'' % 1024 = rep5 (e >>> 18) := by
    apply Nat.eq_of_testBit_eq
    intro t
    rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, Nat.testBit_mod_two_pow]
    by_cases ht : t < 10
    · obtain ⟨h1, h2, h3, h4, h5⟩ := tri_facts t (by omega)
      have := hlow (tri t).1 (tri t).2.1 (tri t).2.2 (by have := h5 ht; omega)
        (by have := h5 ht; omega) (h5 ht)
      rw [bit_eq_testBit, bit_eq_testBit, h4] at this
      simp only [ht, decide_true, Bool.true_and]
      revert this
      cases m''.testBit t <;> cases (rep5 (e >>> 18)).testBit t <;> simp
    · simp only [ht, decide_false, Bool.false_and]
      have h10 : (1024 : ℕ) ≤ 2 ^ t :=
        calc (1024 : ℕ) = 2 ^ 10 := by norm_num
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (rep5_lt _) h10)).symm
  -- six vertices
  obtain ⟨W, h6⟩ := w6_all (e >>> 18) hri (m'' / 1024) (by omega)
  have hm6 : Nat.add (rep5 (e >>> 18)) (Nat.mul (m'' / 1024) 1024) = m'' := by
    show rep5 (e >>> 18) + m'' / 1024 * 1024 = m''
    omega
  simp only [w6chk, hm6, Bool.or_eq_true] at h6
  have hnf6 : anyForb m'' FORB6 = false := not_anyForb hβ'' forb6_digits hmβ''
  rcases h6 with h6 | h6
  · rw [hnf6] at h6; exact absurd h6 (by simp)
  generalize field32 W (m'' / 1024) = e6 at h6
  simp only [wOK6, Bool.and_eq_true, Nat.blt_eq, Nat.shiftRight_eq] at h6
  obtain ⟨hr, hperm6, heq6⟩ := h6
  obtain ⟨τ, hτ⟩ := perm_of_permOK hperm6
  have hd6 : ∀ i < 6, dig e6 i < 6 := fun i hi => by
    rw [← hτ ⟨i, hi⟩]; exact (τ _).2
  have h6all := ext_sym (n := 6) le_rfl (lt_trans hm'' (by norm_num))
    (lt_trans (rep6_lt _) (by norm_num)) hd6 (eq6_spec heq6)
  refine ⟨e6 >>> 18, hr, σ'.trans τ, fun i j k => ?_⟩
  have hs' : ∀ i : Fin 6, s (σ' i) = i := fun i => by simp [s]
  calc β i j k = β (s (σ' i)) (s (σ' j)) (s (σ' k)) := by rw [hs', hs', hs']
    _ = bit m'' (σ' i) (σ' j) (σ' k) := (hmβ'' _ _ _ (σ' i).2 (σ' j).2 (σ' k).2).symm
    _ = bit (rep6 (e6 >>> 18)) (dig e6 (σ' i)) (dig e6 (σ' j)) (dig e6 (σ' k)) :=
      h6all _ _ _ (σ' i).2 (σ' j).2 (σ' k).2
    _ = _ := by rw [← hτ, ← hτ, ← hτ]; rfl

/-- **Classification.** A good edge indicator on six vertices is the pullback of one of the
426 representatives under a permutation. -/
theorem classify {β : Fin 6 → Fin 6 → Fin 6 → ℕ} (hβ : Good β) :
    ∃ r < 426, ∃ σ : Equiv.Perm (Fin 6), ∀ i j k : Fin 6,
      β i j k = bit (rep6 r) (σ i) (σ j) (σ k) := by
  obtain ⟨r, hr, σ, h⟩ := classify' (hβ.comp toF)
  exact ⟨r, hr, σ, fun i j k => by simpa using h i j k⟩

end Three.Dens
