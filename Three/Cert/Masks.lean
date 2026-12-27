import Three.Cert.Spec

/-!
# The classes of coloured 3-graphs on five vertices

`classify`: a coloured `3`-graph on five vertices with independent neighbourhoods and no edge in the first colour is, up to a
permutation of the vertices, one of the list `cls`. For the proof, sort the colours and choose a permutation with the smallest mask.
-/

namespace Three.Cert
open Finset

/-- An edge indicator of a `3`-graph with independent neighbourhoods: values `0, 1`, symmetric, zero on repeated vertices, and no
three neighbours of a pair form an edge. -/
structure Good {ι : Type*} (β : ι → ι → ι → ℕ) : Prop where
  le_one : ∀ i j k, β i j k ≤ 1
  s12 : ∀ i j k, β i j k = β j i k
  s23 : ∀ i j k, β i j k = β i k j
  irr : ∀ i k, β i i k = 0
  free : ∀ x y a b c, β x y a = 1 → β x y b = 1 → β x y c = 1 → β a b c = 0

theorem Good.comp {ι κ : Type*} {β : ι → ι → ι → ℕ} (h : Good β) (f : κ → ι) : Good fun a b c => β (f a) (f b) (f c) :=
  ⟨fun _ _ _ => h.le_one _ _ _, fun _ _ _ => h.s12 _ _ _, fun _ _ _ => h.s23 _ _ _, fun _ _ => h.irr _ _,
    fun _ _ _ _ _ => h.free _ _ _ _ _⟩

/-- A property of triples that is invariant under transpositions holds everywhere if it holds for increasing triples and for triples
whose first two entries agree. -/
theorem sym3 {P : ℕ → ℕ → ℕ → Prop} (h12 : ∀ i j k, P i j k → P j i k) (h23 : ∀ i j k, P i j k → P i k j)
    (hs : ∀ i j k, i < j → j < k → P i j k) (hd : ∀ i k, P i i k) (i j k : ℕ) : P i j k := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rcases lt_trichotomy j k with hjk | rfl | hjk
    · exact hs i j k hij hjk
    · exact h12 _ _ _ (h23 _ _ _ (hd j i))
    · rcases lt_trichotomy i k with hik | rfl | hik
      · exact h23 _ _ _ (hs i k j hik hjk)
      · exact h23 _ _ _ (hd i j)
      · exact h23 _ _ _ (h12 _ _ _ (hs k i j hik hij))
  · exact hd i k
  · rcases lt_trichotomy i k with hik | rfl | hik
    · exact h12 _ _ _ (hs j i k hij hik)
    · exact h23 _ _ _ (hd i j)
    · rcases lt_trichotomy j k with hjk | rfl | hjk
      · exact h12 _ _ _ (h23 _ _ _ (hs j k i hjk hik))
      · exact h12 _ _ _ (h23 _ _ _ (hd j i))
      · exact h12 _ _ _ (h23 _ _ _ (h12 _ _ _ (hs k j i hjk hij)))

theorem idx_facts : ∀ i < 5, ∀ j < 5, ∀ k < 5, idx i j k = idx j i k ∧ idx i j k = idx i k j ∧ (i = j → idx i j k = 31) := by
  decide +kernel

theorem bit_def (m i j k : ℕ) : bit m i j k = m / 2 ^ idx i j k % 2 := by
  rw [← Nat.shiftRight_eq_div_pow]; rfl

theorem mk_def (β : ℕ → ℕ → ℕ → ℕ) : mk β = β 0 1 2 + 2 * (β 0 1 3 + 2 * (β 0 2 3 + 2 * (β 1 2 3 + 2 * (β 0 1 4 + 2 * (β 0 2 4
    + 2 * (β 1 2 4 + 2 * (β 0 3 4 + 2 * (β 1 3 4 + 2 * β 2 3 4)))))))) := rfl

theorem mk_lt {β : ℕ → ℕ → ℕ → ℕ} (h : ∀ i j k, β i j k ≤ 1) : mk β < 1024 := by
  rw [mk_def]
  have := h 0 1 2; have := h 0 1 3; have := h 0 2 3; have := h 1 2 3; have := h 0 1 4
  have := h 0 2 4; have := h 1 2 4; have := h 0 3 4; have := h 1 3 4; have := h 2 3 4
  omega

theorem bit_mk {β : ℕ → ℕ → ℕ → ℕ} (hβ : Good β) : ∀ i j k, i < 5 → j < 5 → k < 5 → bit (mk β) i j k = β i j k := by
  refine sym3 (P := fun i j k => i < 5 → j < 5 → k < 5 → bit (mk β) i j k = β i j k) ?_ ?_ ?_ ?_
  · intro i j k h hj hi hk
    rw [← hβ.s12, ← h hi hj hk]; unfold bit; rw [(idx_facts i hi j hj k hk).1]
  · intro i j k h hi hk hj
    rw [← hβ.s23, ← h hi hj hk]; unfold bit; rw [(idx_facts i hi j hj k hk).2.1]
  · intro i j k hij hjk _ _ hk
    have h := hβ.le_one
    have := h 0 1 2; have := h 0 1 3; have := h 0 2 3; have := h 1 2 3; have := h 0 1 4
    have := h 0 2 4; have := h 1 2 4; have := h 0 3 4; have := h 1 3 4; have := h 2 3 4
    rw [bit_def, mk_def]
    have i0 : idx 0 1 2 = 0 := by decide +kernel
    have i1 : idx 0 1 3 = 1 := by decide +kernel
    have i2 : idx 0 2 3 = 2 := by decide +kernel
    have i3 : idx 1 2 3 = 3 := by decide +kernel
    have i4 : idx 0 1 4 = 4 := by decide +kernel
    have i5 : idx 0 2 4 = 5 := by decide +kernel
    have i6 : idx 1 2 4 = 6 := by decide +kernel
    have i7 : idx 0 3 4 = 7 := by decide +kernel
    have i8 : idx 1 3 4 = 8 := by decide +kernel
    have i9 : idx 2 3 4 = 9 := by decide +kernel
    interval_cases k <;> interval_cases j <;> interval_cases i <;>
      simp only [i0, i1, i2, i3, i4, i5, i6, i7, i8, i9] <;> omega
  · intro i k hi _ hk
    rw [bit_def, (idx_facts i hi i hi k hk).2.2 rfl, hβ.irr, Nat.div_eq_of_lt (lt_trans (mk_lt hβ.le_one) (by norm_num))]

theorem mk_congr {β γ : ℕ → ℕ → ℕ → ℕ} (h : ∀ i j k, i < 5 → j < 5 → k < 5 → β i j k = γ i j k) : mk β = mk γ := by
  simp only [mk_def]
  rw [h 0 1 2, h 0 1 3, h 0 2 3, h 1 2 3, h 0 1 4, h 0 2 4, h 1 2 4, h 0 3 4, h 1 3 4, h 2 3 4] <;> norm_num

/-- The element of `Fin 5` with value `i % 5`. -/
def toF (i : ℕ) : Fin 5 := ⟨i % 5, Nat.mod_lt _ (by norm_num)⟩

@[simp] theorem toF_val (i : Fin 5) : toF i = i := Fin.ext (Nat.mod_eq_of_lt i.2)

theorem val_toF {i : ℕ} (h : i < 5) : (toF i : ℕ) = i := Nat.mod_eq_of_lt h

theorem mono_col : ∀ g : Fin 5 → Fin 2, (∀ i j, i ≤ j → g i ≤ g j) → ∃ s < 6, ∀ i : Fin 5, (g i : ℕ) = col s i := by
  decide +kernel

theorem sort_col {κ : Fin 5 → ℕ} (hκ : ∀ i, κ i ≤ 1) :
    ∃ σ : Equiv.Perm (Fin 5), ∃ s < 6, ∀ i, κ (σ i) = col s i := by
  let g : Fin 5 → Fin 2 := fun i => ⟨κ i, Nat.lt_succ_of_le (hκ i)⟩
  obtain ⟨s, hs, h⟩ := mono_col (g ∘ Tuple.sort g) fun i j hij => Tuple.monotone_sort g hij
  exact ⟨Tuple.sort g, s, hs, h⟩

theorem allT_of {f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (h : ∀ i j k x y, i < j → j < k → k < 5 → x < 5 → y < 5 → f i j k x y = true) : allT f = true := by
  unfold allT
  simp only [Bool.and_eq_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem swp_toF : ∀ t < 4, ∀ i < 5, toF (swp t i) = Equiv.swap (toF t) (toF (t + 1)) (toF i) ∧ swp t i < 5 := by
  decide +kernel

theorem mem_spec {x : ℕ} {l : List ℕ} (h : mem x l = true) : x ∈ l := by
  induction l with
  | nil => simp [mem] at h
  | cons y l ih =>
    simp only [mem, Bool.cond_eq_ite, Nat.beq_eq] at h
    split_ifs at h with h1
    · simp [h1]
    · exact List.mem_cons_of_mem _ (ih h)

theorem col_eq (s i : ℕ) : col s i = if s ≤ i then 1 else 0 := by
  unfold col; rw [Bool.cond_eq_ite]; simp only [Nat.ble_eq]

theorem classify {κ : Fin 5 → ℕ} {β : Fin 5 → Fin 5 → Fin 5 → ℕ} (hκ : ∀ i, κ i ≤ 1) (hβ : Good β)
    (hA : ∀ i j k, κ i = 0 → κ j = 0 → κ k = 0 → β i j k = 0) :
    ∃ σ : Equiv.Perm (Fin 5), ∃ x ∈ cls, (∀ i, κ (σ i) = col (x / 1024) i) ∧
      ∀ i j k, β (σ i) (σ j) (σ k) = bit (x % 1024) i j k := by
  obtain ⟨σ₀, s, hs, h₀⟩ := sort_col hκ
  let b : Equiv.Perm (Fin 5) → ℕ → ℕ → ℕ → ℕ := fun σ i j k => β (σ (toF i)) (σ (toF j)) (σ (toF k))
  have hb : ∀ σ, Good (b σ) := fun σ => hβ.comp fun i : ℕ => σ (toF i)
  obtain ⟨σ, hσ, hmin⟩ := Finset.exists_min_image (univ.filter fun σ : Equiv.Perm (Fin 5) => ∀ i, κ (σ i) = col s i)
    (fun σ => mk (b σ)) ⟨σ₀, by simpa using h₀⟩
  have hσ : ∀ i, κ (σ i) = col s i := by simpa using hσ
  have hm := mk_lt (hb σ).le_one
  have hbit := bit_mk (hb σ)
  have hc : cand s (mk (b σ)) = true := by
    unfold cand
    rw [cond_true_iff]
    refine ⟨allT_of fun i j k x y hij hjk hk hx hy => ?_, ?_⟩
    · rw [hbit i j k (by omega) (by omega) hk, hbit x y i hx hy (by omega), hbit x y j hx hy (by omega), hbit x y k hx hy hk,
        Bool.cond_eq_ite]
      simp only [Nat.beq_eq]
      split_ifs with h1
      · have h2 : s ≤ k := by
          by_contra h2
          have c0 : ∀ i < 5, i < s → κ (σ (toF i)) = 0 := by
            intro i hi his
            rw [hσ, val_toF hi, col_eq, ite_eq_right (by omega)]
          have := hA _ _ _ (c0 i (by omega) (by omega)) (c0 j (by omega) (by omega)) (c0 k hk (by omega))
          simp only [b] at h1; omega
        rw [show Nat.ble s k = true from by rw [Nat.ble_eq]; exact h2, Bool.cond_true]
        by_contra h3
        simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, Nat.beq_eq] at h3
        have := (hb σ).free _ _ _ _ _ h3.1 h3.2.1 h3.2.2
        omega
      · rfl
    · have key : ∀ t < 4, minT s (mk (b σ)) t = true := by
        intro t ht
        unfold minT
        rw [Bool.cond_eq_ite]
        simp only [Nat.beq_eq]
        split_ifs with h1
        · rw [Nat.ble_eq]
          have hmem : σ * Equiv.swap (toF t) (toF (t + 1)) ∈ univ.filter fun σ : Equiv.Perm (Fin 5) => ∀ i, κ (σ i) = col s i := by
            simp only [mem_filter, mem_univ, true_and, Equiv.Perm.mul_apply]
            intro i
            rw [hσ]
            by_cases e1 : i = toF t
            · rw [e1, Equiv.swap_apply_left, val_toF (by omega), val_toF (by omega)]; exact h1.symm
            by_cases e2 : i = toF (t + 1)
            · rw [e2, Equiv.swap_apply_right, val_toF (by omega), val_toF (by omega)]; exact h1
            rw [Equiv.swap_apply_of_ne_of_ne e1 e2]
          refine le_trans (hmin _ hmem) (le_of_eq (mk_congr fun i j k hi hj hk => ?_))
          obtain ⟨e1, l1⟩ := swp_toF t ht i hi
          obtain ⟨e2, l2⟩ := swp_toF t ht j hj
          obtain ⟨e3, l3⟩ := swp_toF t ht k hk
          rw [hbit _ _ _ l1 l2 l3]
          simp only [b, e1, e2, e3, Equiv.Perm.mul_apply]
        · rfl
      simp only [Bool.and_eq_true]
      exact ⟨key 0 (by norm_num), key 1 (by norm_num), key 2 (by norm_num), key 3 (by norm_num)⟩
  have hcls := all_spec (all_spec cls_ok s hs) (mk (b σ)) hm
  rw [hc, Bool.cond_true] at hcls
  have hmem := mem_spec hcls
  have e : Nat.add (Nat.mul 1024 s) (mk (b σ)) = 1024 * s + mk (b σ) := rfl
  rw [e] at hmem
  refine ⟨σ, _, hmem, fun i => ?_, fun i j k => ?_⟩
  · rw [show (1024 * s + mk (b σ)) / 1024 = s by omega]; exact hσ i
  · rw [show (1024 * s + mk (b σ)) % 1024 = mk (b σ) by omega, hbit i j k i.2 j.2 k.2]
    simp only [b, toF_val]

end Three.Cert
