import Powers.Base

/-!
# The construction of Kim and Roush, and its codegree sums

`KR k c r`: the `k`-sets that meet every colour class of `c : V → ZMod h` and whose colours do not add up to `r`.
Instead of the best `r` we use the sum over all `r`.
-/

namespace Powers

open Finset

set_option linter.unusedSectionVars false

variable {k h : ℕ} [NeZero h] {V : Type*} [Fintype V] [DecidableEq V]

/-- The `k`-graph of all `k`-sets that meet every colour class and whose colours do not add up to `r`. -/
def KR (k : ℕ) (c : V → ZMod h) (r : ZMod h) : KGraph k V where
  edges := ((univ : Finset V).powersetCard k).filter fun S => S.image c = univ ∧ ∑ v ∈ S, c v ≠ r
  card_eq := fun _ he => (mem_powersetCard.1 (mem_filter.1 he).1).2

theorem mem_KR {c : V → ZMod h} {r : ZMod h} {S : Finset V} :
    S ∈ (KR k c r).edges ↔ S.card = k ∧ S.image c = univ ∧ ∑ v ∈ S, c v ≠ r := by
  simp [KR, mem_powersetCard]

/-- `N(T)` misses the colour class of `r - ∑ v ∈ T, c v`, and every edge meets this class. -/
theorem KR_indep (c : V → ZMod h) (r : ZMod h) : (KR k c r).IndepNbhds := by
  intro T hT e he hsub
  have h1 := (mem_KR.1 he).2.1
  have h2 : r - ∑ v ∈ T, c v ∈ e.image c := by rw [h1]; exact mem_univ _
  obtain ⟨v, hv, hcv⟩ := mem_image.1 h2
  have h3 : insert v T ∈ (KR k c r).edges := mem_nbhd.1 (hsub hv)
  obtain ⟨h4, -, h5⟩ := mem_KR.1 h3
  have h6 : v ∉ T := by
    intro hvT
    rw [insert_eq_of_mem hvT] at h4
    omega
  rw [sum_insert h6, hcv] at h5
  exact h5 (by ring)

/-- The size of a colour class. -/
def cnt (c : V → ZMod h) (i : ZMod h) : ℕ := (univ.filter fun v => c v = i).card

theorem sum_cnt (c : V → ZMod h) : ∑ i, cnt c i = Fintype.card V := by
  have := card_eq_sum_card_fiberwise (s := (univ : Finset V)) (t := (univ : Finset (ZMod h))) (f := c) (fun _ _ => mem_coe.2 (mem_univ _))
  rw [← card_univ, this]
  rfl

/-- The codegree of a set that meets every class. -/
theorem codeg_full (hk : 1 ≤ k) (c : V → ZMod h) (r : ZMod h) {T : Finset V} (hT : T.card = k - 1) (hc : T.image c = univ) :
    Fintype.card V ≤ ((KR k c r).nbhd T).card + cnt c (r - ∑ v ∈ T, c v) + k := by
  have h1 : (univ : Finset V) ⊆ ((KR k c r).nbhd T ∪ univ.filter fun v => c v = r - ∑ v ∈ T, c v) ∪ T := by
    intro v _
    by_cases hvT : v ∈ T
    · exact mem_union_right _ hvT
    by_cases hv : c v = r - ∑ v ∈ T, c v
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, hv⟩))
    refine mem_union_left _ (mem_union_left _ (mem_nbhd.2 (mem_KR.2 ⟨?_, ?_, ?_⟩)))
    · rw [card_insert_of_notMem hvT, hT]; omega
    · rw [image_insert, hc]; exact insert_eq_of_mem (mem_univ _)
    · rw [sum_insert hvT]
      intro h
      exact hv (by rw [← h]; ring)
  have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_univ, hT] at h2
  unfold cnt
  omega

/-- The codegree of a set that misses exactly the class `m`. -/
theorem codeg_miss (hk : 1 ≤ k) (c : V → ZMod h) (r : ZMod h) {T : Finset V} (hT : T.card = k - 1) {m : ZMod h}
    (hc : T.image c = univ.erase m) (hr : r ≠ m + ∑ v ∈ T, c v) :
    cnt c m ≤ ((KR k c r).nbhd T).card := by
  refine card_le_card fun v hv => ?_
  have hv := (mem_filter.1 hv).2
  have hvT : v ∉ T := by
    intro h
    have := mem_image_of_mem c h
    rw [hc, hv] at this
    simp at this
  refine mem_nbhd.2 (mem_KR.2 ⟨?_, ?_, ?_⟩)
  · rw [card_insert_of_notMem hvT, hT]; omega
  · rw [image_insert, hc, hv]; exact insert_erase (mem_univ _)
  · rw [sum_insert hvT, hv]; exact hr.symm

/-- The lower bound for the sum over `r` of the `p`-th powers of the codegrees of a set with the set `I` of colours. -/
noncomputable def psi (k n : ℕ) (d : ZMod h → ℕ) (p : ℝ) (I : Finset (ZMod h)) : ℝ :=
  (if I = univ then ∑ i, (max 0 ((n : ℝ) - d i - k)) ^ p else 0) + ∑ m, if I = univ.erase m then ((h : ℝ) - 1) * (d m : ℝ) ^ p else 0

omit [Fintype V] [DecidableEq V] in
theorem erase_ne_univ (m : ZMod h) : (univ : Finset (ZMod h)).erase m ≠ univ := by
  intro h
  have := mem_univ m
  rw [← h] at this
  simp at this

theorem psi_le (hk : 1 ≤ k) {p : ℝ} (hp : 0 ≤ p) (c : V → ZMod h) {T : Finset V} (hT : T.card = k - 1) :
    psi k (Fintype.card V) (cnt c) p (T.image c) ≤ ∑ r, (((KR k c r).nbhd T).card : ℝ) ^ p := by
  unfold psi
  by_cases h1 : T.image c = univ
  · have h2 : ∀ m, ¬ T.image c = univ.erase m := fun m h => erase_ne_univ m (h.symm.trans h1)
    simp only [h2, ite_false, sum_const_zero, add_zero]
    rw [ite_eq_left h1, ← Equiv.sum_comp (Equiv.subRight (∑ v ∈ T, c v))]
    refine sum_le_sum fun r _ => Real.rpow_le_rpow (le_max_left _ _) ?_ hp
    refine max_le (Nat.cast_nonneg _) ?_
    have := codeg_full hk c r hT h1
    have h3 : (Fintype.card V : ℝ) ≤ ((KR k c r).nbhd T).card + cnt c (r - ∑ v ∈ T, c v) + k := by exact_mod_cast this
    simp only [Equiv.subRight_apply]
    linarith
  rw [ite_eq_right h1, zero_add]
  by_cases h2 : ∃ m, T.image c = univ.erase m
  · obtain ⟨m, hm⟩ := h2
    rw [sum_eq_single m]
    · rw [ite_eq_left hm]
      have h3 : ∑ r ∈ (univ : Finset (ZMod h)).erase (m + ∑ v ∈ T, c v), (cnt c m : ℝ) ^ p ≤ ∑ r, (((KR k c r).nbhd T).card : ℝ) ^ p := by
        refine (sum_le_sum fun r hr => ?_).trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity)
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast codeg_miss hk c r hT hm (ne_of_mem_erase hr)) hp
      refine le_trans (le_of_eq ?_) h3
      rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_sub (NeZero.one_le), Nat.cast_one]
    · intro m' _ hne
      rw [ite_eq_right]
      intro hm'
      rw [hm] at hm'
      apply hne
      by_contra hne'
      have : m' ∈ (univ : Finset (ZMod h)).erase m := mem_erase.2 ⟨hne', mem_univ _⟩
      rw [hm'] at this
      simp at this
    · simp
  · push Not at h2
    simp only [h2, ite_false, sum_const_zero]
    exact sum_nonneg fun _ _ => by positivity

/-! ## Counting sets by their colours -/

/-- The number of tuples of vertices whose set of colours is `I`. -/
def tup (r : ℕ) (d : ZMod h → ℝ) (I : Finset (ZMod h)) : ℝ :=
  ∑ y : Fin r → ZMod h, if univ.image y = I then ∏ j, d (y j) else 0

theorem tup_eq_card (r : ℕ) (c : V → ZMod h) (I : Finset (ZMod h)) :
    tup r (fun i => (cnt c i : ℝ)) I = ((univ : Finset (Fin r → V)).filter fun x => univ.image (c ∘ x) = I).card := by
  classical
  have h1 := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin r → V)).filter fun x => univ.image (c ∘ x) = I)
    (t := (univ : Finset (Fin r → ZMod h))) (f := fun x => c ∘ x) (fun _ _ => mem_coe.2 (mem_univ _))
  rw [h1, Nat.cast_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : univ.image y = I
  · rw [ite_eq_left hy]
    have h2 : (((univ : Finset (Fin r → V)).filter fun x => univ.image (c ∘ x) = I).filter fun x => c ∘ x = y) =
        Fintype.piFinset fun j => univ.filter fun v => c v = y j := by
      ext x
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro ⟨-, h⟩ j
        exact congrFun h j
      · intro h
        have : c ∘ x = y := funext h
        exact ⟨by rw [this]; exact hy, this⟩
    rw [h2, Fintype.card_piFinset, Nat.cast_prod]
    rfl
  · rw [ite_eq_right hy]
    symm
    rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    rintro x hx h
    exact hy (by rw [← h]; exact (mem_filter.1 hx).2)

/-- Tuples that are not injective are few. -/
theorem tup_le (r : ℕ) (c : V → ZMod h) (I : Finset (ZMod h)) :
    tup r (fun i => (cnt c i : ℝ)) I ≤ (r.factorial : ℝ) * (((univ : Finset V).powersetCard r).filter fun T => T.image c = I).card +
      ((Fintype.card V : ℝ) ^ r - ((Fintype.card V + 1 - r : ℕ) : ℝ) ^ r) := by
  classical
  rw [tup_eq_card]
  set X := (univ : Finset (Fin r → V)).filter fun x => univ.image (c ∘ x) = I
  have h1 : X.card = (X.filter fun x => Function.Injective x).card + (X.filter fun x => ¬ Function.Injective x).card :=
    (card_filter_add_card_filter_not _).symm
  have hinj : ((univ : Finset (Fin r → V)).filter fun x => Function.Injective x).card = (Fintype.card V).descFactorial r := by
    have h := Fintype.card_embedding_eq (α := Fin r) (β := V)
    rw [Fintype.card_fin] at h
    rw [← h, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _)
  have h2 : (X.filter fun x => ¬ Function.Injective x).card + (Fintype.card V + 1 - r) ^ r ≤ (Fintype.card V) ^ r := by
    have h3 : ((univ : Finset (Fin r → V)).filter fun x => Function.Injective x).card +
        ((univ : Finset (Fin r → V)).filter fun x => ¬ Function.Injective x).card = (Fintype.card V) ^ r := by
      rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fun, Fintype.card_fin]
    have h4 : (X.filter fun x => ¬ Function.Injective x).card ≤ ((univ : Finset (Fin r → V)).filter fun x => ¬ Function.Injective x).card :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    have h5 := Nat.pow_sub_le_descFactorial (Fintype.card V) r
    omega
  have h6 : (X.filter fun x => Function.Injective x).card ≤
      r.factorial * (((univ : Finset V).powersetCard r).filter fun T => T.image c = I).card := by
    refine card_le_mul_card_image_of_maps_to (f := fun x => univ.image x) ?_ _ ?_
    · intro x hx
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, ?_⟩
      · rw [card_image_of_injective _ hx2, card_univ, Fintype.card_fin]
      · rw [image_image]; exact (mem_filter.1 hx1).2
    · intro T hT
      have hT' := (mem_powersetCard.1 (mem_filter.1 hT).1).2
      have h7 : ((X.filter fun x => Function.Injective x).filter fun x => univ.image x = T).card ≤
          ((univ : Finset (Fin r → T)).filter fun x => Function.Injective x).card := by
        refine card_le_card_of_surjOn (fun x j => (x j : V)) ?_
        intro x hx
        obtain ⟨hx1, hx2⟩ := mem_filter.1 (mem_coe.1 hx)
        have hx3 := (mem_filter.1 hx1).2
        refine ⟨fun j => ⟨x j, by rw [← hx2]; exact mem_image_of_mem _ (mem_univ _)⟩, ?_, rfl⟩
        refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun i j hij => hx3 ?_⟩)
        exact congrArg Subtype.val hij
      refine h7.trans (le_of_eq ?_)
      have h := Fintype.card_embedding_eq (α := Fin r) (β := T)
      rw [Fintype.card_fin, Fintype.card_coe, hT', Nat.descFactorial_self] at h
      rw [← h, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _)
  have h8 : X.card + (Fintype.card V + 1 - r) ^ r ≤
      r.factorial * (((univ : Finset V).powersetCard r).filter fun T => T.image c = I).card + (Fintype.card V) ^ r := by omega
  have h9 : (X.card : ℝ) + ((Fintype.card V + 1 - r : ℕ) : ℝ) ^ r ≤
      r.factorial * (((univ : Finset V).powersetCard r).filter fun T => T.image c = I).card + (Fintype.card V : ℝ) ^ r := by exact_mod_cast h8
  linarith

/-- The sum over all `r` of the codegree sums. -/
theorem sum_S_ge (hk : 1 ≤ k) {p : ℝ} (hp : 0 ≤ p) (c : V → ZMod h) :
    (∑ i, (max 0 ((Fintype.card V : ℝ) - cnt c i - k)) ^ p) *
        (tup (k - 1) (fun i => (cnt c i : ℝ)) univ - ((Fintype.card V : ℝ) ^ (k - 1) - ((Fintype.card V + 1 - (k - 1) : ℕ) : ℝ) ^ (k - 1))) +
      ∑ m, ((h : ℝ) - 1) * (cnt c m : ℝ) ^ p *
        (tup (k - 1) (fun i => (cnt c i : ℝ)) (univ.erase m) -
          ((Fintype.card V : ℝ) ^ (k - 1) - ((Fintype.card V + 1 - (k - 1) : ℕ) : ℝ) ^ (k - 1))) ≤
      ((k - 1).factorial : ℝ) * ∑ r, (KR k c r).S p := by
  have hh : (0 : ℝ) ≤ (h : ℝ) - 1 := by
    have : 1 ≤ h := NeZero.one_le
    have : (1 : ℝ) ≤ h := by exact_mod_cast this
    linarith
  have h1 : ∑ r, (KR k c r).S p = ∑ T ∈ (univ : Finset V).powersetCard (k - 1), ∑ r, (((KR k c r).nbhd T).card : ℝ) ^ p := by
    unfold KGraph.S
    exact sum_comm
  have h2 : ∑ T ∈ (univ : Finset V).powersetCard (k - 1), psi k (Fintype.card V) (cnt c) p (T.image c) ≤ ∑ r, (KR k c r).S p := by
    rw [h1]
    exact sum_le_sum fun T hT => psi_le hk hp c (mem_powersetCard.1 hT).2
  have h3 : ∑ T ∈ (univ : Finset V).powersetCard (k - 1), psi k (Fintype.card V) (cnt c) p (T.image c) =
      (∑ i, (max 0 ((Fintype.card V : ℝ) - cnt c i - k)) ^ p) *
        (((univ : Finset V).powersetCard (k - 1)).filter fun T => T.image c = univ).card +
      ∑ m, ((h : ℝ) - 1) * (cnt c m : ℝ) ^ p * (((univ : Finset V).powersetCard (k - 1)).filter fun T => T.image c = univ.erase m).card := by
    unfold psi
    rw [sum_add_distrib, sum_comm]
    congr 1
    · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    · refine sum_congr rfl fun m _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [h3] at h2
  have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (k - 1).factorial)
  refine le_trans ?_ h4
  rw [mul_add, mul_sum]
  refine add_le_add ?_ (sum_le_sum fun m _ => ?_)
  · have h5 := tup_le (k - 1) c univ
    have h6 : 0 ≤ ∑ i, (max 0 ((Fintype.card V : ℝ) - cnt c i - k)) ^ p := sum_nonneg fun _ _ => Real.rpow_nonneg (le_max_left _ _) _
    calc _ ≤ (∑ i, (max 0 ((Fintype.card V : ℝ) - cnt c i - k)) ^ p) *
          (((k - 1).factorial : ℝ) * (((univ : Finset V).powersetCard (k - 1)).filter fun T => T.image c = univ).card) :=
        mul_le_mul_of_nonneg_left (by linarith) h6
      _ = _ := by ring
  · have h5 := tup_le (k - 1) c (univ.erase m)
    have h6 : 0 ≤ ((h : ℝ) - 1) * (cnt c m : ℝ) ^ p := mul_nonneg hh (by positivity)
    calc _ ≤ ((h : ℝ) - 1) * (cnt c m : ℝ) ^ p *
          (((k - 1).factorial : ℝ) * (((univ : Finset V).powersetCard (k - 1)).filter fun T => T.image c = univ.erase m).card) :=
        mul_le_mul_of_nonneg_left (by linarith) h6
      _ = _ := by ring

end Powers
