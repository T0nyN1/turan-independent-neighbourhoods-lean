import PowersFive.Local.Basic

/-!
# Local comparison for 5-graphs: the contribution of an exceptional vertex

`marg G p x` is an upper bound for the contribution of `x` to `S_p(G)`; deleting a set `X` of vertices changes `S_p` by at most the sum of
these numbers over `X`.
-/

namespace PowersFive.Local

open Finset Powers
open Powers.Local (card_meet typ_add typ_insert_mem typ_insert_notMem typ_erase_mem typ_erase_notMem)

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The link of `x`: the 4-sets that form an edge with `x`. -/
def lk (G : KGraph 5 V) (x : V) : Finset (Finset V) := (quad V).filter fun T => x ∈ G.nbhd T

theorem mem_lk {G : KGraph 5 V} {x : V} {T : Finset V} : T ∈ lk G x ↔ T.card = 4 ∧ x ∈ G.nbhd T := by rw [lk, mem_filter, mem_quad]

noncomputable def marg (G : KGraph 5 V) (p : ℝ) (x : V) : ℝ :=
  ∑ T ∈ (quad V).filter (fun T => x ∈ T), ((G.nbhd T).card : ℝ) ^ p + p * ∑ T ∈ lk G x, ((G.nbhd T).card : ℝ) ^ (p - 1)

/-- Deletion of the vertices of `X`. -/
theorem S_del_le (G : KGraph 5 V) {p : ℝ} (hp : 1 ≤ p) (X : Finset V) : G.S p - (del G X).S p ≤ ∑ x ∈ X, marg G p x := by
  have h1 : ∑ x ∈ X, marg G p x = ∑ T ∈ quad V, ∑ x ∈ X, ((if x ∈ T then ((G.nbhd T).card : ℝ) ^ p else 0) +
      (if x ∈ G.nbhd T then p * ((G.nbhd T).card : ℝ) ^ (p - 1) else 0)) := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    unfold marg lk
    rw [sum_add_distrib, ← sum_filter, ← sum_filter, mul_sum]
  have h2 : G.S p - (del G X).S p = ∑ T ∈ quad V, (((G.nbhd T).card : ℝ) ^ p - (((del G X).nbhd T).card : ℝ) ^ p) := by
    rw [sum_sub_distrib]; rfl
  rw [h1, h2]
  refine sum_le_sum fun T _ => ?_
  have pos1 : 0 ≤ ((G.nbhd T).card : ℝ) ^ p := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have pos2 : 0 ≤ p * ((G.nbhd T).card : ℝ) ^ (p - 1) := mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [sum_add_distrib]
  by_cases hT : Disjoint T X
  · have h3 : (0 : ℝ) ≤ ∑ x ∈ X, if x ∈ T then ((G.nbhd T).card : ℝ) ^ p else 0 := sum_nonneg fun x _ => by split_ifs <;> linarith
    have h4 : ∑ x ∈ X, (if x ∈ G.nbhd T then p * ((G.nbhd T).card : ℝ) ^ (p - 1) else 0) =
        (G.nbhd T ∩ X).card * (p * ((G.nbhd T).card : ℝ) ^ (p - 1)) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, inter_comm]
    rw [h4, nbhd_del G hT]
    have h5 := card_sdiff_add_card_inter (G.nbhd T) X
    have h6 : ((G.nbhd T ∩ X).card : ℝ) = (G.nbhd T).card - (G.nbhd T \ X).card := by
      rw [← h5]; push_cast; ring
    have h7 : ((G.nbhd T \ X).card : ℝ) ≤ (G.nbhd T).card := by exact_mod_cast card_le_card sdiff_subset
    have h8 := rpow_sub_le (Nat.cast_nonneg _) h7 hp
    rw [h6]
    linarith
  · obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 hT
    have h3 : ((G.nbhd T).card : ℝ) ^ p ≤ ∑ x ∈ X, if x ∈ T then ((G.nbhd T).card : ℝ) ^ p else 0 := by
      have := single_le_sum (s := X) (f := fun x => if x ∈ T then ((G.nbhd T).card : ℝ) ^ p else 0)
        (fun x _ => by split_ifs <;> linarith) hx'
      rwa [ite_eq_left hx] at this
    have h4 : (0 : ℝ) ≤ ∑ x ∈ X, if x ∈ G.nbhd T then p * ((G.nbhd T).card : ℝ) ^ (p - 1) else 0 :=
      sum_nonneg fun x _ => by split_ifs <;> linarith
    rw [nbhd_del_empty G hT, card_empty, Nat.cast_zero, Real.zero_rpow (by linarith)]
    linarith

/-! ## Double counting in the link -/

theorem sum_lk (G : KGraph 5 V) (x : V) (f : Finset V → ℝ) : ∑ T ∈ lk G x, f T = ∑ e ∈ G.edges, if x ∈ e then f (e.erase x) else 0 := by
  have h := sum_nbhd G (by norm_num) fun T v => if v = x then f T else 0
  simp only [sum_ite_eq'] at h
  rw [← h, lk, sum_filter]

theorem transfer (G : KGraph 5 V) (x : V) (h : Finset V → V → ℝ) :
    ∑ T ∈ (quad V).filter (fun T => x ∈ T), ∑ v ∈ G.nbhd T, h (T.erase x) v = ∑ T ∈ lk G x, ∑ v ∈ T, h (T.erase v) v := by
  rw [sum_lk, sum_filter]
  have h1 := sum_nbhd G (by norm_num) fun T v => if x ∈ T then h (T.erase x) v else 0
  have h2 : ∀ T ∈ quad V, (if x ∈ T then ∑ v ∈ G.nbhd T, h (T.erase x) v else 0) =
      ∑ v ∈ G.nbhd T, if x ∈ T then h (T.erase x) v else 0 := fun T _ => by split_ifs <;> simp
  rw [sum_congr rfl h2]
  refine h1.trans (sum_congr rfl fun e _ => ?_)
  split_ifs with hx
  · rw [← sum_erase_add _ _ hx]
    have h3 : (if x ∈ e.erase x then h ((e.erase x).erase x) x else 0) = 0 := by simp
    rw [h3, add_zero]
    refine sum_congr rfl fun v hv => ?_
    rw [ite_eq_left (mem_erase.2 ⟨(ne_of_mem_erase hv).symm, hx⟩), erase_right_comm]
  · refine sum_eq_zero fun v _ => ite_eq_right fun h' => hx (mem_of_mem_erase h')

/-- The number of 4-sets of type `i` in the link of `x`. -/
def num (G : KGraph 5 V) (A : Finset V) (x : V) (i : ℕ) : ℕ := ((lk G x).filter fun T => typ A T = i).card

theorem sum_lk_typ (G : KGraph 5 V) (A : Finset V) (x : V) (g : ℕ → ℝ) :
    ∑ T ∈ lk G x, g (typ A T) = num G A x 0 * g 0 + num G A x 1 * g 1 + num G A x 2 * g 2 + num G A x 3 * g 3 + num G A x 4 * g 4 := by
  rw [sum_typ A _ fun T hT => (mem_lk.1 hT).1]
  have h : ∀ i, ∑ T ∈ (lk G x).filter (fun T => typ A T = i), g (typ A T) = num G A x i * g i := by
    intro i
    rw [sum_congr rfl fun T hT => by rw [(mem_filter.1 hT).2], sum_const, nsmul_eq_mul]; rfl
  rw [h, h, h, h, h]

theorem card_inter_of_card {A T : Finset V} (hT : T.card = 4) : ((T ∩ A).card : ℝ) = 4 - typ A T := by
  have := typ_add A T
  rw [hT] at this
  have h : ((typ A T : ℕ) : ℝ) + (T ∩ A).card = 4 := by exact_mod_cast this
  linarith

/-- `∑ d_A(T)` over the 4-sets that contain `x`. -/
theorem sum_dA (G : KGraph 5 V) (A : Finset V) (x : V) :
    ∑ T ∈ (quad V).filter (fun T => x ∈ T), ((G.nbhd T ∩ A).card : ℝ) = ∑ T ∈ lk G x, (4 - (typ A T : ℝ)) := by
  have h := transfer G x fun _ v => if v ∈ A then 1 else 0
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter] at h
  rw [h]
  exact sum_congr rfl fun T hT => card_inter_of_card (mem_lk.1 hT).1

theorem sum_dB (G : KGraph 5 V) (A : Finset V) (x : V) :
    ∑ T ∈ (quad V).filter (fun T => x ∈ T), ((G.nbhd T \ A).card : ℝ) = ∑ T ∈ lk G x, (typ A T : ℝ) := by
  have h := transfer G x fun _ v => if v ∉ A then 1 else 0
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_notMem_eq_sdiff] at h
  exact h

/-- The 4-sets that contain `x` and `j` further vertices outside of `A`. -/
def mix (A : Finset V) (x : V) (j : ℕ) : Finset (Finset V) := ((quad V).filter fun T => x ∈ T).filter fun T => typ A (T.erase x) = j

theorem sum_mix_A (G : KGraph 5 V) (A : Finset V) (x : V) (j : ℕ) :
    ∑ T ∈ mix A x j, ((G.nbhd T ∩ A).card : ℝ) = (4 - (j : ℝ)) * num G A x j := by
  have h := transfer G x fun U v => if typ A U = j then (if v ∈ A then 1 else 0) else 0
  have h1 : ∀ T ∈ lk G x, ∑ v ∈ T, (if typ A (T.erase v) = j then (if v ∈ A then (1 : ℝ) else 0) else 0) =
      if typ A T = j then 4 - (j : ℝ) else 0 := by
    intro T hT
    have h2 : ∀ v ∈ T, (if typ A (T.erase v) = j then (if v ∈ A then (1 : ℝ) else 0) else 0) =
        if v ∈ A then (if typ A T = j then 1 else 0) else 0 := by
      intro v _
      by_cases hv : v ∈ A
      · rw [typ_erase_mem hv]; simp [hv]
      · simp [hv]
    rw [sum_congr rfl h2, ← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, card_inter_of_card (mem_lk.1 hT).1]
    split_ifs with h3
    · rw [h3, mul_one]
    · simp
  rw [sum_congr rfl h1, ← sum_filter, sum_const, nsmul_eq_mul] at h
  have h3 : ∀ T ∈ (quad V).filter (fun T => x ∈ T), ∑ v ∈ G.nbhd T, (if typ A (T.erase x) = j then (if v ∈ A then (1 : ℝ) else 0) else 0) =
      if typ A (T.erase x) = j then ((G.nbhd T ∩ A).card : ℝ) else 0 := by
    intro T _
    split_ifs
    · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter]
    · simp
  rw [sum_congr rfl h3, ← sum_filter] at h
  rw [mix, h, mul_comm]; rfl

theorem sum_mix_B (G : KGraph 5 V) (A : Finset V) (x : V) (j : ℕ) :
    ∑ T ∈ mix A x j, ((G.nbhd T \ A).card : ℝ) = ((j : ℝ) + 1) * num G A x (j + 1) := by
  have h := transfer G x fun U v => if typ A U = j then (if v ∉ A then 1 else 0) else 0
  have h1 : ∀ T ∈ lk G x, ∑ v ∈ T, (if typ A (T.erase v) = j then (if v ∉ A then (1 : ℝ) else 0) else 0) =
      if typ A T = j + 1 then (j : ℝ) + 1 else 0 := by
    intro T hT
    have h2 : ∀ v ∈ T, (if typ A (T.erase v) = j then (if v ∉ A then (1 : ℝ) else 0) else 0) =
        if v ∉ A then (if typ A T = j + 1 then 1 else 0) else 0 := by
      intro v hvT
      by_cases hv : v ∈ A
      · simp [hv]
      · have := typ_erase_notMem hv hvT
        have h3 : typ A (T.erase v) = j ↔ typ A T = j + 1 := by omega
        simp [hv, h3]
    rw [sum_congr rfl h2, ← sum_filter, sum_const, nsmul_eq_mul, filter_notMem_eq_sdiff]
    change ((typ A T : ℕ) : ℝ) * _ = _
    split_ifs with h3
    · rw [h3]; push_cast; ring
    · simp
  rw [sum_congr rfl h1, ← sum_filter, sum_const, nsmul_eq_mul] at h
  have h3 : ∀ T ∈ (quad V).filter (fun T => x ∈ T), ∑ v ∈ G.nbhd T, (if typ A (T.erase x) = j then (if v ∉ A then (1 : ℝ) else 0) else 0) =
      if typ A (T.erase x) = j then ((G.nbhd T \ A).card : ℝ) else 0 := by
    intro T _
    split_ifs
    · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_notMem_eq_sdiff]
    · simp
  rw [sum_congr rfl h3, ← sum_filter] at h
  rw [mix, h, mul_comm]; rfl

theorem card_mix (A : Finset V) (x : V) (j : ℕ) (hj : j ≤ 3) : (mix A x j).card ≤ (univ \ A).card.choose j * A.card.choose (3 - j) := by
  rw [← card_typ A 3 j hj]
  refine card_le_card_of_injOn (fun T => T.erase x) ?_ ?_
  · intro T hT
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hT)
    obtain ⟨h3, h4⟩ := mem_filter.1 h1
    exact mem_coe.2 (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, by rw [card_erase_of_mem h4, mem_quad.1 h3]⟩, h2⟩)
  · intro T hT T' hT' he
    have h1 := (mem_filter.1 (mem_filter.1 (mem_coe.1 hT)).1).2
    have h2 := (mem_filter.1 (mem_filter.1 (mem_coe.1 hT')).1).2
    dsimp only at he
    rw [← insert_erase h1, ← insert_erase h2, he]

/-- The 4-sets of type `i` that belong to the link and those that are missing. -/
theorem num_add_mis (G : KGraph 5 V) (A : Finset V) (x : V) {i : ℕ} (hi : i ≤ 4) :
    num G A x i + mis G A ∅ i x ≤ (univ \ A).card.choose i * A.card.choose (4 - i) := by
  rw [← card_typ A 4 i hi]
  unfold num mis
  rw [← card_union_of_disjoint]
  · refine card_le_card (union_subset (filter_subset_filter _ (filter_subset _ _)) fun T hT => ?_)
    obtain ⟨h1, h2, -⟩ := mem_filter.1 hT
    exact mem_filter.2 ⟨h1, h2⟩
  · refine disjoint_left.2 fun T h1 h2 => ?_
    exact (mem_filter.1 h2).2.2.2.2 (mem_nbhd.1 (mem_lk.1 (mem_filter.1 h1).1).2)

theorem num_le (G : KGraph 5 V) (A : Finset V) (x : V) {i : ℕ} (hi : i ≤ 4) :
    num G A x i ≤ (univ \ A).card.choose i * A.card.choose (4 - i) :=
  (Nat.le_add_right _ _).trans (num_add_mis G A x hi)

/-- If a neighbourhood contains `x` and almost all of `S`, the link of `x` has few 4-sets in `S`. -/
theorem num_sub_le {G : KGraph 5 V} (hG : G.IndepNbhds) (S : Finset V) (x : V) {T : Finset V} (hT : T ∈ lk G x) :
    ((lk G x).filter fun T' => T' ⊆ S).card ≤ (S \ G.nbhd T).card * Fintype.card V ^ 3 := by
  refine le_trans (card_le_card fun T' hT' => ?_) (card_meet (S \ G.nbhd T) 3)
  obtain ⟨h1, h2⟩ := mem_filter.1 hT'
  obtain ⟨h3, h4⟩ := mem_lk.1 h1
  obtain ⟨h5, h6⟩ := mem_lk.1 hT
  refine mem_filter.2 ⟨mem_quad.2 h3, fun hd => ?_⟩
  refine hG T (by omega) _ (mem_nbhd.1 h4) (insert_subset h6 fun v hv => ?_)
  by_contra hc
  exact disjoint_left.1 hd hv (mem_sdiff.2 ⟨h2 hv, hc⟩)

theorem num_zero_eq (G : KGraph 5 V) (A : Finset V) (x : V) : num G A x 0 = ((lk G x).filter fun T' => T' ⊆ A).card := by
  unfold num
  congr 1
  refine filter_congr fun T _ => ?_
  unfold typ; rw [card_eq_zero, sdiff_eq_empty_iff_subset]

theorem num_four_eq (G : KGraph 5 V) (A : Finset V) (x : V) : num G A x 4 = ((lk G x).filter fun T' => T' ⊆ univ \ A).card := by
  unfold num
  congr 1
  refine filter_congr fun T hT => ?_
  have h1 := typ_add A T
  rw [(mem_lk.1 hT).1] at h1
  constructor
  · intro h
    have h2 : (T ∩ A).card = 0 := by omega
    rw [card_eq_zero] at h2
    exact fun v hv => mem_sdiff.2 ⟨mem_univ _, fun h3 => notMem_empty v (h2 ▸ mem_inter.2 ⟨hv, h3⟩)⟩
  · intro h
    have h2 : T ∩ A = ∅ := eq_empty_of_forall_notMem fun v hv => (mem_sdiff.1 (h (mem_inter.1 hv).1)).2 (mem_inter.1 hv).2
    rw [h2, card_empty] at h1
    omega

end PowersFive.Local
