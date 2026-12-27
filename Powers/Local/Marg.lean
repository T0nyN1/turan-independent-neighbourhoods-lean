import Powers.Local.Close
import Powers.Local.MargArith

/-!
# Local comparison: the contribution of an exceptional vertex

`marg G p x` is an upper bound for the contribution of `x` to `S_p(G)`; deleting a set `X` of vertices changes `S_p` by at most the sum of
these numbers over `X`. If the link of `x` is far from both prescribed links, `marg G p x` is smaller than the contribution of a vertex in the odd
4-graph by a constant times `n ^ (p + 2)`.
-/

namespace Powers.Local

open Finset

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The link of `x`: the triples that form an edge with `x`. -/
def lk (G : KGraph 4 V) (x : V) : Finset (Finset V) := (tri V).filter fun T => x ∈ G.nbhd T

theorem mem_lk {G : KGraph 4 V} {x : V} {T : Finset V} : T ∈ lk G x ↔ T.card = 3 ∧ x ∈ G.nbhd T := by rw [lk, mem_filter, mem_tri]

noncomputable def marg (G : KGraph 4 V) (p : ℝ) (x : V) : ℝ :=
  ∑ T ∈ (tri V).filter (fun T => x ∈ T), ((G.nbhd T).card : ℝ) ^ p + p * ∑ T ∈ lk G x, ((G.nbhd T).card : ℝ) ^ (p - 1)

/-- Deletion of the vertices of `X`. -/
theorem S_del_le (G : KGraph 4 V) {p : ℝ} (hp : 1 ≤ p) (X : Finset V) : G.S p - (del G X).S p ≤ ∑ x ∈ X, marg G p x := by
  have h1 : ∑ x ∈ X, marg G p x = ∑ T ∈ tri V, ∑ x ∈ X, ((if x ∈ T then ((G.nbhd T).card : ℝ) ^ p else 0) +
      (if x ∈ G.nbhd T then p * ((G.nbhd T).card : ℝ) ^ (p - 1) else 0)) := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    unfold marg lk
    rw [sum_add_distrib, ← sum_filter, ← sum_filter, mul_sum]
  have h2 : G.S p - (del G X).S p = ∑ T ∈ tri V, (((G.nbhd T).card : ℝ) ^ p - (((del G X).nbhd T).card : ℝ) ^ p) := by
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

theorem sum_lk (G : KGraph 4 V) (x : V) (f : Finset V → ℝ) : ∑ T ∈ lk G x, f T = ∑ e ∈ G.edges, if x ∈ e then f (e.erase x) else 0 := by
  have h := sum_nbhd G (by norm_num) fun T v => if v = x then f T else 0
  simp only [sum_ite_eq'] at h
  rw [← h, lk, sum_filter]

theorem transfer (G : KGraph 4 V) (x : V) (h : Finset V → V → ℝ) :
    ∑ T ∈ (tri V).filter (fun T => x ∈ T), ∑ v ∈ G.nbhd T, h (T.erase x) v = ∑ T ∈ lk G x, ∑ v ∈ T, h (T.erase v) v := by
  rw [sum_lk, sum_filter]
  have h1 := sum_nbhd G (by norm_num) fun T v => if x ∈ T then h (T.erase x) v else 0
  have h2 : ∀ T ∈ tri V, (if x ∈ T then ∑ v ∈ G.nbhd T, h (T.erase x) v else 0) =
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

theorem sum_typ (A : Finset V) (S : Finset (Finset V)) (hS : ∀ T ∈ S, T.card = 3) (f : Finset V → ℝ) :
    ∑ T ∈ S, f T = ∑ T ∈ S.filter (fun T => typ A T = 0), f T + ∑ T ∈ S.filter (fun T => typ A T = 1), f T +
      ∑ T ∈ S.filter (fun T => typ A T = 2), f T + ∑ T ∈ S.filter (fun T => typ A T = 3), f T := by
  have h : ∀ T ∈ S, typ A T ∈ range 4 := fun T hT => by
    have := typ_add A T
    rw [hS T hT] at this
    rw [mem_range]; omega
  rw [← sum_fiberwise_of_maps_to h f]
  simp [sum_range_succ]

/-- The number of triples of type `i` in the link of `x`. -/
def num (G : KGraph 4 V) (A : Finset V) (x : V) (i : ℕ) : ℕ := ((lk G x).filter fun T => typ A T = i).card

theorem sum_lk_typ (G : KGraph 4 V) (A : Finset V) (x : V) (g : ℕ → ℝ) :
    ∑ T ∈ lk G x, g (typ A T) = num G A x 0 * g 0 + num G A x 1 * g 1 + num G A x 2 * g 2 + num G A x 3 * g 3 := by
  rw [sum_typ A _ fun T hT => (mem_lk.1 hT).1]
  have h : ∀ i, ∑ T ∈ (lk G x).filter (fun T => typ A T = i), g (typ A T) = num G A x i * g i := by
    intro i
    rw [sum_congr rfl fun T hT => by rw [(mem_filter.1 hT).2], sum_const, nsmul_eq_mul]; rfl
  rw [h, h, h, h]

theorem card_inter_of_card {A T : Finset V} (hT : T.card = 3) : ((T ∩ A).card : ℝ) = 3 - typ A T := by
  have := typ_add A T
  rw [hT] at this
  have h : ((typ A T : ℕ) : ℝ) + (T ∩ A).card = 3 := by exact_mod_cast this
  linarith

/-- `∑ d_A(T)` over the triples that contain `x`. -/
theorem sum_dA (G : KGraph 4 V) (A : Finset V) (x : V) :
    ∑ T ∈ (tri V).filter (fun T => x ∈ T), ((G.nbhd T ∩ A).card : ℝ) = ∑ T ∈ lk G x, (3 - (typ A T : ℝ)) := by
  have h := transfer G x fun _ v => if v ∈ A then 1 else 0
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter] at h
  rw [h]
  exact sum_congr rfl fun T hT => card_inter_of_card (mem_lk.1 hT).1

theorem sum_dB (G : KGraph 4 V) (A : Finset V) (x : V) :
    ∑ T ∈ (tri V).filter (fun T => x ∈ T), ((G.nbhd T \ A).card : ℝ) = ∑ T ∈ lk G x, (typ A T : ℝ) := by
  have h := transfer G x fun _ v => if v ∉ A then 1 else 0
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_notMem_eq_sdiff] at h
  exact h

theorem typ_erase_mem {A T : Finset V} {v : V} (hv : v ∈ A) : typ A (T.erase v) = typ A T := by
  unfold typ; congr 1; ext w; simp only [mem_sdiff, mem_erase]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩; exact ⟨⟨fun h => h3 (h ▸ hv), h2⟩, h3⟩

theorem typ_erase_notMem {A T : Finset V} {v : V} (hv : v ∉ A) (hvT : v ∈ T) : typ A (T.erase v) + 1 = typ A T := by
  have h := typ_insert_notMem hv (notMem_erase v T)
  rw [insert_erase hvT] at h
  exact h.symm

/-- The triples `{x, y, z}` with `y ∈ A`, `z ∉ A`. -/
def mixed (A : Finset V) (x : V) : Finset (Finset V) := ((tri V).filter fun T => x ∈ T).filter fun T => typ A (T.erase x) = 1

theorem sum_mixed_A (G : KGraph 4 V) (A : Finset V) (x : V) :
    ∑ T ∈ mixed A x, ((G.nbhd T ∩ A).card : ℝ) = 2 * num G A x 1 := by
  have h := transfer G x fun U v => if typ A U = 1 then (if v ∈ A then 1 else 0) else 0
  have h1 : ∀ T ∈ lk G x, ∑ v ∈ T, (if typ A (T.erase v) = 1 then (if v ∈ A then (1 : ℝ) else 0) else 0) =
      if typ A T = 1 then 2 else 0 := by
    intro T hT
    have h2 : ∀ v ∈ T, (if typ A (T.erase v) = 1 then (if v ∈ A then (1 : ℝ) else 0) else 0) =
        if v ∈ A then (if typ A T = 1 then 1 else 0) else 0 := by
      intro v _
      by_cases hv : v ∈ A
      · rw [typ_erase_mem hv]; simp [hv]
      · simp [hv]
    rw [sum_congr rfl h2, ← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, card_inter_of_card (mem_lk.1 hT).1]
    split_ifs with h3
    · rw [h3]; norm_num
    · simp
  rw [sum_congr rfl h1, ← sum_filter, sum_const, nsmul_eq_mul] at h
  have h3 : ∀ T ∈ (tri V).filter (fun T => x ∈ T), ∑ v ∈ G.nbhd T, (if typ A (T.erase x) = 1 then (if v ∈ A then (1 : ℝ) else 0) else 0) =
      if typ A (T.erase x) = 1 then ((G.nbhd T ∩ A).card : ℝ) else 0 := by
    intro T _
    split_ifs
    · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter]
    · simp
  rw [sum_congr rfl h3, ← sum_filter] at h
  rw [mixed, h, mul_comm]; rfl

theorem sum_mixed_B (G : KGraph 4 V) (A : Finset V) (x : V) :
    ∑ T ∈ mixed A x, ((G.nbhd T \ A).card : ℝ) = 2 * num G A x 2 := by
  have h := transfer G x fun U v => if typ A U = 1 then (if v ∉ A then 1 else 0) else 0
  have h1 : ∀ T ∈ lk G x, ∑ v ∈ T, (if typ A (T.erase v) = 1 then (if v ∉ A then (1 : ℝ) else 0) else 0) =
      if typ A T = 2 then 2 else 0 := by
    intro T hT
    have h2 : ∀ v ∈ T, (if typ A (T.erase v) = 1 then (if v ∉ A then (1 : ℝ) else 0) else 0) =
        if v ∉ A then (if typ A T = 2 then 1 else 0) else 0 := by
      intro v hvT
      by_cases hv : v ∈ A
      · simp [hv]
      · have := typ_erase_notMem hv hvT
        have h3 : typ A (T.erase v) = 1 ↔ typ A T = 2 := by omega
        simp [hv, h3]
    rw [sum_congr rfl h2, ← sum_filter, sum_const, nsmul_eq_mul, filter_notMem_eq_sdiff]
    change ((typ A T : ℕ) : ℝ) * _ = _
    split_ifs with h3
    · rw [h3]; norm_num
    · simp
  rw [sum_congr rfl h1, ← sum_filter, sum_const, nsmul_eq_mul] at h
  have h3 : ∀ T ∈ (tri V).filter (fun T => x ∈ T), ∑ v ∈ G.nbhd T, (if typ A (T.erase x) = 1 then (if v ∉ A then (1 : ℝ) else 0) else 0) =
      if typ A (T.erase x) = 1 then ((G.nbhd T \ A).card : ℝ) else 0 := by
    intro T _
    split_ifs
    · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_notMem_eq_sdiff]
    · simp
  rw [sum_congr rfl h3, ← sum_filter] at h
  rw [mixed, h, mul_comm]; rfl

theorem card_mixed (A : Finset V) (x : V) : (mixed A x).card ≤ A.card * (univ \ A).card := by
  rw [← card_product]
  refine (card_le_card (t := (A ×ˢ (univ \ A)).image fun q => {x, q.1, q.2}) fun T hT => ?_).trans card_image_le
  obtain ⟨h1, h2⟩ := mem_filter.1 hT
  obtain ⟨h3, h4⟩ := mem_filter.1 h1
  have h5 : (T.erase x).card = 2 := by rw [card_erase_of_mem h4, mem_tri.1 h3]
  have h6 := typ_add A (T.erase x)
  rw [h5, h2] at h6
  obtain ⟨z, hz⟩ := card_eq_one.1 h2
  obtain ⟨y, hy⟩ := card_eq_one.1 (by omega : (T.erase x ∩ A).card = 1)
  have hz' : z ∈ T.erase x \ A := hz ▸ mem_singleton_self z
  have hy' : y ∈ T.erase x ∩ A := hy ▸ mem_singleton_self y
  refine mem_image.2 ⟨(y, z), mem_product.2 ⟨(mem_inter.1 hy').2, mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hz').2⟩⟩, ?_⟩
  have h7 : T.erase x = {y, z} := by
    rw [← sdiff_union_inter (T.erase x) A, hz, hy]; ext w; simp [or_comm]
  rw [← insert_erase h4, h7]

/-- The triples in `A` that belong to the link and those that are missing. -/
theorem num_zero_add (G : KGraph 4 V) (A : Finset V) (x : V) : num G A x 0 + miss G A x ≤ A.card.choose 3 := by
  rw [← card_powersetCard, ← card_filter_add_card_filter_not (s := A.powersetCard 3) fun T => insert x T ∈ G.edges]
  refine Nat.add_le_add_right (card_le_card fun T hT => ?_) _
  obtain ⟨h1, h2⟩ := mem_filter.1 hT
  obtain ⟨h3, h4⟩ := mem_lk.1 h1
  exact mem_filter.2 ⟨mem_powersetCard.2 ⟨sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h2), h3⟩, mem_nbhd.1 h4⟩

theorem num_compl (G : KGraph 4 V) (A : Finset V) (x : V) {i j : ℕ} (h : i + j = 3) : num G (univ \ A) x i = num G A x j := by
  unfold num
  congr 1
  refine filter_congr fun T hT => ?_
  have h1 := typ_add A T
  rw [(mem_lk.1 hT).1] at h1
  rw [typ_compl]; omega

theorem num_le (G : KGraph 4 V) (A : Finset V) (x : V) {i : ℕ} (hi : i ≤ 3) :
    num G A x i ≤ (univ \ A).card.choose i * A.card.choose (3 - i) := by
  rw [← card_typ A 3 i hi]
  exact card_le_card (filter_subset_filter _ (filter_subset _ _))

/-- If a neighbourhood contains `x` and almost all of `A`, the link of `x` has few triples in `A`. -/
theorem num_zero_le {G : KGraph 4 V} (hG : G.IndepNbhds) (A : Finset V) (x : V) {T : Finset V} (hT : T ∈ lk G x) :
    num G A x 0 ≤ (A \ G.nbhd T).card * Fintype.card V ^ 2 := by
  refine le_trans (card_le_card fun T' hT' => ?_) (card_meet (A \ G.nbhd T) 2)
  obtain ⟨h1, h2⟩ := mem_filter.1 hT'
  obtain ⟨h3, h4⟩ := mem_lk.1 h1
  obtain ⟨h5, h6⟩ := mem_lk.1 hT
  refine mem_filter.2 ⟨mem_tri.2 h3, fun hd => ?_⟩
  refine hG T (by omega) _ (mem_nbhd.1 h4) (insert_subset h6 fun v hv => ?_)
  by_contra hc
  exact disjoint_left.1 hd hv (mem_sdiff.2 ⟨sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h2) hv, hc⟩)

end Powers.Local
