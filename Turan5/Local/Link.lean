import Turan5.Local.Close

/-!
# Part (i): the link of a single vertex

`G` is close to `O(A, B)`, `|A|` is close to `2 n / 3`. Let `m₁` be the number of quadruples in `B × A ^ 3` outside of the link
of `v` and `m₀` the number of quadruples in `A ^ 4` outside of it. Then `24 deg v ≤ (40 / 81 + 1000 δ) n ^ 4 - min m₀ m₁`.
-/

namespace Turan5.Local

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Move the outer sum to the inside. -/
theorem pull3 {ι : Type} (e : Finset ι) (S₁ S₂ S₃ : Finset V) (f : ι → V → V → V → ℝ) :
    ∑ v ∈ e, ∑ z ∈ S₁, ∑ p ∈ S₂, ∑ q ∈ S₃, f v z p q =
      ∑ z ∈ S₁, ∑ p ∈ S₂, ∑ q ∈ S₃, ∑ v ∈ e, f v z p q := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]

/-- If `f` has a large sum and `g` a small one, some `t` with `f t ≠ 0` has a small `g t`. -/
theorem exists_typical {ι : Type} (S : Finset ι) (P : ι → Prop) [DecidablePred P] (g : ι → ℝ) {c d : ℝ}
    (hg : ∀ t ∈ S, 0 ≤ g t) (hd : 0 < d) (h1 : c < ∑ t ∈ S, χ[P t]) (h2 : ∑ t ∈ S, g t ≤ c * d) :
    ∃ t ∈ S, P t ∧ g t ≤ d := by
  by_contra hcon
  push Not at hcon
  have h3 : (∑ t ∈ S, χ[P t]) * d ≤ ∑ t ∈ S, g t := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun t ht => ?_
    split_ifs with h
    · linarith [hcon t ht h]
    · rw [zero_mul]; exact hg t ht
  have := mul_lt_mul_of_pos_right h1 hd
  linarith

/-- If `v` is a neighbour of `T` and almost all elements of `C` are, then the link of `v` has few 4-sets in `C`. -/
theorem exclusion {G : FiveGraph V} (hG : G.IndepNbhds) {T C : Finset V} (hT : T.card ≤ 4) {v : V}
    (hv : insert v T ∈ G.edges) {t : ℝ} (ht : ∑ s ∈ C, χ[insert s T ∉ G.edges] ≤ t) :
    ∑ p ∈ C, ∑ q ∈ C, ∑ r ∈ C, ∑ s ∈ C, χ[({v, p, q, r, s} : Finset V) ∈ G.edges] ≤
      4 * t * (C.card : ℝ) ^ 3 := by
  have key : ∀ p q r s, χ[({v, p, q, r, s} : Finset V) ∈ G.edges] ≤
      χ[insert p T ∉ G.edges] + χ[insert q T ∉ G.edges] + χ[insert r T ∉ G.edges] +
        χ[insert s T ∉ G.edges] := by
    intro p q r s
    have c1 := chi_nonneg (insert p T ∉ G.edges)
    have c2 := chi_nonneg (insert q T ∉ G.edges)
    have c3 := chi_nonneg (insert r T ∉ G.edges)
    have c4 := chi_nonneg (insert s T ∉ G.edges)
    by_cases he : ({v, p, q, r, s} : Finset V) ∈ G.edges
    · obtain ⟨w, hw, hw'⟩ := Finset.not_subset.1 (indep_nbhd hG hT he)
      rw [mem_nbhd] at hw'
      rw [ite_eq_left he]
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact absurd hv hw'
      all_goals rw [ite_eq_left hw'] at *; linarith
    · rw [ite_eq_right he]; linarith
  have hC : (0 : ℝ) ≤ C.card := Nat.cast_nonneg _
  refine (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ =>
    Finset.sum_le_sum fun s _ => key p q r s).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have := mul_le_mul_of_nonneg_right ht (pow_nonneg hC 3)
  nlinarith

/-- The degree of a vertex. -/
def deg (G : FiveGraph V) (v : V) : ℕ := (G.edges.filter fun e => v ∈ e).card

/-- The link of a vertex. -/
def lk (F : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  ((univ : Finset V).powersetCard 4).filter fun T => v ∉ T ∧ insert v T ∈ F

theorem mem_lk {F : Finset (Finset V)} {v : V} {T : Finset V} :
    T ∈ lk F v ↔ T.card = 4 ∧ v ∉ T ∧ insert v T ∈ F := by
  simp [lk, mem_powersetCard]

theorem card_lk {F : Finset (Finset V)} (hF : ∀ e ∈ F, e.card = 5) (v : V) :
    (lk F v).card = (F.filter fun e => v ∈ e).card := by
  refine Finset.card_nbij' (fun T => insert v T) (fun e => e.erase v) ?_ ?_ ?_ ?_
  · intro T hT
    have := mem_lk.1 (mem_coe.1 hT)
    exact mem_coe.2 (mem_filter.2 ⟨this.2.2, mem_insert_self _ _⟩)
  · intro e he
    have := mem_filter.1 (mem_coe.1 he)
    refine mem_coe.2 (mem_lk.2 ⟨?_, notMem_erase _ _, ?_⟩)
    · rw [Finset.card_erase_of_mem this.2, hF e this.1]
    · rw [Finset.insert_erase this.2]; exact this.1
  · intro T hT
    exact Finset.erase_insert (mem_lk.1 (mem_coe.1 hT)).2.1
  · intro e he
    exact Finset.insert_erase (mem_filter.1 (mem_coe.1 he)).2

/-- Membership in the link, for a family of 5-sets. -/
theorem mem_lk_iff {F : Finset (Finset V)} (hF : ∀ e ∈ F, e.card = 5) {v a b c d : V} :
    ({a, b, c, d} : Finset V) ∈ lk F v ↔ ({v, a, b, c, d} : Finset V) ∈ F := by
  rw [mem_lk]
  refine ⟨fun h => h.2.2, fun h => ?_⟩
  have h5 := hF _ h
  have h4 : ({a, b, c, d} : Finset V).card ≤ 4 := Finset.card_le_four
  have hv : v ∉ ({a, b, c, d} : Finset V) := by
    intro hv
    rw [Finset.insert_eq_of_mem hv] at h5
    omega
  rw [Finset.card_insert_of_notMem hv] at h5
  exact ⟨by omega, hv, h⟩

theorem lk_card4 {F : Finset (Finset V)} {v : V} : ∀ T ∈ lk F v, T.card = 4 := fun _ hT => (mem_lk.1 hT).1

/-- The degree is a weighted sum of numbers of ordered quadruples. -/
theorem deg_eq {G : FiveGraph V} {A B : Finset V} (hAB : Disjoint A B) (hU : A ∪ B = univ) (v : V) :
    24 * (deg G v : ℝ) =
      (∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[({v, p, q, r, s} : Finset V) ∈ G.edges]) +
      4 * (∑ z ∈ B, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, χ[({v, z, p, q, r} : Finset V) ∈ G.edges]) +
      6 * (∑ y ∈ B, ∑ z ∈ B, ∑ p ∈ A, ∑ q ∈ A, χ[({v, y, z, p, q} : Finset V) ∈ G.edges]) +
      4 * (∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B, ∑ p ∈ A, χ[({v, x, y, z, p} : Finset V) ∈ G.edges]) +
      (∑ w ∈ B, ∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B, χ[({v, w, x, y, z} : Finset V) ∈ G.edges]) := by
  have h40 := count40 hAB (lk G.edges v) lk_card4
  have h31 := count31 hAB (lk G.edges v) lk_card4
  have h22 := count22 hAB (lk G.edges v) lk_card4
  have h13 := count13 hAB (lk G.edges v) lk_card4
  have h04 := count04 hAB (lk G.edges v) lk_card4
  simp only [mem_lk_iff G.card_eq_five] at h40 h31 h22 h13 h04
  rw [h40, h31, h22, h13, h04]
  have hc : deg G v = ∑ j ∈ range 5, (typ A B (lk G.edges v) (4 - j) j).card := by
    rw [deg, ← card_lk G.card_eq_five]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun T => (T ∩ B).card) (t := range 5)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      congr 1
      ext T
      simp only [mem_filter, mem_typ]
      refine and_congr_right fun hT => ?_
      have h6 : (T ∩ A).card + (T ∩ B).card = 4 := by
        rw [← lk_card4 T hT, ← Finset.card_union_of_disjoint, ← Finset.inter_union_distrib_left, hU,
          Finset.inter_univ]
        exact hAB.mono inter_subset_right inter_subset_right
      omega
    · intro T hT
      have := Finset.card_le_card (inter_subset_left (s₁ := T) (s₂ := B))
      rw [lk_card4 T (mem_coe.1 hT)] at this
      exact mem_coe.2 (mem_range.2 (show (T ∩ B).card < 5 by omega))
  rw [hc]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

/-- An independent set has few vertices in one of the parts. -/
theorem indep_parts {G : FiveGraph V} {A B : Finset V} {t : ℝ} (ht : 0 ≤ t)
    (hM : ∑ z ∈ B, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[({z, p, q, r, s} : Finset V) ∉ G.edges] < t ^ 5)
    {T : Finset V} (hG : G.IndepNbhds) (hT : T.card ≤ 4) :
    ((A.filter fun s => insert s T ∈ G.edges).card : ℝ) ≤ t ∨
      ((B.filter fun s => insert s T ∈ G.edges).card : ℝ) ≤ t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  set I := A.filter fun s => insert s T ∈ G.edges with hI
  set J := B.filter fun s => insert s T ∈ G.edges with hJ
  have h3 : (J.card : ℝ) * (I.card : ℝ) ^ 4 ≤
      ∑ z ∈ B, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[({z, p, q, r, s} : Finset V) ∉ G.edges] := by
    calc (J.card : ℝ) * (I.card : ℝ) ^ 4 = ∑ _z ∈ J, ∑ _p ∈ I, ∑ _q ∈ I, ∑ _r ∈ I, ∑ _s ∈ I, (1 : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; ring
      _ = ∑ z ∈ J, ∑ p ∈ I, ∑ q ∈ I, ∑ r ∈ I, ∑ s ∈ I, χ[({z, p, q, r, s} : Finset V) ∉ G.edges] := by
          refine Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun p hp =>
            Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun r hr =>
            Finset.sum_congr rfl fun s hs => ?_
          rw [ite_eq_left]
          intro he
          refine indep_nbhd hG hT he fun v hv => ?_
          rw [mem_nbhd]
          simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact (mem_filter.1 hz).2
          · exact (mem_filter.1 hp).2
          · exact (mem_filter.1 hq).2
          · exact (mem_filter.1 hr).2
          · exact (mem_filter.1 hs).2
      _ ≤ ∑ z ∈ J, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[({z, p, q, r, s} : Finset V) ∉ G.edges] :=
          Finset.sum_le_sum fun z _ => sum4_mono (filter_subset _ _) _ fun p q r s => chi_nonneg _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z _ _ =>
          Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun r _ =>
          Finset.sum_nonneg fun s _ => chi_nonneg _
  have h4 : t * t ^ 4 ≤ (J.card : ℝ) * (I.card : ℝ) ^ 4 :=
    mul_le_mul h2.le (pow_le_pow_left₀ ht h1.le 4) (by positivity) (by positivity)
  have : t * t ^ 4 = t ^ 5 := by ring
  linarith

/-- The numbers of neighbours in the two parts, for one 4-set. -/
theorem adjacent {G : FiveGraph V} {A B : Finset V} {t n : ℝ} (ht : 0 ≤ t)
    (hM : ∑ z ∈ B, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[({z, p, q, r, s} : Finset V) ∉ G.edges] < t ^ 5)
    (hAn : (A.card : ℝ) ≤ n) (hBn : (B.card : ℝ) ≤ n)
    {T : Finset V} (hG : G.IndepNbhds) (hT : T.card ≤ 4) :
    B.card * (∑ s ∈ A, χ[insert s T ∈ G.edges]) + A.card * (∑ s ∈ B, χ[insert s T ∈ G.edges]) ≤
      A.card * B.card + t * n := by
  rw [sum_chi, sum_chi]
  have ha : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have h1 : ((A.filter fun s => insert s T ∈ G.edges).card : ℝ) ≤ A.card := by
    exact_mod_cast Finset.card_le_card (filter_subset _ _)
  have h2 : ((B.filter fun s => insert s T ∈ G.edges).card : ℝ) ≤ B.card := by
    exact_mod_cast Finset.card_le_card (filter_subset _ _)
  have h1' := mul_le_mul_of_nonneg_left h1 hb
  have h2' := mul_le_mul_of_nonneg_left h2 ha
  rcases indep_parts ht hM hG hT with h | h
  · have h3 := mul_le_mul hBn h (Nat.cast_nonneg _) (hb.trans hBn)
    nlinarith
  · have h3 := mul_le_mul hAn h (Nat.cast_nonneg _) (ha.trans hAn)
    nlinarith

section
variable {G : FiveGraph V} (hG : G.IndepNbhds) {A B : Finset V} {n δ : ℝ}
  (hn : 0 < n) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hAn : (A.card : ℝ) ≤ n) (hBn : (B.card : ℝ) ≤ n)
  (hM₁ : ∑ z ∈ B, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A,
    χ[({z, p, q, r, s} : Finset V) ∉ G.edges] < (δ * n) ^ 5)
  (hM₃ : ∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B, ∑ p ∈ A, ∑ q ∈ A,
    χ[({x, y, z, p, q} : Finset V) ∉ G.edges] < (δ * n) ^ 5)
include hG hn hδ hδ1 hAn hBn

section
include hM₁

omit hδ1 in
/-- Types 1 and 2. -/
theorem adj12 (v : V) :
    B.card * (∑ z ∈ B, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, χ[({v, z, p, q, r} : Finset V) ∈ G.edges]) +
      A.card * (∑ y ∈ B, ∑ z ∈ B, ∑ p ∈ A, ∑ q ∈ A, χ[({v, y, z, p, q} : Finset V) ∈ G.edges]) ≤
      (A.card * B.card + δ * n * n) * (B.card * (A.card : ℝ) ^ 2) := by
  rw [pull3 B B A A fun y z p q => χ[({v, y, z, p, q} : Finset V) ∈ G.edges]]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  have h1 : (A.card * B.card + δ * n * n) * (B.card * (A.card : ℝ) ^ 2) =
      ∑ _z ∈ B, ∑ _p ∈ A, ∑ _q ∈ A, (A.card * B.card + δ * n * n) := by
    simp only [Finset.sum_const, nsmul_eq_mul]; ring
  rw [h1]
  refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
  have h2 := adjacent (by positivity) hM₁ hAn hBn hG
    (Finset.card_le_four (a := v) (b := z) (c := p) (d := q))
  simp only [← Finset.mul_sum]
  convert h2 using 4 with s _ s _
  · refine chi_congr (iff_of_eq (congrArg (· ∈ G.edges) ?_))
    ext x; simp only [mem_insert, mem_singleton]; tauto
  · refine chi_congr (iff_of_eq (congrArg (· ∈ G.edges) ?_))
    ext x; simp only [mem_insert, mem_singleton]; tauto

omit hδ1 in
/-- Types 3 and 4. -/
theorem adj34 (v : V) :
    B.card * (∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B, ∑ p ∈ A, χ[({v, x, y, z, p} : Finset V) ∈ G.edges]) +
      A.card * (∑ w ∈ B, ∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B, χ[({v, w, x, y, z} : Finset V) ∈ G.edges]) ≤
      (A.card * B.card + δ * n * n) * (B.card : ℝ) ^ 3 := by
  rw [pull3 B B B B fun w x y z => χ[({v, w, x, y, z} : Finset V) ∈ G.edges]]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  have h1 : (A.card * B.card + δ * n * n) * (B.card : ℝ) ^ 3 =
      ∑ _z ∈ B, ∑ _p ∈ B, ∑ _q ∈ B, (A.card * B.card + δ * n * n) := by
    simp only [Finset.sum_const, nsmul_eq_mul]; ring
  rw [h1]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
  have h2 := adjacent (by positivity) hM₁ hAn hBn hG
    (Finset.card_le_four (a := v) (b := x) (c := y) (d := z))
  simp only [← Finset.mul_sum]
  convert h2 using 4 with s _ s _
  · refine chi_congr (iff_of_eq (congrArg (· ∈ G.edges) ?_))
    ext x; simp only [mem_insert, mem_singleton]; tauto
  · refine chi_congr (iff_of_eq (congrArg (· ∈ G.edges) ?_))
    ext x; simp only [mem_insert, mem_singleton]; tauto

end

omit [Fintype V] [DecidableEq V] hG hAn hBn in
theorem delta_pow : (δ * n) ^ 5 ≤ δ * n ^ 4 * (δ * n) := by
  have h1 : δ ^ 5 ≤ δ ^ 2 := pow_le_pow_of_le_one hδ.le hδ1 (by norm_num)
  have h2 : 0 ≤ n ^ 5 := by positivity
  nlinarith

omit [Fintype V] [DecidableEq V] hG hδ1 hAn hBn in
theorem pow3_le (C : Finset V) (hC : (C.card : ℝ) ≤ n) : 4 * (δ * n) * (C.card : ℝ) ^ 3 ≤ 4 * δ * n ^ 4 := by
  have h1 : (C.card : ℝ) ^ 3 ≤ n ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hC 3
  have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * (δ * n) by positivity)
  nlinarith

include hM₁ hM₃

omit hBn in
/-- Type 1 or 3 in the link excludes type 0. -/
theorem excl0 (v : V) :
    ((∑ z ∈ B, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, χ[({v, z, p, q, r} : Finset V) ∈ G.edges]) ≤ δ * n ^ 4 ∧
      (∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B, ∑ p ∈ A, χ[({v, x, y, z, p} : Finset V) ∈ G.edges]) ≤ δ * n ^ 4) ∨
    (∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[({v, p, q, r, s} : Finset V) ∈ G.edges]) ≤ 4 * δ * n ^ 4 := by
  have hd := delta_pow hn hδ hδ1
  by_contra hcon
  rw [not_or, not_and_or, not_le, not_le, not_le] at hcon
  obtain ⟨h1, h2⟩ := hcon
  refine absurd ?_ (not_le.2 h2)
  rcases h1 with h1 | h1
  · obtain ⟨⟨z, p, q, r⟩, -, hP, hg⟩ := exists_typical (B ×ˢ A ×ˢ A ×ˢ A)
      (fun t => ({v, t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset V) ∈ G.edges)
      (fun t => ∑ s ∈ A, χ[({t.1, t.2.1, t.2.2.1, t.2.2.2, s} : Finset V) ∉ G.edges])
      (c := δ * n ^ 4) (d := δ * n) (fun t _ => Finset.sum_nonneg fun s _ => chi_nonneg _) (by positivity)
      (by simpa only [Finset.sum_product] using h1)
      (by simpa only [Finset.sum_product] using hM₁.le.trans hd)
    refine (exclusion hG (Finset.card_le_four (a := z) (b := p) (c := q) (d := r)) hP
      (t := δ * n) (C := A) ?_).trans (pow3_le hn hδ A hAn)
    refine (Finset.sum_le_sum fun s _ => chi_mono fun h => ?_).trans hg
    convert h using 2
    ext x; simp only [mem_insert, mem_singleton]; tauto
  · obtain ⟨⟨x, y, z, p⟩, -, hP, hg⟩ := exists_typical (B ×ˢ B ×ˢ B ×ˢ A)
      (fun t => ({v, t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset V) ∈ G.edges)
      (fun t => ∑ s ∈ A, χ[({t.1, t.2.1, t.2.2.1, t.2.2.2, s} : Finset V) ∉ G.edges])
      (c := δ * n ^ 4) (d := δ * n) (fun t _ => Finset.sum_nonneg fun s _ => chi_nonneg _) (by positivity)
      (by simpa only [Finset.sum_product] using h1)
      (by simpa only [Finset.sum_product] using hM₃.le.trans hd)
    refine (exclusion hG (Finset.card_le_four (a := x) (b := y) (c := z) (d := p)) hP
      (t := δ * n) (C := A) ?_).trans (pow3_le hn hδ A hAn)
    refine (Finset.sum_le_sum fun s _ => chi_mono fun h => ?_).trans hg
    convert h using 2
    ext x; simp only [mem_insert, mem_singleton]; tauto

omit hAn in
/-- Type 0 or 2 in the link excludes type 4. -/
theorem excl4 (v : V) :
    ((∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[({v, p, q, r, s} : Finset V) ∈ G.edges]) ≤ δ * n ^ 4 ∧
      (∑ y ∈ B, ∑ z ∈ B, ∑ p ∈ A, ∑ q ∈ A, χ[({v, y, z, p, q} : Finset V) ∈ G.edges]) ≤ δ * n ^ 4) ∨
    (∑ w ∈ B, ∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B, χ[({v, w, x, y, z} : Finset V) ∈ G.edges]) ≤ 4 * δ * n ^ 4 := by
  have hd := delta_pow hn hδ hδ1
  by_contra hcon
  rw [not_or, not_and_or, not_le, not_le, not_le] at hcon
  obtain ⟨h1, h2⟩ := hcon
  refine absurd ?_ (not_le.2 h2)
  rcases h1 with h1 | h1
  · rw [pull4 B A A A A fun z p q r s => χ[({z, p, q, r, s} : Finset V) ∉ G.edges]] at hM₁
    obtain ⟨⟨p, q, r, s⟩, -, hP, hg⟩ := exists_typical (A ×ˢ A ×ˢ A ×ˢ A)
      (fun t => ({v, t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset V) ∈ G.edges)
      (fun t => ∑ s ∈ B, χ[({s, t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset V) ∉ G.edges])
      (c := δ * n ^ 4) (d := δ * n) (fun t _ => Finset.sum_nonneg fun s _ => chi_nonneg _) (by positivity)
      (by simpa only [Finset.sum_product] using h1)
      (by simpa only [Finset.sum_product] using hM₁.le.trans hd)
    exact (exclusion hG (Finset.card_le_four (a := p) (b := q) (c := r) (d := s)) hP
      (t := δ * n) (C := B) hg).trans (pow3_le hn hδ B hBn)
  · rw [pull4 B B B A A fun z p q r s => χ[({z, p, q, r, s} : Finset V) ∉ G.edges]] at hM₃
    obtain ⟨⟨p, q, r, s⟩, -, hP, hg⟩ := exists_typical (B ×ˢ B ×ˢ A ×ˢ A)
      (fun t => ({v, t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset V) ∈ G.edges)
      (fun t => ∑ s ∈ B, χ[({s, t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset V) ∉ G.edges])
      (c := δ * n ^ 4) (d := δ * n) (fun t _ => Finset.sum_nonneg fun s _ => chi_nonneg _) (by positivity)
      (by simpa only [Finset.sum_product] using h1)
      (by simpa only [Finset.sum_product] using hM₃.le.trans hd)
    exact (exclusion hG (Finset.card_le_four (a := p) (b := q) (c := r) (d := s)) hP
      (t := δ * n) (C := B) hg).trans (pow3_le hn hδ B hBn)

end

theorem mul_le_one' {x y : ℝ} (hx : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) : x * y ≤ 1 :=
  (mul_le_mul_of_nonneg_right hx hy).trans (by linarith)

theorem mul_close {x x' y y' s t : ℝ} (hy : 0 ≤ y) (hx1 : x' ≤ 1) (hx0 : 0 ≤ x') (hy1 : y ≤ 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (h1 : x ≤ x' + s) (h2 : y ≤ y' + t) : x * y ≤ x' * y' + (s + t) := by
  have e1 := mul_le_mul_of_nonneg_right h1 hy
  have e2 := mul_le_mul_of_nonneg_left h2 hx0
  have e3 := mul_le_mul_of_nonneg_left hy1 hs
  have e4 := mul_le_mul_of_nonneg_right hx1 ht
  linarith

/-- Upper bounds for the monomials near `a = 2 / 3`, `b = 1 / 3`. -/
theorem monomials {a b δ : ℝ} (hδ : 0 < δ) (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1)
    (ha : a ≤ 2 / 3 + δ) (hb : b ≤ 1 / 3 + δ) :
    a ^ 4 ≤ 16 / 81 + 5 * δ ∧ b * a ^ 3 ≤ 8 / 81 + 5 * δ ∧ a ^ 2 * b ^ 2 ≤ 4 / 81 + 5 * δ ∧
      a * b ^ 3 ≤ 2 / 81 + 5 * δ ∧ b ^ 4 ≤ 1 / 81 + 5 * δ ∧
      (a * b + δ) * (b * a ^ 2) ≤ 8 / 243 + 10 * δ ∧ (a * b + δ) * b ^ 3 ≤ 2 / 243 + 10 * δ := by
  have A2 := mul_close a0 (by norm_num) (by norm_num) a1 hδ.le hδ.le ha ha
  have B2 := mul_close b0 (by norm_num) (by norm_num) b1 hδ.le hδ.le hb hb
  have AB := mul_close b0 (by norm_num) (by norm_num) b1 hδ.le hδ.le ha hb
  have a20 : 0 ≤ a * a := mul_nonneg a0 a0
  have b20 : 0 ≤ b * b := mul_nonneg b0 b0
  have ab0 : 0 ≤ a * b := mul_nonneg a0 b0
  have a21 : a * a ≤ 1 := mul_le_one' a1 a0 a1
  have b21 : b * b ≤ 1 := mul_le_one' b1 b0 b1
  have ab1 : a * b ≤ 1 := mul_le_one' a1 b0 b1
  have d2 : 0 ≤ δ + δ := by linarith
  have A4 := mul_close a20 (by norm_num) (by norm_num) a21 d2 d2 A2 A2
  have A3B := mul_close ab0 (by norm_num) (by norm_num) ab1 d2 d2 A2 AB
  have A2B2 := mul_close b20 (by norm_num) (by norm_num) b21 d2 d2 A2 B2
  have AB3 := mul_close b20 (by norm_num) (by norm_num) b21 d2 d2 AB B2
  have B4 := mul_close b20 (by norm_num) (by norm_num) b21 d2 d2 B2 B2
  have d4 : 0 ≤ (δ + δ) + (δ + δ) := by linarith
  have h4 := mul_close a0 (by norm_num) (by norm_num) a1 d4 hδ.le A2B2 ha
  have h5 := mul_close b0 (by norm_num) (by norm_num) b1 d4 hδ.le AB3 hb
  have h6 : δ * (a * b * a) ≤ δ * 1 := mul_le_mul_of_nonneg_left (mul_le_one' ab1 a0 a1) hδ.le
  have h7 : δ * (b * b * b) ≤ δ * 1 := mul_le_mul_of_nonneg_left (mul_le_one' b21 b0 b1) hδ.le
  have r1 : a ^ 4 = a * a * (a * a) := by ring
  have r2 : b * a ^ 3 = a * a * (a * b) := by ring
  have r3 : a ^ 2 * b ^ 2 = a * a * (b * b) := by ring
  have r4 : a * b ^ 3 = a * b * (b * b) := by ring
  have r5 : b ^ 4 = b * b * (b * b) := by ring
  have r6 : (a * b + δ) * (b * a ^ 2) = a * a * (b * b) * a + δ * (a * b * a) := by ring
  have r7 : (a * b + δ) * b ^ 3 = a * b * (b * b) * b + δ * (b * b * b) := by ring
  rw [r1, r2, r3, r4, r5, r6, r7]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The arithmetic of the three cases, normalised to `n = 1`. -/
theorem link_arith {a b δ l₀ l₁ l₂ l₃ l₄ μ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (hab : a + b = 1)
    (ha : |a - 2 / 3| ≤ δ) (p₁ : 0 ≤ l₁) (p₂ : 0 ≤ l₂) (p₃ : 0 ≤ l₃) (p₄ : 0 ≤ l₄)
    (r₁ : l₁ ≤ b * a ^ 3) (q₂ : l₂ ≤ a ^ 2 * b ^ 2) (q₃ : l₃ ≤ a * b ^ 3) (q₄ : l₄ ≤ b ^ 4)
    (h12 : b * l₁ + a * l₂ ≤ (a * b + δ) * (b * a ^ 2)) (h34 : b * l₃ + a * l₄ ≤ (a * b + δ) * b ^ 3)
    (e0 : (l₁ ≤ δ ∧ l₃ ≤ δ) ∨ l₀ ≤ 4 * δ) (e4 : (l₀ ≤ δ ∧ l₂ ≤ δ) ∨ l₄ ≤ 4 * δ)
    (hμ₁ : μ ≤ b * a ^ 3 - l₁) (hμ₀ : μ ≤ a ^ 4 - l₀) :
    l₀ + 4 * l₁ + 6 * l₂ + 4 * l₃ + l₄ ≤ 40 / 81 + 1000 * δ - μ := by
  obtain ⟨hl, hu⟩ := abs_le.1 ha
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := monomials hδ (a := a) (b := b) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have g1 : δ * l₁ ≤ δ * 1 := mul_le_mul_of_nonneg_left (by linarith) hδ.le
  have g2 : δ * l₂ ≤ δ * 1 := mul_le_mul_of_nonneg_left (by linarith) hδ.le
  have g3 : δ * l₃ ≤ δ * 1 := mul_le_mul_of_nonneg_left (by linarith) hδ.le
  have g4 : δ * l₄ ≤ δ * 1 := mul_le_mul_of_nonneg_left (by linarith) hδ.le
  have f1 : (1 / 3 - δ) * l₁ ≤ b * l₁ := mul_le_mul_of_nonneg_right (by linarith) p₁
  have f2 : (2 / 3 - δ) * l₂ ≤ a * l₂ := mul_le_mul_of_nonneg_right (by linarith) p₂
  have f3 : (1 / 3 - δ) * l₃ ≤ b * l₃ := mul_le_mul_of_nonneg_right (by linarith) p₃
  have f4 : (2 / 3 - δ) * l₄ ≤ a * l₄ := mul_le_mul_of_nonneg_right (by linarith) p₄
  rcases e4 with ⟨x0, x2⟩ | x4
  · linarith
  · rcases e0 with ⟨x1, x3⟩ | x0
    · linarith
    · linarith

/-- Part (i). -/
theorem link_bound {G : FiveGraph V} (hG : G.IndepNbhds) {A B : Finset V} (hAB : Disjoint A B)
    (hU : A ∪ B = univ) {n δ μ : ℝ}
    (hn : 0 < n) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (hab : (A.card : ℝ) + B.card = n)
    (ha : |(A.card : ℝ) / n - 2 / 3| ≤ δ)
    (hM₁ : ∑ z ∈ B, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A,
      χ[({z, p, q, r, s} : Finset V) ∉ G.edges] < (δ * n) ^ 5)
    (hM₃ : ∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B, ∑ p ∈ A, ∑ q ∈ A,
      χ[({x, y, z, p, q} : Finset V) ∉ G.edges] < (δ * n) ^ 5) (v : V)
    (h₁ : μ * n ^ 4 ≤ ∑ z ∈ B, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, χ[({v, z, p, q, r} : Finset V) ∉ G.edges])
    (h₀ : μ * n ^ 4 ≤ ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[({v, p, q, r, s} : Finset V) ∉ G.edges]) :
    24 * (deg G v : ℝ) ≤ (40 / 81 + 1000 * δ - μ) * n ^ 4 := by
  have a0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have b0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have hAn : (A.card : ℝ) ≤ n := by linarith
  have hBn : (B.card : ℝ) ≤ n := by linarith
  have cc : ∀ (P : Prop) [Decidable P], χ[¬ P] = 1 - χ[P] := by
    intro P _; by_cases h : P <;> simp [h]
  have bd : ∀ (S₁ S₂ S₃ S₄ : Finset V) (f : V → V → V → V → Finset V),
      0 ≤ ∑ p ∈ S₁, ∑ q ∈ S₂, ∑ r ∈ S₃, ∑ s ∈ S₄, χ[f p q r s ∈ G.edges] ∧
      ∑ p ∈ S₁, ∑ q ∈ S₂, ∑ r ∈ S₃, ∑ s ∈ S₄, χ[f p q r s ∉ G.edges] =
        S₁.card * (S₂.card * (S₃.card * S₄.card)) -
          ∑ p ∈ S₁, ∑ q ∈ S₂, ∑ r ∈ S₃, ∑ s ∈ S₄, χ[f p q r s ∈ G.edges] ∧
      0 ≤ ∑ p ∈ S₁, ∑ q ∈ S₂, ∑ r ∈ S₃, ∑ s ∈ S₄, χ[f p q r s ∉ G.edges] := by
    intro S₁ S₂ S₃ S₄ f
    refine ⟨Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun r _ =>
      Finset.sum_nonneg fun s _ => chi_nonneg _, ?_, Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
      Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => chi_nonneg _⟩
    simp only [cc, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have i12 := adj12 hG hn hδ hAn hBn hM₁ v
  have i34 := adj34 hG hn hδ hAn hBn hM₁ v
  have x0 := excl0 hG hn hδ (by linarith) hAn hM₁ hM₃ v
  have x4 := excl4 hG hn hδ (by linarith) hBn hM₁ hM₃ v
  obtain ⟨u0, v0, w0⟩ := bd A A A A fun p q r s => {v, p, q, r, s}
  obtain ⟨u1, v1, w1⟩ := bd B A A A fun p q r s => {v, p, q, r, s}
  obtain ⟨u2, v2, w2⟩ := bd B B A A fun p q r s => {v, p, q, r, s}
  obtain ⟨u3, v3, w3⟩ := bd B B B A fun p q r s => {v, p, q, r, s}
  obtain ⟨u4, v4, w4⟩ := bd B B B B fun p q r s => {v, p, q, r, s}
  rw [v0] at h₀
  rw [v1] at h₁
  rw [v2] at w2
  rw [v3] at w3
  rw [v4] at w4
  rw [deg_eq hAB hU]
  generalize (∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[({v, p, q, r, s} : Finset V) ∈ G.edges]) = L₀ at *
  generalize (∑ z ∈ B, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, χ[({v, z, p, q, r} : Finset V) ∈ G.edges]) = L₁ at *
  generalize (∑ y ∈ B, ∑ z ∈ B, ∑ p ∈ A, ∑ q ∈ A, χ[({v, y, z, p, q} : Finset V) ∈ G.edges]) = L₂ at *
  generalize (∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B, ∑ p ∈ A, χ[({v, x, y, z, p} : Finset V) ∈ G.edges]) = L₃ at *
  generalize (∑ w ∈ B, ∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B, χ[({v, w, x, y, z} : Finset V) ∈ G.edges]) = L₄ at *
  generalize (A.card : ℝ) = a at *
  generalize (B.card : ℝ) = b at *
  rw [v1] at w1
  clear v0 v1 v2 v3 v4 hM₁ hM₃ bd w0 cc
  have hn4 : 0 < n ^ 4 := by positivity
  have hn5 : 0 < n ^ 5 := by positivity
  have hn' := hn.ne'
  obtain ⟨α, rfl⟩ : ∃ α, a = α * n := ⟨a / n, by field_simp⟩
  obtain ⟨β, rfl⟩ : ∃ β, b = β * n := ⟨b / n, by field_simp⟩
  obtain ⟨l₀, rfl⟩ : ∃ l, L₀ = l * n ^ 4 := ⟨L₀ / n ^ 4, by field_simp⟩
  obtain ⟨l₁, rfl⟩ : ∃ l, L₁ = l * n ^ 4 := ⟨L₁ / n ^ 4, by field_simp⟩
  obtain ⟨l₂, rfl⟩ : ∃ l, L₂ = l * n ^ 4 := ⟨L₂ / n ^ 4, by field_simp⟩
  obtain ⟨l₃, rfl⟩ : ∃ l, L₃ = l * n ^ 4 := ⟨L₃ / n ^ 4, by field_simp⟩
  obtain ⟨l₄, rfl⟩ : ∃ l, L₄ = l * n ^ 4 := ⟨L₄ / n ^ 4, by field_simp⟩
  rw [mul_div_cancel_right₀ _ hn'] at ha
  have key := link_arith (a := α) (b := β) (l₀ := l₀) (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) (l₄ := l₄) (μ := μ) hδ hδ1
    (mul_right_cancel₀ hn' (by linarith)) ha
    (nonneg_of_mul_nonneg_left u1 hn4) (nonneg_of_mul_nonneg_left u2 hn4)
    (nonneg_of_mul_nonneg_left u3 hn4) (nonneg_of_mul_nonneg_left u4 hn4)
    (le_of_mul_le_mul_right (by linarith) hn4) (le_of_mul_le_mul_right (by linarith) hn4) (le_of_mul_le_mul_right (by linarith) hn4)
    (le_of_mul_le_mul_right (by linarith) hn4) (le_of_mul_le_mul_right (by linarith) hn5)
    (le_of_mul_le_mul_right (by linarith) hn5)
    (x0.imp (fun h => ⟨le_of_mul_le_mul_right h.1 hn4, le_of_mul_le_mul_right h.2 hn4⟩)
      fun h => le_of_mul_le_mul_right h hn4)
    (x4.imp (fun h => ⟨le_of_mul_le_mul_right h.1 hn4, le_of_mul_le_mul_right h.2 hn4⟩)
      fun h => le_of_mul_le_mul_right h hn4)
    (le_of_mul_le_mul_right (by linarith) hn4) (le_of_mul_le_mul_right (by linarith) hn4)
  have := mul_le_mul_of_nonneg_right key hn4.le
  linarith

end Turan5.Local
