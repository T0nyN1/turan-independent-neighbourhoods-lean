import Powers.High.Defs
import Powers.High.Count

/-!
# The bound from the equal contributions of `N(S) ∩ A`
-/

namespace Powers.High

open Finset Powers.Mid

variable {n : ℕ} {G : KGraph 4 (Fin n)} {A : Finset (Fin n)}

theorem card_A (hn : 1 ≤ n) (A : Finset (Fin n)) : (A.card : ℝ) = n * ratio A := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [ratio_eq]; field_simp

theorem card_B (hn : 1 ≤ n) (A : Finset (Fin n)) : ((univ \ A).card : ℝ) = n * (1 - ratio A) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← compl_div hn A]; field_simp

theorem card_xx (hn : 1 ≤ n) (T : Finset (Fin n)) : ((G.nbhd T ∩ A).card : ℝ) = n * xx G A T := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold xx; field_simp

theorem card_yy (hn : 1 ≤ n) (T : Finset (Fin n)) : ((G.nbhd T \ A).card : ℝ) = n * yy G A T := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold yy; field_simp

/-- The pairs of a triple with one vertex outside `A` and a vertex of it in `U ⊆ A`. -/
theorem sum_one_card {U : Finset (Fin n)} (hU : U ⊆ A) : ∑ T ∈ trip A 1, (T ∩ U).card ≤ U.card * (A.card * (univ \ A).card) := by
  have h1 : ∑ T ∈ trip A 1, (T ∩ U).card = ∑ v ∈ U, ((trip A 1).filter fun T => v ∈ T).card := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun T _ => ?_
    rw [← sum_filter]
    congr 1
    ext v; simp only [mem_inter, mem_filter]; tauto
  rw [h1, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun v hv => ?_
  rw [← card_product]
  refine (card_le_card ?_).trans (card_image_le (s := A ×ˢ (univ \ A)) (f := fun x => insert v {x.1, x.2}))
  intro T hT
  obtain ⟨hT1, hvT⟩ := mem_filter.1 hT
  have hc := trip_card hT1
  have ht : (T \ A).card = 1 := (mem_filter.1 hT1).2
  obtain ⟨u, hu⟩ := card_eq_one.1 ht
  have h4 := Base.typ_add_card_inter A T
  have h5 : ((T ∩ A).erase v).card = 1 := by
    rw [card_erase_of_mem (mem_inter.2 ⟨hvT, hU hv⟩)]; unfold typ at h4; omega
  obtain ⟨y, hy⟩ := card_eq_one.1 h5
  have hy' : y ∈ (T ∩ A).erase v := by rw [hy]; exact mem_singleton_self y
  have hu' : u ∈ T \ A := by rw [hu]; exact mem_singleton_self u
  refine mem_image.2 ⟨(y, u), mem_product.2 ⟨(mem_inter.1 (mem_of_mem_erase hy')).2, mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hu').2⟩⟩, ?_⟩
  ext w
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact hvT
    · exact (mem_inter.1 (mem_of_mem_erase hy')).1
    · exact (mem_sdiff.1 hu').1
  · intro hw
    by_cases hwA : w ∈ A
    · by_cases hwv : w = v
      · exact Or.inl hwv
      · have : w ∈ (T ∩ A).erase v := mem_erase.2 ⟨hwv, mem_inter.2 ⟨hw, hwA⟩⟩
        rw [hy] at this
        exact Or.inr (Or.inl (mem_singleton.1 this))
    · have : w ∈ T \ A := mem_sdiff.2 ⟨hw, hwA⟩
      rw [hu] at this
      exact Or.inr (Or.inr (mem_singleton.1 this))

/-- A triple inside `N(S)` has no common neighbour with `S`. -/
theorem inside_xy (h : Setup G A) {S T : Finset (Fin n)} (hS : S.card = 3) (hT : T.card = 3) (hTS : T ⊆ G.nbhd S) :
    xx G A T ≤ ratio A - xx G A S ∧ yy G A T ≤ 1 - ratio A - yy G A S ∧ xx G A T + yy G A T ≤ 1 - xx G A S - yy G A S := by
  have hn := h.one_le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hd := nbhd_disjoint h.indep (by rw [hS]) (by rw [hT]) hTS
  have h1 : (G.nbhd T ∩ A).card + (G.nbhd S ∩ A).card ≤ A.card := by
    rw [← card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left)]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have h2 : (G.nbhd T \ A).card + (G.nbhd S \ A).card ≤ (univ \ A).card := by
    rw [← card_union_of_disjoint (hd.mono sdiff_subset sdiff_subset)]
    exact card_le_card (union_subset (sdiff_subset_sdiff (subset_univ _) le_rfl) (sdiff_subset_sdiff (subset_univ _) le_rfl))
  have h1' : ((G.nbhd T ∩ A).card : ℝ) + (G.nbhd S ∩ A).card ≤ A.card := by exact_mod_cast h1
  have h2' : ((G.nbhd T \ A).card : ℝ) + (G.nbhd S \ A).card ≤ (univ \ A).card := by exact_mod_cast h2
  rw [card_xx hn, card_xx hn, card_A hn] at h1'
  rw [card_yy hn, card_yy hn, card_B hn] at h2'
  have h3 : xx G A T + xx G A S ≤ ratio A := le_of_mul_le_mul_left (by linarith) hn0
  have h4 : yy G A T + yy G A S ≤ 1 - ratio A := le_of_mul_le_mul_left (by linarith) hn0
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The number of triples with one vertex outside `A` inside `N(S)`. -/
theorem card_one_inside (hn : 1 ≤ n) (S : Finset (Fin n)) :
    2 * (((trip A 1).filter fun T => T ⊆ G.nbhd S).card : ℝ) = (n : ℝ) ^ 3 * (xx G A S ^ 2 * yy G A S) - (n : ℝ) ^ 2 * (xx G A S * yy G A S) := by
  rw [card_inside A _ 1 (by norm_num)]
  norm_num
  rw [Nat.cast_choose_two, card_xx hn, card_yy hn]
  ring

/-- The number of triples outside `A` inside `N(S)`. -/
theorem card_three_inside (hn : 1 ≤ n) (S : Finset (Fin n)) :
    (n : ℝ) ^ 3 * yy G A S ^ 3 - 9 * (n : ℝ) ^ 2 ≤ 6 * (((trip A 3).filter fun T => T ⊆ G.nbhd S).card : ℝ) := by
  rw [card_inside A _ 3 (by norm_num)]
  have h1 := choose_ge (m := (G.nbhd S \ A).card) (n := n) (r := 3) ((card_le_univ _).trans (Fintype.card_fin n).le) (by norm_num)
  norm_num [Nat.factorial] at h1 ⊢
  rw [card_yy hn, mul_pow] at h1
  linarith

theorem xx_mem (h : Setup G A) {T : Finset (Fin n)} (hT : T.card = 3) :
    0 ≤ xx G A T ∧ 0 ≤ yy G A T ∧ yy G A T ≤ 1 - ratio A ∧ xx G A T + yy G A T ≤ ratio A :=
  ⟨xx_nonneg T, yy_nonneg T, yy_le h.one_le T, sum_le h hT⟩

/-- The triples with one vertex outside `A`. -/
theorem cap_one (h : Setup G A) {δ M : ℝ} (hδ₁ : δ ≤ 1)
    (hM₀ : 0 ≤ M) (hM₁ : M ≤ 1) (hM : ∀ T ∈ trip A 1, xx G A T + yy G A T - δ * xx G A T ≤ M)
    {S : Finset (Fin n)} (hS : S.card = 3) :
    ∑ T ∈ trip A 1, ((T ∩ (G.nbhd S ∩ A)).card : ℝ) * ((1 - δ) * xx G A T + yy G A T) ≤
      (n : ℝ) ^ 3 * (M * xx G A S * (ratio A * (1 - ratio A)) -
        (M - ((1 - δ) * (ratio A - xx G A S) + (1 - ratio A - yy G A S))) * (xx G A S ^ 2 * yy G A S)) + (n : ℝ) ^ 2 := by
  have hn := h.one_le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  obtain ⟨ha0, ha1⟩ := ratio_mem_unit hn A
  obtain ⟨hX0, hZ0, hZb, hs⟩ := xx_mem h hS
  set a := ratio A with ha
  set X := xx G A S with hX
  set Z := yy G A S with hZ
  set U := G.nbhd S ∩ A with hUdef
  have hU : U ⊆ A := inter_subset_right
  have hUc : (U.card : ℝ) = n * X := card_xx hn S
  set m' := (1 - δ) * (a - X) + (1 - a - Z) with hm'
  have hm0 : 0 ≤ m' := by
    have : 0 ≤ (1 - δ) * (a - X) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hcard : ∑ T ∈ trip A 1, ((T ∩ U).card : ℝ) ≤ (n : ℝ) ^ 3 * (X * (a * (1 - a))) := by
    have h1 := sum_one_card hU
    have h2 : ∑ T ∈ trip A 1, ((T ∩ U).card : ℝ) ≤ U.card * (A.card * (univ \ A).card) := by exact_mod_cast h1
    rw [hUc, card_A hn, card_B hn] at h2
    refine h2.trans (le_of_eq ?_); ring
  have hg : ∀ T ∈ trip A 1, (1 - δ) * xx G A T + yy G A T ≤ M := fun T hT => by linarith [hM T hT]
  rcases le_total m' M with hc | hc
  · -- split into the triples inside `N(S)` and the others
    have h3 : ∀ T ∈ trip A 1, ((T ∩ U).card : ℝ) * ((1 - δ) * xx G A T + yy G A T) ≤
        M * (T ∩ U).card - 2 * (M - m') * (if T ⊆ G.nbhd S then 1 else 0) := by
      intro T hT
      have hT3 := trip_card hT
      split_ifs with hin
      · obtain ⟨g1, g2, -⟩ := inside_xy h hS hT3 hin
        have h4 : (T ∩ U).card = 2 := by
          have h5 := Base.typ_add_card_inter A T
          have h6 : typ A T = 1 := (mem_filter.1 hT).2
          have h7 : T ∩ U = T ∩ A := by
            ext v; simp only [hUdef, mem_inter]
            exact ⟨fun hv => ⟨hv.1, hv.2.2⟩, fun hv => ⟨hv.1, hin hv.1, hv.2⟩⟩
          rw [h7]; omega
        rw [h4]
        have : (1 - δ) * xx G A T ≤ (1 - δ) * (a - X) := mul_le_mul_of_nonneg_left g1 (by linarith)
        push_cast
        linarith
      · have := mul_le_mul_of_nonneg_left (hg T hT) (Nat.cast_nonneg (α := ℝ) (T ∩ U).card)
        linarith
    refine (sum_le_sum h3).trans ?_
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_boole]
    have h4 := mul_le_mul_of_nonneg_left hcard hM₀
    have h9 := card_one_inside (G := G) (A := A) hn S
    have h10 : 2 * (M - m') * (((trip A 1).filter fun T => T ⊆ G.nbhd S).card : ℝ) =
        (M - m') * ((n : ℝ) ^ 3 * (X ^ 2 * Z) - (n : ℝ) ^ 2 * (X * Z)) := by rw [← h9]; ring
    have h5 : (M - m') * (X * Z) ≤ 1 := by
      have h6 : X * Z ≤ 1 := by nlinarith
      have h7 : 0 ≤ X * Z := by positivity
      nlinarith
    have h8 := mul_le_mul_of_nonneg_left h5 hn2
    rw [h10]
    linarith
  · have h3 : ∑ T ∈ trip A 1, ((T ∩ U).card : ℝ) * ((1 - δ) * xx G A T + yy G A T) ≤ M * ∑ T ∈ trip A 1, ((T ∩ U).card : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun T hT => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hg T hT) (Nat.cast_nonneg _)
    have h4 := mul_le_mul_of_nonneg_left hcard hM₀
    have h5 : 0 ≤ (n : ℝ) ^ 3 * ((m' - M) * (X ^ 2 * Z)) := by
      have : 0 ≤ m' - M := by linarith
      positivity
    linarith

/-- The triples outside `A`. -/
theorem cap_three (h : Setup G A) {S : Finset (Fin n)} (hS : S.card = 3) :
    ∑ T ∈ trip A 3, ((G.nbhd T ∩ (G.nbhd S ∩ A)).card : ℝ) / n ≤
      (n : ℝ) ^ 3 * (xx G A S * ((1 - ratio A) ^ 3 - yy G A S ^ 3) / 6) + 3 / 2 * (n : ℝ) ^ 2 := by
  have hn := h.one_le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  obtain ⟨ha0, ha1⟩ := ratio_mem_unit hn A
  obtain ⟨hX0, hZ0, hZb, hs⟩ := xx_mem h hS
  set a := ratio A with ha
  set X := xx G A S with hX
  set Z := yy G A S with hZ
  set U := G.nbhd S ∩ A with hUdef
  have hUc : (U.card : ℝ) = n * X := card_xx hn S
  have h3 : ∀ T ∈ trip A 3, ((G.nbhd T ∩ U).card : ℝ) / n ≤ X - X * (if T ⊆ G.nbhd S then 1 else 0) := by
    intro T hT
    split_ifs with hin
    · have hd := nbhd_disjoint h.indep (by rw [hS]) (by rw [trip_card hT]) hin
      have : G.nbhd T ∩ U = ∅ := disjoint_iff_inter_eq_empty.1 (hd.mono_right inter_subset_left)
      rw [this]; simp
    · rw [mul_zero, sub_zero, div_le_iff₀ hn0, mul_comm, ← hUc]
      exact_mod_cast card_le_card inter_subset_right
  refine (sum_le_sum h3).trans ?_
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_boole]
  have h4 := trip_card_le hn A (j := 3) (by norm_num)
  norm_num [Nat.factorial, ← ha] at h4
  have h5 := card_three_inside (G := G) (A := A) hn S
  have h6 := mul_le_mul_of_nonneg_right h4 hX0
  have h7 := mul_le_mul_of_nonneg_right h5 hX0
  have h8 : X * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have : X ≤ 1 := by linarith
    nlinarith
  linarith

/-- The bound from equal contributions. -/
theorem cap (h : Setup G A) {p e K δ M : ℝ} (hp : 1 ≤ p) (hE : ∀ X : Finset (Fin n), |equalErr G p X| ≤ e * (n : ℝ) ^ 3) (he : 0 ≤ e)
    (hK : K = ratio A ^ (p - 1)) (hδ₁ : δ ≤ 1) (hδ : (1 - ratio A) ^ (p - 1) ≤ (1 - (3 + p) * δ) * K)
    (hM₀ : 0 ≤ M) (hM₁ : M ≤ 1) (hM : ∀ T ∈ trip A 1, xx G A T + yy G A T - δ * xx G A T ≤ M)
    {S : Finset (Fin n)} (hS : S.card = 3) :
    xx G A S * (6 * Sn G p / (n : ℝ) ^ 3) ≤ K * (xx G A S * vee (ratio A) δ M (xx G A S) (yy G A S)) + 12 * (e + 1 / n) := by
  have hn := h.one_le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  obtain ⟨ha0, ha1⟩ := ratio_mem_unit hn A
  obtain ⟨hX0, hZ0, hZb, hs⟩ := xx_mem h hS
  set a := ratio A with ha
  set X := xx G A S with hX
  set Z := yy G A S with hZ
  set U := G.nbhd S ∩ A with hUdef
  have hU : U ⊆ A := inter_subset_right
  have hUc : (U.card : ℝ) = n * X := card_xx hn S
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hK1 : K ≤ 1 := by rw [hK]; exact Real.rpow_le_one ha0 ha1 (by linarith)
  have hsw := swap h hU hp (K := K) (δ := δ)
    (fun T hT => by rw [hK]; exact Real.rpow_le_rpow (by positivity) (codeg_le_a h hT) (by linarith))
    (fun T hT => by
      refine le_trans (Real.rpow_le_rpow (by positivity) (codeg_le_b h hT) (by linarith)) ?_
      rw [compl_div hn A]; exact hδ)
  have one := cap_one h hδ₁ hM₀ hM₁ hM hS
  have three := cap_three h hS
  rw [← ha, ← hX, ← hZ, ← hUdef] at one three
  -- together
  have err := hE U
  have hsum : equalErr G p U = ∑ T ∈ (univ : Finset (Fin n)).powersetCard 3, (((T ∩ U).card : ℝ) * (((G.nbhd T).card : ℝ) / n) ^ p +
        p * (((G.nbhd T).card : ℝ) / n) ^ (p - 1) * (((G.nbhd T ∩ U).card : ℝ) / n)) - (3 + p) * X * Sn G p := by
    unfold equalErr Sn
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun T _ => ?_
    rw [show ((U.card : ℝ) / n) = X from rfl]
  have h9 : -(e * (n : ℝ) ^ 3) ≤ equalErr G p U := (abs_le.1 err).1
  have h3p : 0 < 3 + p := by linarith
  have h18 : 0 ≤ e * (n : ℝ) ^ 3 := by positivity
  have h10 : (3 + p) * (X * Sn G p) ≤ (3 + p) * (K * ((n : ℝ) ^ 3 * (X * vee a δ M X Z / 6) + 2 * (n : ℝ) ^ 2) + e * (n : ℝ) ^ 3) := by
    have h11 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 1 / 2 by norm_num)) three)
      (show 0 ≤ (3 + p) * K by positivity)
    have h12 : e * (n : ℝ) ^ 3 ≤ (3 + p) * (e * (n : ℝ) ^ 3) := by nlinarith
    have h13 : 1 / 2 * ((n : ℝ) ^ 3 * (M * X * (a * (1 - a)) - (M - ((1 - δ) * (a - X) + (1 - a - Z))) * (X ^ 2 * Z)) + (n : ℝ) ^ 2) +
        ((n : ℝ) ^ 3 * (X * ((1 - a) ^ 3 - Z ^ 3) / 6) + 3 / 2 * (n : ℝ) ^ 2) = (n : ℝ) ^ 3 * (X * vee a δ M X Z / 6) + 2 * (n : ℝ) ^ 2 := by
      unfold vee
      ring
    rw [h13] at h11
    linarith
  have h14 := le_of_mul_le_mul_left h10 h3p
  have h15 : K * (2 * (n : ℝ) ^ 2) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
  have h16 : X * Sn G p ≤ (n : ℝ) ^ 3 / 6 * (K * (X * vee a δ M X Z) + 12 * (e + 1 / n)) := by
    have h17 : (n : ℝ) ^ 3 / 6 * (12 * (e + 1 / n)) = 2 * e * (n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2 := by field_simp; ring
    rw [mul_add, h17]
    linarith
  rw [show X * (6 * Sn G p / (n : ℝ) ^ 3) = X * Sn G p * (6 / (n : ℝ) ^ 3) by ring]
  refine (mul_le_mul_of_nonneg_right h16 (by positivity)).trans (le_of_eq ?_)
  field_simp

end Powers.High
