import PowersFive.Transfer.One
import PowersFive.Glue.Equal

/-!
# Sums over ordered 4-tuples

`t : Fin 4 → V` is a 4-tuple of vertices, with repetitions allowed. If two entries agree, the neighbourhood of the set of its entries is empty, so such
tuples contribute `0`; hence all identities hold without error terms. `f : V → ι` is a partition of the vertices.
-/

namespace PowersFive.Dual

open Finset Powers

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The codegree of a tuple, divided by `n`. -/
noncomputable def cod (G : KGraph 5 (Fin n)) (t : Fin 4 → Fin n) : ℝ := ((G.nbhd (univ.image t)).card : ℝ) / n

/-- The part of the neighbourhood in cell `i`, divided by `n`. -/
noncomputable def part (G : KGraph 5 (Fin n)) (f : Fin n → ι) (t : Fin 4 → Fin n) (i : ι) : ℝ := (((G.nbhd (univ.image t)).filter fun v => f v = i).card : ℝ) / n

/-- The cell `i`. -/
def cell (f : Fin n → ι) (i : ι) : Finset (Fin n) := univ.filter fun v => f v = i

/-- The size of cell `i`, divided by `n`. -/
noncomputable def sz (f : Fin n → ι) (i : ι) : ℝ := ((cell f i).card : ℝ) / n

/-- How often `i` occurs in a word. -/
def cnt (w : Fin 4 → ι) (i : ι) : ℕ := (univ.filter fun j => w j = i).card

omit [Fintype ι] in
theorem part_nonneg (G : KGraph 5 (Fin n)) (f : Fin n → ι) (t : Fin 4 → Fin n) (i : ι) : 0 ≤ part G f t i := by unfold part; positivity

theorem cod_nonneg (G : KGraph 5 (Fin n)) (t : Fin 4 → Fin n) : 0 ≤ cod G t := by unfold cod; positivity

omit [Fintype ι] in
theorem sz_nonneg (f : Fin n → ι) (i : ι) : 0 ≤ sz f i := by unfold sz; positivity

omit [Fintype ι] in
theorem part_le (G : KGraph 5 (Fin n)) (f : Fin n → ι) (t : Fin 4 → Fin n) (i : ι) : part G f t i ≤ sz f i := by
  unfold part sz cell
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card (filter_subset_filter _ (subset_univ _)))) (Nat.cast_nonneg _)

theorem sum_part (G : KGraph 5 (Fin n)) (f : Fin n → ι) (t : Fin 4 → Fin n) : ∑ i, part G f t i = cod G t := by
  unfold part cod
  rw [← sum_div, ← Nat.cast_sum]
  congr 2
  exact (card_eq_sum_card_fiberwise fun v _ => mem_univ (f v)).symm

theorem sum_sz (hn : 1 ≤ n) (f : Fin n → ι) : ∑ i, sz f i = 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h : ∑ i, (cell f i).card = n :=
    (card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (t := univ) (f := f) fun v _ => mem_univ (f v)).symm.trans (by simp)
  unfold sz
  rw [← sum_div, ← Nat.cast_sum, h, div_self hn0.ne']

/-- A weighted sum over the parts of the neighbourhood. -/
theorem sum_mul_part (G : KGraph 5 (Fin n)) (f : Fin n → ι) (t : Fin 4 → Fin n) (L : ι → ℝ) :
    ∑ i, L i * part G f t i = (∑ v ∈ G.nbhd (univ.image t), L (f v)) / n := by
  unfold part
  rw [← sum_fiberwise_of_maps_to (s := G.nbhd (univ.image t)) (t := univ) (g := f) (fun v _ => mem_univ _), sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2], sum_const, nsmul_eq_mul]
  ring

/-! ## Tuples and sets -/

theorem nbhd_image_of_not_inj (G : KGraph 5 (Fin n)) {t : Fin 4 → Fin n} (ht : ¬ Function.Injective t) : G.nbhd (univ.image t) = ∅ := by
  have h1 : (univ.image t).card < 4 := by
    have h2 : (univ.image t).card ≤ 4 := card_image_le.trans (by simp)
    refine lt_of_le_of_ne h2 fun h3 => ht ?_
    have := card_image_iff.1 (h3.trans (by simp : 4 = (univ : Finset (Fin 4)).card))
    rwa [coe_univ, Set.injOn_univ] at this
  ext v
  simp only [mem_nbhd, notMem_empty, iff_false]
  intro hv
  have := G.card_eq _ hv
  have := card_insert_le v (univ.image t)
  omega

/-- A set with four elements is the set of entries of exactly `24` tuples. -/
theorem card_quadruples {T : Finset (Fin n)} (hT : T.card = 4) : (univ.filter fun t : Fin 4 → Fin n => univ.image t = T).card = 24 := by
  have h : (univ.filter fun x : Fin 4 → Fin n => univ.image x = T) = (univ : Finset (Fin 4 ↪ T)).image fun f i => (f i : Fin n) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hx
      have hinj : Function.Injective x := by
        have h5 : (univ.image x).card = (univ : Finset (Fin 4)).card := by rw [hx, hT]; simp
        have := Finset.card_image_iff.1 h5
        rwa [Finset.coe_univ, Set.injOn_univ] at this
      exact ⟨⟨fun i => ⟨x i, hx ▸ mem_image_of_mem x (mem_univ i)⟩, fun i j hij => hinj (congrArg Subtype.val hij)⟩, rfl⟩
    · rintro ⟨f, rfl⟩
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro v hv
        obtain ⟨i, _, rfl⟩ := mem_image.1 hv
        exact (f i).2
      · have hf : Function.Injective fun i => (f i : Fin n) := Subtype.val_injective.comp f.injective
        rw [Finset.card_image_of_injective _ hf, hT]
        simp
  rw [h, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe, hT, Fintype.card_fin]
  · rfl
  · intro f g hfg
    ext i
    exact congrArg Fin.val (congrFun hfg i)

/-- A sum over injective tuples is `24` times the sum over the sets with four elements. -/
theorem sum_inj (F : Finset (Fin n) → ℝ) :
    ∑ t : Fin 4 → Fin n, (if Function.Injective t then F (univ.image t) else 0) = 24 * ∑ T ∈ (univ : Finset (Fin n)).powersetCard 4, F T := by
  rw [← sum_filter, ← sum_fiberwise_of_maps_to (s := univ.filter fun t : Fin 4 → Fin n => Function.Injective t)
    (t := (univ : Finset (Fin n)).powersetCard 4) (g := fun t => univ.image t), mul_sum]
  · refine sum_congr rfl fun T hT => ?_
    have hT4 := (mem_powersetCard.1 hT).2
    rw [sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2], sum_const, nsmul_eq_mul, filter_filter]
    have : (univ.filter fun t : Fin 4 → Fin n => Function.Injective t ∧ univ.image t = T) = univ.filter fun t : Fin 4 → Fin n => univ.image t = T := by
      refine filter_congr fun t _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      have := card_image_iff.1 (show (univ.image t).card = (univ : Finset (Fin 4)).card by rw [h, hT4]; simp)
      rwa [coe_univ, Set.injOn_univ] at this
    rw [this, card_quadruples hT4]
    norm_num
  · intro t ht
    refine mem_powersetCard.2 ⟨subset_univ _, ?_⟩
    rw [card_image_of_injective _ (mem_filter.1 ht).2]; simp

theorem sum_cod_rpow (G : KGraph 5 (Fin n)) {p : ℝ} (hp : 1 ≤ p) : ∑ t : Fin 4 → Fin n, cod G t ^ p = 24 * Sn G p := by
  unfold Sn
  rw [← sum_inj]
  refine sum_congr rfl fun t _ => ?_
  split_ifs with h
  · rfl
  · unfold cod
    rw [nbhd_image_of_not_inj G h]
    simp [Real.zero_rpow (show p ≠ 0 by linarith)]

omit [Fintype ι] in
theorem cnt_eq_card (f : Fin n → ι) {t : Fin 4 → Fin n} (ht : Function.Injective t) (i : ι) :
    cnt (fun j => f (t j)) i = (univ.image t ∩ cell f i).card := by
  unfold cnt cell
  rw [show univ.image t ∩ (univ.filter fun v => f v = i) = (univ.filter fun j => f (t j) = i).image t by
    ext v
    simp only [mem_inter, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, rfl⟩, h⟩; exact ⟨j, h, rfl⟩
    · rintro ⟨j, h, rfl⟩; exact ⟨⟨j, rfl⟩, h⟩]
  exact (card_image_of_injective _ ht).symm

omit [Fintype ι] in
theorem sum_equal (G : KGraph 5 (Fin n)) (f : Fin n → ι) {p : ℝ} (hp : 1 ≤ p) (i : ι) :
    ∑ t : Fin 4 → Fin n, ((cnt (fun j => f (t j)) i : ℝ) * cod G t ^ p + p * cod G t ^ (p - 1) * part G f t i - (4 + p) * sz f i * cod G t ^ p) =
      24 * equalErr G p (cell f i) := by
  unfold equalErr
  rw [← sum_inj]
  refine sum_congr rfl fun t _ => ?_
  split_ifs with h
  · rw [cnt_eq_card f h]
    unfold cod part sz
    rw [show (G.nbhd (univ.image t)).filter (fun v => f v = i) = G.nbhd (univ.image t) ∩ cell f i by ext v; simp [cell]]
  · unfold cod part
    rw [nbhd_image_of_not_inj G h]
    simp [Real.zero_rpow (show p ≠ 0 by linarith)]

/-! ## The number of tuples of a given type -/

/-- A sum of a function of the cells of the entries. -/
theorem sum_word (hn : 1 ≤ n) (f : Fin n → ι) (h : (Fin 4 → ι) → ℝ) :
    ∑ t : Fin 4 → Fin n, h (fun j => f (t j)) = (n : ℝ) ^ 4 * ∑ w : Fin 4 → ι, (∏ j, sz f (w j)) * h w := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← sum_fiberwise_of_maps_to (s := (univ : Finset (Fin 4 → Fin n))) (t := (univ : Finset (Fin 4 → ι))) (g := fun t j => f (t j))
    (fun t _ => mem_univ _), mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2], sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have h1 : (univ.filter fun t : Fin 4 → Fin n => (fun j => f (t j)) = w) = Fintype.piFinset fun j => cell f (w j) := by
    ext t
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, cell, funext_iff]
  rw [h1, Fintype.card_piFinset, Nat.cast_prod]
  unfold sz
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  field_simp

/-! ## Edges as 5-tuples -/

theorem image_insertNth (j : Fin 5) (v : Fin n) (t : Fin 4 → Fin n) :
    univ.image (Fin.insertNth (α := fun _ => Fin n) j v t) = insert v (univ.image t) := by
  ext u
  simp only [mem_image, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨i, rfl⟩
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
    · left; simp
    · right; exact ⟨k, by simp⟩
  · rintro (rfl | ⟨k, rfl⟩)
    · exact ⟨j, by simp⟩
    · exact ⟨j.succAbove k, by simp⟩

/-- Every entry of an ordered edge can be the last one. -/
theorem sum_edges_at (G : KGraph 5 (Fin n)) (H : (Fin 4 → Fin n) → Fin n → ℝ) (j : Fin 5) :
    ∑ x : Fin 5 → Fin n, (if univ.image x ∈ G.edges then H (fun i => x (j.succAbove i)) (x j) else 0) =
      ∑ t : Fin 4 → Fin n, ∑ v ∈ G.nbhd (univ.image t), H t v := by
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => Fin n) j), Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun t _ => ?_
  have h1 : ∀ v : Fin n, (if univ.image (Fin.insertNthEquiv (fun _ => Fin n) j (v, t)) ∈ G.edges then
      H (fun i => Fin.insertNthEquiv (fun _ => Fin n) j (v, t) (j.succAbove i)) (Fin.insertNthEquiv (fun _ => Fin n) j (v, t) j) else 0) =
      if v ∈ G.nbhd (univ.image t) then H t v else 0 := by
    intro v
    simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
    rw [image_insertNth]
    simp only [mem_nbhd]
  rw [sum_congr rfl fun v _ => h1 v, ← sum_filter]
  congr 1
  ext v; simp

/-- The sum over the five entries. -/
theorem five_sum_edges (G : KGraph 5 (Fin n)) (H : (Fin 4 → Fin n) → Fin n → ℝ) :
    5 * ∑ t : Fin 4 → Fin n, ∑ v ∈ G.nbhd (univ.image t), H t v =
      ∑ x : Fin 5 → Fin n, (if univ.image x ∈ G.edges then ∑ j : Fin 5, H (fun i => x (j.succAbove i)) (x j) else 0) := by
  have h1 : ∑ j : Fin 5, ∑ x : Fin 5 → Fin n, (if univ.image x ∈ G.edges then H (fun i => x (j.succAbove i)) (x j) else 0) =
      5 * ∑ t : Fin 4 → Fin n, ∑ v ∈ G.nbhd (univ.image t), H t v := by
    rw [sum_congr rfl fun j _ => sum_edges_at G H j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [← h1, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- The edge identities. -/
theorem sum_Lam_nonneg (G : KGraph 5 (Fin n)) (f : Fin n → ι) (Lam : (Fin 4 → ι) → ι → ℝ)
    (h : ∀ x : Fin 5 → Fin n, univ.image x ∈ G.edges → 0 ≤ ∑ j : Fin 5, Lam (fun i => f (x (j.succAbove i))) (f (x j))) :
    0 ≤ ∑ t : Fin 4 → Fin n, ∑ i, Lam (fun j => f (t j)) i * part G f t i := by
  have h1 := five_sum_edges G fun t v => Lam (fun j => f (t j)) (f v)
  have h2 : 0 ≤ ∑ t : Fin 4 → Fin n, ∑ v ∈ G.nbhd (univ.image t), Lam (fun j => f (t j)) (f v) := by
    have : 0 ≤ ∑ x : Fin 5 → Fin n, (if univ.image x ∈ G.edges then ∑ j : Fin 5, Lam (fun i => f (x (j.succAbove i))) (f (x j)) else 0) := by
      refine sum_nonneg fun x _ => ?_
      split_ifs with hx
      · exact h x hx
      · exact le_rfl
    linarith
  rw [sum_congr rfl fun t _ => sum_mul_part G f t _, ← sum_div]
  positivity

/-! ## The weighted edge bound -/

theorem J_le (G : Turan5.FiveGraph (Fin n)) (hG : G.IndepNbhds) {μ : Fin n → ℝ} (h : ∀ v, 0 ≤ μ v) : G.J μ ≤ 40 / 81 * (∑ v, μ v) ^ 5 := by
  set c := ∑ v, μ v with hc
  have hc0 : 0 ≤ c := sum_nonneg fun v _ => h v
  rcases hc0.eq_or_lt with h0 | h0
  · have h1 : ∀ v, μ v = 0 := fun v => (sum_eq_zero_iff_of_nonneg fun v _ => h v).1 (hc.symm.trans h0.symm) v (mem_univ v)
    have : G.J μ = 0 := by
      unfold Turan5.FiveGraph.J
      refine sum_eq_zero fun x _ => ?_
      rw [prod_eq_zero (mem_univ (0 : Fin 5)) (h1 _), zero_mul]
    rw [this, ← h0]; norm_num
  · have h2 := (Turan5.weightedBound (Fin n) G hG (fun v => μ v / c) (fun v => div_nonneg (h v) hc0) (by rw [← sum_div, ← hc, div_self h0.ne'])).le
    have h3 : G.J (fun v => μ v / c) = G.J μ / c ^ 5 := by
      unfold Turan5.FiveGraph.J
      rw [sum_div]
      refine sum_congr rfl fun x _ => ?_
      rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
      ring
    rw [h3, div_le_iff₀ (by positivity)] at h2
    exact h2

/-- The weighted edge bound for weights that are constant on the cells. -/
theorem sum_weight_le (hn : 1 ≤ n) (G : KGraph 5 (Fin n)) (hG : G.IndepNbhds) (f : Fin n → ι) {om : ι → ℝ} (h : ∀ i, 0 ≤ om i) :
    ∑ t : Fin 4 → Fin n, (∏ j, om (f (t j))) * ∑ i, om i * part G f t i ≤ (n : ℝ) ^ 4 * (40 / 81 * (∑ i, om i * sz f i) ^ 5) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := J_le (Tr.ofK G) (Tr.ofK_indep.2 hG) (μ := fun v => om (f v)) fun v => h _
  rw [Turan5.FiveGraph.J_eq_sum_nbhd] at h1
  have h2 : ∑ v, om (f v) = n * ∑ i, om i * sz f i := by
    rw [← sum_fiberwise_of_maps_to (s := (univ : Finset (Fin n))) (t := univ) (g := f) (fun v _ => mem_univ _), mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2], sum_const, nsmul_eq_mul]
    unfold sz cell
    field_simp
  rw [h2] at h1
  have h3 : ∑ t : Fin 4 → Fin n, (∏ j, om (f (t j))) * ∑ i, om i * part G f t i =
      (∑ t : Fin 4 → Fin n, (∏ j, om (f (t j))) * Turan5.wt (fun v => om (f v)) ((Tr.ofK G).nbhd (univ.image t))) / n := by
    rw [sum_div]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_mul_part, Tr.ofK_nbhd, Turan5.wt, mul_div_assoc]
  rw [h3, div_le_iff₀ hn0]
  refine h1.trans (le_of_eq ?_)
  ring

end PowersFive.Dual
