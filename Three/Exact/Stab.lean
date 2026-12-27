import Three.Exact.Fun

/-! # Stability (Theorem 4.1), first with explicit constants -/

set_option linter.unusedSectionVars false

namespace Three.Exact

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → ℝ} {φ : ℝ → ℝ}

theorem w_nonneg (G : ThreeGraph V) (hx : IsWeight x) (i j : V) : 0 ≤ G.w x i j :=
  sum_nonneg fun _ _ => hx.nonneg _

theorem sum_le_one (hx : IsWeight x) (A : Finset V) : ∑ i ∈ A, x i ≤ 1 :=
  hx.sum_one ▸ sum_le_sum_of_subset_of_nonneg (subset_univ A) fun i _ _ => hx.nonneg i

theorem w_le_one (G : ThreeGraph V) (hx : IsWeight x) (i j : V) : G.w x i j ≤ 1 := sum_le_one hx _

/-- `S_(0)` as a sum over all pairs. -/
theorem hinge_zero (G : ThreeGraph V) (hx : IsWeight x) :
    G.hinge x 0 = ∑ i, ∑ j, x i * x j * G.w x i j := by
  unfold ThreeGraph.hinge ThreeGraph.S
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs with h
  · subst h; simp [ThreeGraph.w]
  · change x i * x j * max (G.w x i j - 0) 0 = _
    rw [sub_zero, max_eq_left (w_nonneg G hx i j)]

/-- `S_(0)` is six times the weight of the edges. -/
theorem hinge_zero_eq (G : ThreeGraph V) (hx : IsWeight x) :
    G.hinge x 0 = 6 * ∑ e ∈ G.edges, ∏ i ∈ e, x i := by
  rw [hinge_zero G hx, ← sum_triples]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [ThreeGraph.w, ThreeGraph.nbhd, Finset.sum_filter, Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem hinge_zero_nonneg (G : ThreeGraph V) (hx : IsWeight x) : 0 ≤ G.hinge x 0 := by
  rw [hinge_zero G hx]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hx.nonneg i) (hx.nonneg j)) (w_nonneg G hx i j)

/-- If `φ(w) ≤ K w` for all codegree weights, then `S_φ ≤ K S_(0)`. -/
theorem S_le_mul (G : ThreeGraph V) (hx : IsWeight x) {K : ℝ}
    (hK : ∀ i j, i ≠ j → φ (G.w x i j) ≤ K * G.w x i j) : G.S x φ ≤ K * G.hinge x 0 := by
  rw [hinge_zero G hx, Finset.mul_sum]
  unfold ThreeGraph.S
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  split_ifs with h
  · subst h; simp [ThreeGraph.w]
  · nlinarith [mul_le_mul_of_nonneg_left (hK i j h) (mul_nonneg (hx.nonneg i) (hx.nonneg j))]

/-- The total weight of the triples with exactly two vertices in `A`. -/
theorem weight_odd_le (hx : IsWeight x) (A : Finset V) :
    6 * ∑ e ∈ (odd A).edges, ∏ i ∈ e, x i ≤ 3 * (∑ i ∈ A, x i) ^ 2 * (1 - ∑ i ∈ A, x i) := by
  set a := ∑ i ∈ A, x i with ha
  have hb : ∑ i ∈ Aᶜ, x i = 1 - a := by rw [← hx.sum_one, ← Finset.sum_add_sum_compl A]; ring
  have ha0 : 0 ≤ a := sum_nonneg fun i _ => hx.nonneg i
  have hb0 : 0 ≤ 1 - a := hb ▸ sum_nonneg fun i _ => hx.nonneg i
  rw [← hinge_zero_eq _ hx, hinge_zero _ hx, ← Finset.sum_add_sum_compl A]
  have w1 : ∀ i ∈ A, ∀ j ∈ A, (odd A).w x i j ≤ 1 - a := fun i hi j hj => by
    rw [← hb]
    by_cases h : i = j
    · subst h; simpa [ThreeGraph.w] using sum_nonneg fun i _ => hx.nonneg i
    · rw [ThreeGraph.w, odd_in_in A hi hj h]
  have w2 : ∀ i ∈ A, ∀ j ∈ Aᶜ, (odd A).w x i j ≤ a := fun i hi j hj => by
    rw [ThreeGraph.w, odd_in_out A hi (mem_compl.1 hj)]
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun i _ _ => hx.nonneg i
  have w3 : ∀ i ∈ Aᶜ, ∀ j ∈ Aᶜ, (odd A).w x i j = 0 := fun i hi j hj => by
    rw [ThreeGraph.w, odd_out_out A (mem_compl.1 hi) (mem_compl.1 hj), sum_empty]
  have key : ∀ (S T : Finset V) (c : ℝ), (∀ i ∈ S, ∀ j ∈ T, (odd A).w x i j ≤ c) →
      ∑ i ∈ S, ∑ j ∈ T, x i * x j * (odd A).w x i j ≤ (∑ i ∈ S, x i) * (∑ j ∈ T, x j) * c := by
    intro S T c h
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [Finset.sum_mul]
    exact sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (h i hi j hj) (mul_nonneg (hx.nonneg i) (hx.nonneg j))
  have k1 := key A A _ w1
  have k2 := key A Aᶜ _ w2
  have k3 := key Aᶜ A a fun i hi j hj => by
    rw [ThreeGraph.w, nbhd_comm]; exact w2 j hj i hi
  have k4 := key Aᶜ Aᶜ 0 fun i hi j hj => (w3 i hi j hj).le
  have e1 : ∀ i, ∑ j, x i * x j * (odd A).w x i j = ∑ j ∈ A, x i * x j * (odd A).w x i j
      + ∑ j ∈ Aᶜ, x i * x j * (odd A).w x i j := fun i => (Finset.sum_add_sum_compl A _).symm
  simp only [e1, sum_add_distrib]
  rw [hb] at k2 k3 k4
  linarith

/-- The distance to `odd A` for an independent set `A` of weight more than `2 / 3`. -/
theorem dist_large (hL : LargeFirst) (G : ThreeGraph V) (hG : G.Free) (hx : IsWeight x)
    (A : Finset V) (hA : ∀ e ∈ G.edges, ¬ e ⊆ A) (h1 : 2 / 3 < ∑ i ∈ A, x i)
    (h2 : ∑ i ∈ A, x i < 1) :
    distW G (odd A) x ≤ (1 / 6 + 2 * (1 - ∑ i ∈ A, x i) / (3 * (3 * ∑ i ∈ A, x i - 2)))
      * (3 * (∑ i ∈ A, x i) ^ 2 * (1 - ∑ i ∈ A, x i) - G.hinge x 0) := by
  obtain ⟨-, h3⟩ := hL V G x A hG hx hA h1
  have h3 := h3 h2
  have h4 := weight_odd_le hx A
  have h5 := hinge_zero_eq G hx
  set a := ∑ i ∈ A, x i
  set P : Finset V → ℝ := fun e => ∏ i ∈ e, x i with hP
  have P0 : ∀ e, 0 ≤ P e := fun e => prod_nonneg fun i _ => hx.nonneg i
  set W := ∑ e ∈ G.edges with (e ∩ A).card ≤ 1, P e with hW
  have s1 : ∑ e ∈ G.edges, P e = W + ∑ e ∈ G.edges ∩ (odd A).edges, P e := by
    rw [hW, ← Finset.sum_filter_add_sum_filter_not G.edges (fun e => (e ∩ A).card ≤ 1)]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [mem_filter, mem_inter, odd, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨he, h⟩
      have h3 := G.card_eq_three e he
      refine ⟨he, h3, ?_⟩
      have h6 : (e ∩ A).card ≤ 3 := h3 ▸ Finset.card_le_card inter_subset_left
      have h7 : (e ∩ A).card ≠ 3 := fun h7 => hA e he (by
        rw [← Finset.inter_eq_left]
        exact Finset.eq_of_subset_of_card_le inter_subset_left (by omega))
      omega
    · rintro ⟨he, -, h⟩
      exact ⟨he, by omega⟩
  have s2 : distW G (odd A) x ≤ W + (∑ e ∈ (odd A).edges, P e - ∑ e ∈ G.edges ∩ (odd A).edges, P e) := by
    have e1 : distW G (odd A) x = ∑ e ∈ G.edges \ (odd A).edges, P e
        + ∑ e ∈ (odd A).edges \ G.edges, P e := by
      unfold distW
      change ∑ e ∈ G.edges \ (odd A).edges ∪ (odd A).edges \ G.edges, P e = _
      rw [Finset.sum_union]
      exact Finset.disjoint_left.2 fun e h1 h2 => (mem_sdiff.1 h2).2 (mem_sdiff.1 h1).1
    have e2 : ∑ e ∈ G.edges \ (odd A).edges, P e
        = ∑ e ∈ G.edges, P e - ∑ e ∈ G.edges ∩ (odd A).edges, P e := by
      rw [← Finset.sdiff_inter_self_left, Finset.sum_sdiff_eq_sub inter_subset_left]
    have e3 : ∑ e ∈ (odd A).edges \ G.edges, P e
        = ∑ e ∈ (odd A).edges, P e - ∑ e ∈ G.edges ∩ (odd A).edges, P e := by
      rw [← Finset.sdiff_inter_self_right, Finset.sum_sdiff_eq_sub inter_subset_right]
    rw [e1, e2, e3, s1]; linarith
  have h6 : distW G (odd A) x ≤ 2 * W + (3 * a ^ 2 * (1 - a) - G.hinge x 0) / 6 := by linarith
  refine h6.trans ?_
  have h7 : (1 / 6 + 2 * (1 - a) / (3 * (3 * a - 2))) * (3 * a ^ 2 * (1 - a) - G.hinge x 0)
      = 2 * (2 * (1 - a) / (3 * a - 2) * ((3 * a ^ 2 * (1 - a) - G.hinge x 0) / 6))
        + (3 * a ^ 2 * (1 - a) - G.hinge x 0) / 6 := by
    have : 3 * a - 2 ≠ 0 := by linarith
    field_simp
    ring
  rw [h7]
  linarith

/-- What the steps give for a weighted free `3`-graph with the largest codegree weight `a`. -/
theorem cases (hD : Density) (hN : Nodes) (hL : LargeFirst) (hH : Hinge) (hT : Tight)
    (hS : Strict) (h : StrictAdmissible φ) (G : ThreeGraph V) (a : ℝ) (hG : G.Free)
    (hx : IsWeight x) (ha : G.MaxWeight x a) :
    (G.S x φ ≤ 8 / 9 * φ (1 / 2)) ∨
    (G.S x φ + φ (9 / 25) / (9 / 25) * (1 / 500) ≤ F φ (16 / 25)) ∨
    (G.S x φ ≤ 0) ∨
    (117 / 200 < a ∧ a < 1 ∧ 
      φ (1 - a) / (1 - a) * (3 * a ^ 2 * (1 - a) - G.hinge x 0) ≤ F φ a - G.S x φ ∧
      G.S x φ ≤ F φ a ∧ 0 ≤ 3 * a ^ 2 * (1 - a) - G.hinge x 0 ∧
      ∀ u v, u ≠ v → G.w x u v = a →
        (a ≤ 6883 / 10000 ∧
          distW G (odd (G.nbhd u v)) x ≤ 100 / 6 * (3 * a ^ 2 * (1 - a) - G.hinge x 0)) ∨
        (6883 / 10000 < a ∧ distW G (odd (G.nbhd u v)) x ≤
          (1 / 6 + 2 * (1 - a) / (3 * (3 * a - 2))) * (3 * a ^ 2 * (1 - a) - G.hinge x 0))) := by
  obtain ⟨hmax, u, v, huv, hw⟩ := ha
  have hS0 := hD V G x hG hx
  have hS1 := hinge_zero_nonneg G hx
  rcases le_total a (1 / 2) with h1 | h1
  · left
    have h2 := S_le_mul (φ := φ) G hx (K := 2 * φ (1 / 2)) fun i j hij => by
      have := superlinear h (w_nonneg G hx i j) ((hmax i j hij).trans h1) (by norm_num)
      linarith
    have := pos h (t := 1 / 2) (by norm_num) (by norm_num)
    nlinarith
  rcases le_or_gt a (117 / 200) with h2 | h2
  · right; left
    obtain ⟨h3, h4⟩ := hS V G x a hG hx ⟨hmax, u, v, huv, hw⟩ h1 h2
    have h5 := (hN V G x (16 / 25) hx (by norm_num) (by norm_num)
      (fun i j hij => (hmax i j hij).trans (by linarith))
      (by norm_num at h3 ⊢; linarith) (by norm_num at h4 ⊢; linarith) φ (admissible h)).2
    have h6 := pos h (t := 9 / 25) (by norm_num) (by norm_num)
    have h7 : (1 - 16 / 25 : ℝ) = 9 / 25 := by norm_num
    rw [h7] at h5
    have h8 : φ (9 / 25) / (9 / 25) * (1 / 500)
        ≤ φ (9 / 25) / (9 / 25) * (3 * (16 / 25) ^ 2 * (9 / 25) - G.hinge x 0) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have ha1 : a ≤ 1 := hw ▸ w_le_one G hx u v
  have hind : ∀ e ∈ G.edges, ¬ e ⊆ G.nbhd u v := hG u v huv
  have hd0 : (13 + 2 * √2) / 23 ≤ 6883 / 10000 := by
    have : √2 ≤ 14142136 / 10000000 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have h2a : 6883 / 10000 < a → (∀ u v, u ≠ v → G.w x u v = a → G.hinge x 0 ≤ 3 * a ^ 2 * (1 - a)) := by
    intro h3 u v huv hw
    have := (hL V G x (G.nbhd u v) hG hx (hG u v huv) (by
      change 2 / 3 < G.w x u v; rw [hw]; linarith)).1
    change G.hinge x 0 ≤ 3 * (G.w x u v) ^ 2 * (1 - G.w x u v) at this
    rwa [hw] at this
  rcases ha1.eq_or_lt with rfl | ha2
  · right; right; left
    have h3 := h2a (by norm_num) u v huv hw
    have h4 := S_le_mul (φ := φ) G hx (K := φ 1) fun i j hij => by
      have := superlinear h (w_nonneg G hx i j) (w_le_one G hx i j) le_rfl
      linarith
    have h5 : G.hinge x 0 = 0 := le_antisymm (by linarith) hS1
    rw [h5] at h4; linarith
  right; right; right
  have hnodes : G.hinge x 0 ≤ 3 * a ^ 2 * (1 - a) ∧
      G.hinge x (1 - a) ≤ 2 * a * (1 - a) * (a - (1 - a)) := by
    rcases le_or_gt a (6883 / 10000) with h3 | h3
    · obtain ⟨h4, h5⟩ := hT V G x a hG hx ⟨hmax, u, v, huv, hw⟩ h2.le h3
      have h6 := h5 u v huv hw
      have : 0 ≤ distW G (odd (G.nbhd u v)) x :=
        sum_nonneg fun e _ => prod_nonneg fun i _ => hx.nonneg i
      exact ⟨by linarith, h4⟩
    · exact ⟨h2a h3 u v huv hw, hH V G x a hG hx ⟨hmax, u, v, huv, hw⟩ (by linarith)⟩
  obtain ⟨h3, h4⟩ := hN V G x a hx h1 ha2 hmax hnodes.1 hnodes.2 φ (admissible h)
  refine ⟨h2, ha2, h4, h3, by linarith [hnodes.1], fun u v huv hw => ?_⟩
  rcases le_or_gt a (6883 / 10000) with h5 | h5
  · left
    have := (hT V G x a hG hx ⟨hmax, u, v, huv, hw⟩ h2.le h5).2 u v huv hw
    exact ⟨h5, by linarith⟩
  · right
    have hw' : ∑ i ∈ G.nbhd u v, x i = a := hw
    have := dist_large hL G hG hx (G.nbhd u v) (hG u v huv) (by rw [hw']; linarith)
      (by rw [hw']; exact ha2)
    rw [hw'] at this
    exact ⟨h5, this⟩

/-- Theorem 4.1. -/
theorem stability (hD : Density) (hN : Nodes) (hL : LargeFirst) (hH : Hinge) (hT : Tight)
    (hS : Strict) : Stability := by
  intro φ h
  have hM := M_pos h
  have p1 := pos h one_pos le_rfl
  have g1 : 8 / 9 * φ (1 / 2) < M φ := by
    refine lt_of_lt_of_le ?_ (F_le_M h (a := 2 / 3) (by norm_num) (by norm_num))
    have h1 := h.convex.2 (by norm_num : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
      (by norm_num : (2 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    norm_num [smul_eq_mul] at h1
    unfold F
    norm_num
    linarith
  have p2 := pos h (t := 9 / 25) (by norm_num) (by norm_num)
  have g2 := F_le_M h (a := 16 / 25) (by norm_num) (by norm_num)
  set θ := φ (9 / 25) / (9 / 25) * (1 / 500) with hθ
  have hθ0 : 0 < θ := by positivity
  set c := M φ / (6 * φ 1) with hc
  have hc0 : 0 < c := by positivity
  set c' := min c (1 / 2) with hc'
  have hc'0 : 0 < c' := lt_min hc0 (by norm_num)
  have pc := pos h hc'0 ((min_le_right _ _).trans (by norm_num))
  set C := 100 * (c' / φ c') with hC
  set ε₀ := min (M φ / 2) (min ((M φ - 8 / 9 * φ (1 / 2)) / 2) (θ / 2)) with hε
  have e1 : ε₀ ≤ M φ / 2 := min_le_left _ _
  have e2 : ε₀ ≤ (M φ - 8 / 9 * φ (1 / 2)) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε₀ ≤ θ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have g3 : 0 < M φ - 8 / 9 * φ (1 / 2) := by linarith
  refine ⟨ε₀, by positivity, c, hc0, C, by positivity, ?_⟩
  intro V _ _ G x a ε _ hG hx ha hε0 hε1 hSM
  rcases cases hD hN hL hH hT hS h G a hG hx ha with h1 | h1 | h1 | ⟨h1, h2, h3, h4, h5, h6⟩
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  have hac : a ≤ 1 - c := by
    have h7 := F_le h (by linarith) h2.le
    have h8 : M φ / 2 ≤ 3 * (1 - a) * φ 1 := by linarith
    have : c ≤ 1 - a := by rw [hc, div_le_iff₀ (by positivity)]; linarith
    linarith
  refine ⟨h1, hac, by linarith, fun u v huv hw => ?_⟩
  -- the loss in `S_(0)`
  set D := 3 * a ^ 2 * (1 - a) - G.hinge x 0 with hDdef
  have hb0 : 0 < 1 - a := by linarith
  have hb1 : c' ≤ 1 - a := (min_le_left _ _).trans (by linarith)
  have h7 : D ≤ c' / φ c' * ε := by
    have h8 := superlinear h hc'0.le hb1 (by linarith)
    have h9 : φ c' / c' ≤ φ (1 - a) / (1 - a) := by
      rw [div_le_div_iff₀ hc'0 hb0]; exact h8
    have h10 : φ c' / c' * D ≤ ε :=
      (mul_le_mul_of_nonneg_right h9 h5).trans (h3.trans (by linarith [F_le_M h (a := a) (by linarith) h2.le]))
    calc D = c' / φ c' * (φ c' / c' * D) := by field_simp
      _ ≤ c' / φ c' * ε := mul_le_mul_of_nonneg_left h10 (by positivity)
  have h11 : distW G (odd (G.nbhd u v)) x ≤ 100 * D := by
    rcases h6 u v huv hw with ⟨-, h8⟩ | ⟨h9, h8⟩
    · linarith
    · refine h8.trans (mul_le_mul_of_nonneg_right ?_ h5)
      have : 2 * (1 - a) / (3 * (3 * a - 2)) ≤ 50 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith
  calc _ ≤ 100 * D := h11
    _ ≤ 100 * (c' / φ c' * ε) := by linarith
    _ = C * ε := by rw [hC]; ring

end Three.Exact
