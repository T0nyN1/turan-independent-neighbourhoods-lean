import Three.Conv.Basic

/-!
# Proposition 2.7: the second inequality for large codegrees

Notation: `A = N(u, v)` with `w u v = a`, `b = 1 - a`, `e i j = max (w i j - b) 0`, `T j = Σ_t x_t e j t`.  A vertex `j` is light if
`T j ≤ a (a - b)`.  Every pair `j, k` outside `A` is divided between `j` and `k`: equally if both or none of them are light, and
otherwise the light one gets all.
-/

namespace Three.Conv

open Finset Three.Exact

variable {V : Type*} [Fintype V] [DecidableEq V] {G : ThreeGraph V} {x : V → ℝ} {a : ℝ}

/-- `e i j = max (w i j - b) 0` -/
noncomputable def ex (G : ThreeGraph V) (x : V → ℝ) (a : ℝ) (i j : V) : ℝ := max (G.w x i j - (1 - a)) 0

theorem ex_nonneg (i j : V) : 0 ≤ ex G x a i j := le_max_right _ _

theorem ex_comm (i j : V) : ex G x a i j = ex G x a j i := by unfold ex; rw [w_comm]

theorem ex_self (ha1 : a ≤ 1) (i : V) : ex G x a i i = 0 := by
  unfold ex; rw [w_self]; exact max_eq_right (by linarith)

theorem ex_le (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1) (hw : ∀ i j, i ≠ j → G.w x i j ≤ a) (i j : V) : ex G x a i j ≤ a - (1 - a) := by
  by_cases h : i = j
  · subst h; rw [ex_self ha1]; linarith
  · exact max_le (by linarith [hw i j h]) (by linarith)

/-- Lemma 2.6: if `j ∈ N(i, k)` and `T j > a (a - b)`, then `w i k` is small. -/
theorem comfort (hG : G.Free) (hx : IsWeight x) (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1) (hw : ∀ i j, i ≠ j → G.w x i j ≤ a)
    (hq : 0 ≤ 23 * a ^ 2 - 26 * a + 7) (h3 : 3 / 5 ≤ a) {i j k : V} (hj : j ∈ G.nbhd i k)
    (hT : a * (a - (1 - a)) < ∑ t, x t * ex G x a j t) : G.w x i k ≤ a - (1 - a) / 2 := by
  have hik : i ≠ k := ((mem_nbhd G).1 hj).ne.1
  have hza := hw i k hik
  have h1 : ∑ t ∈ G.nbhd i k, x t * ex G x a j t ≤ G.w x i k * (a - G.w x i k) := by
    change _ ≤ (∑ t ∈ G.nbhd i k, x t) * (a - G.w x i k)
    rw [sum_mul]
    refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (hx.nonneg t)
    exact max_le (by linarith [disjoint hG hx hj ht]) (sub_nonneg.2 hza)
  have h2 : ∑ t ∈ (G.nbhd i k)ᶜ, x t * ex G x a j t ≤ (1 - G.w x i k) * (a - (1 - a)) := by
    have e1 : ∑ t ∈ (G.nbhd i k)ᶜ, x t = 1 - G.w x i k := by
      have := sum_add_sum_compl (G.nbhd i k) x
      rw [hx.sum_one] at this
      unfold ThreeGraph.w; linarith
    rw [← e1, sum_mul]
    exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (ex_le ha ha1 hw j t) (hx.nonneg t)
  rw [← sum_add_sum_compl (G.nbhd i k)] at hT
  set z := G.w x i k
  by_contra hz
  push Not at hz
  nlinarith [mul_pos (sub_pos.2 hz) (show (0 : ℝ) < z + (a - (1 - a) / 2) - (1 - a) by linarith)]

/-- Proposition 2.7, for every `a ≥ 3 / 5` with `23 a² - 26 a + 7 ≥ 0`. -/
theorem hinge_bound_large (hG : G.Free) (hx : IsWeight x) (hm : G.MaxWeight x a)
    (hq : 0 ≤ 23 * a ^ 2 - 26 * a + 7) (h3 : 3 / 5 ≤ a) :
    (G.S x fun t => max (t - (1 - a)) 0) ≤ 2 * a * (1 - a) * (a - (1 - a)) := by
  classical
  obtain ⟨hw, u, v, huv, hA⟩ := hm
  have ha : 1 / 2 ≤ a := by linarith
  have ha1 : a ≤ 1 := hA ▸ w_le_one hx u v
  set A := G.nbhd u v with hA_def
  have hxA : ∑ i ∈ A, x i = a := hA
  have hxB : ∑ i ∈ Aᶜ, x i = 1 - a := by
    have := sum_add_sum_compl A x
    rw [hx.sum_one] at this
    linarith
  let e := ex G x a
  have hAA : ∀ s ∈ A, ∀ t ∈ A, e s t = 0 := fun s hs t ht => by
    have := disjoint hG hx hs ht
    exact max_eq_right (by rw [hA] at this; linarith)
  let T : V → ℝ := fun j => ∑ t, x t * e j t
  let L : V → Prop := fun j => T j ≤ a * (a - (1 - a))
  -- the share of `j` in the pair `j, k`
  let σ : V → V → ℝ := fun j k => if L j then (if L k then 1 else 2) else (if L k then 0 else 1)
  have hσ : ∀ j k, σ j k + σ k j = 2 := fun j k => by
    simp only [σ]; split_ifs <;> norm_num
  have hS : (G.S x fun t => max (t - (1 - a)) 0) = ∑ i, ∑ j, x i * x j * e i j :=
    S_eq (max_eq_right (by linarith))
  -- the sum over the pairs outside `A`
  have hBB : ∑ j ∈ Aᶜ, ∑ k ∈ Aᶜ, x j * x k * e j k = ∑ j ∈ Aᶜ, ∑ k ∈ Aᶜ, σ j k * (x j * x k * e j k) := by
    have h1 : ∑ j ∈ Aᶜ, ∑ k ∈ Aᶜ, σ j k * (x j * x k * e j k) = ∑ j ∈ Aᶜ, ∑ k ∈ Aᶜ, σ k j * (x j * x k * e j k) := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      rw [show e k j = e j k from ex_comm k j]; ring
    have h2 : ∑ j ∈ Aᶜ, ∑ k ∈ Aᶜ, σ j k * (x j * x k * e j k) + ∑ j ∈ Aᶜ, ∑ k ∈ Aᶜ, σ k j * (x j * x k * e j k)
        = 2 * ∑ j ∈ Aᶜ, ∑ k ∈ Aᶜ, x j * x k * e j k := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [← add_mul, hσ]
    linarith
  have hsplit : ∑ i, ∑ j, x i * x j * e i j
      = ∑ j ∈ Aᶜ, x j * (2 * ∑ s ∈ A, x s * e j s + ∑ k ∈ Aᶜ, σ j k * (x k * e j k)) := by
    have h0 : ∀ i, ∑ j, x i * x j * e i j = ∑ j ∈ A, x i * x j * e i j + ∑ j ∈ Aᶜ, x i * x j * e i j :=
      fun i => (sum_add_sum_compl A _).symm
    rw [← sum_add_sum_compl A]
    simp only [h0, sum_add_distrib]
    rw [hBB]
    have h1 : ∑ i ∈ A, ∑ j ∈ A, x i * x j * e i j = 0 :=
      sum_eq_zero fun i hi => sum_eq_zero fun j hj => by rw [hAA i hi j hj, mul_zero]
    have h2 : ∑ i ∈ A, ∑ j ∈ Aᶜ, x i * x j * e i j = ∑ i ∈ Aᶜ, ∑ j ∈ A, x i * x j * e i j := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      rw [show e k j = e j k from ex_comm k j]; ring
    rw [h1, h2, zero_add, ← add_assoc, ← two_mul, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [mul_add, mul_sum]
    congr 1
    · exact sum_congr rfl fun k _ => by ring
    · exact sum_congr rfl fun k _ => by ring
  -- the share of one vertex
  have hshare : ∀ j ∈ Aᶜ, 2 * ∑ s ∈ A, x s * e j s + ∑ k ∈ Aᶜ, σ j k * (x k * e j k) ≤ 2 * a * (a - (1 - a)) := by
    intro j _
    have he0 : ∀ k, 0 ≤ x k * e j k := fun k => mul_nonneg (hx.nonneg k) (ex_nonneg j k)
    by_cases hj : L j
    · have h1 : ∑ k ∈ Aᶜ, σ j k * (x k * e j k) ≤ 2 * ∑ k ∈ Aᶜ, x k * e j k := by
        rw [mul_sum]
        refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (he0 k)
        simp only [σ, ite_eq_left hj]; split_ifs <;> norm_num
      have h2 : ∑ s ∈ A, x s * e j s + ∑ k ∈ Aᶜ, x k * e j k = T j := sum_add_sum_compl A _
      have h3 : T j ≤ a * (a - (1 - a)) := hj
      linarith
    · -- the vertices outside `A` that are not light
      let K := Aᶜ.filter fun k => ¬ L k
      have h1 : ∑ k ∈ Aᶜ, σ j k * (x k * e j k) = ∑ k ∈ K, x k * e j k := by
        rw [sum_filter]
        refine sum_congr rfl fun k _ => ?_
        simp only [σ, ite_eq_right hj]; split_ifs <;> simp
      have h2 : ∀ k ∈ K, x k * e j k ≤ ∑ s ∈ A, x s * (if s ∈ G.nbhd j k then x k else 0) := by
        intro k _
        have h4 : e j k ≤ ∑ s ∈ A, if s ∈ G.nbhd j k then x s else 0 := by
          refine max_le ?_ (sum_nonneg fun s _ => by split_ifs; exacts [hx.nonneg s, le_rfl])
          have h5 : G.w x j k = ∑ s, if s ∈ G.nbhd j k then x s else 0 := by
            rw [← sum_filter, filter_mem_eq_inter, univ_inter]; rfl
          have h6 : ∑ s ∈ Aᶜ, (if s ∈ G.nbhd j k then x s else 0) ≤ 1 - a := by
            rw [← hxB]
            exact sum_le_sum fun s _ => by split_ifs; exacts [le_rfl, hx.nonneg s]
          rw [h5, ← sum_add_sum_compl A]
          linarith
        refine (mul_le_mul_of_nonneg_left h4 (hx.nonneg k)).trans (le_of_eq ?_)
        rw [mul_sum]
        exact sum_congr rfl fun s _ => by split_ifs <;> ring
      have h7 : ∑ k ∈ K, x k * e j k ≤ ∑ s ∈ A, x s * (2 * ((a - (1 - a)) - e j s)) := by
        refine (sum_le_sum h2).trans ?_
        rw [sum_comm]
        refine sum_le_sum fun s _ => ?_
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (hx.nonneg s)
        have h8 : e j s ≤ a - (1 - a) := ex_le ha ha1 hw j s
        by_cases hs : ∃ k ∈ K, s ∈ G.nbhd j k
        · obtain ⟨k, hk, hsk⟩ := hs
          have h9 : k ∈ G.nbhd j s := (mem_nbhd G).2 ((mem_nbhd G).1 hsk).swap23
          have h10 : G.w x j s ≤ a - (1 - a) / 2 := comfort hG hx ha ha1 hw hq h3 h9 (not_le.1 (mem_filter.1 hk).2)
          have h11 : e j s ≤ a - (1 - a) / 2 - (1 - a) := max_le (by linarith) (by linarith)
          have h12 : ∑ k ∈ K, (if s ∈ G.nbhd j k then x k else 0) ≤ 1 - a := by
            rw [← hxB]
            refine (sum_le_sum fun k _ => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => hx.nonneg k)
            split_ifs; exacts [le_rfl, hx.nonneg k]
          linarith
        · push Not at hs
          rw [sum_eq_zero fun k hk => ite_eq_right (hs k hk)]
          linarith
      rw [h1]
      have h13 : ∑ s ∈ A, x s * (2 * ((a - (1 - a)) - e j s)) = 2 * a * (a - (1 - a)) - 2 * ∑ s ∈ A, x s * e j s := by
        have : 2 * a * (a - (1 - a)) = ∑ s ∈ A, x s * (2 * (a - (1 - a))) := by rw [← sum_mul, hxA]; ring
        rw [this, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun s _ => by ring
      linarith
  rw [hS, hsplit]
  calc _ ≤ ∑ j ∈ Aᶜ, x j * (2 * a * (a - (1 - a))) :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hshare j hj) (hx.nonneg j)
    _ = 2 * a * (1 - a) * (a - (1 - a)) := by rw [← sum_mul, hxB]; ring

/-- Proposition 2.7. -/
theorem hinge : Hinge := by
  intro V _ _ G x a hG hx hm ha
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 := Real.sqrt_nonneg 2
  refine hinge_bound_large hG hx hm ?_ (by nlinarith)
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 ha), mul_nonneg (sub_nonneg.2 ha) h0]

/-- Proposition 2.7; the certificate is not needed. -/
theorem hinge_of (_ : Tight) : Hinge := hinge

end Three.Conv
