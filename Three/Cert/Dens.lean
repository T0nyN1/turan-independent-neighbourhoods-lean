import Three.Cert.Object

/-!
# The certificates for the density

`density_le`: the check of a box for the density, with the additional term for the triples that lie in exactly one of `G` and `O(A, B)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Three.Cert
open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : ThreeGraph V} {x : V → ℝ} {A : Finset V} {a : ℝ}

/-- `1` if exactly one of `ijk ∈ G` and "two of `i, j, k` lie in `A`" holds (for distinct `i, j, k`), otherwise `0`. -/
noncomputable def bad (G : ThreeGraph V) (A : Finset V) (i j k : V) : ℝ :=
  if kap A i + kap A j + kap A k = 1 then 1 - ind G i j k else ind G i j k

theorem bad_nonneg (hG : G.Free) (A : Finset V) (i j k : V) : 0 ≤ bad G A i j k := by
  have h : (ind G i j k : ℝ) ≤ 1 := by exact_mod_cast (ind_good hG).le_one i j k
  unfold bad; split_ifs
  · linarith
  · exact Nat.cast_nonneg _

theorem card_inter {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (A : Finset V) :
    (({i, j, k} : Finset V) ∩ A).card + (kap A i + kap A j + kap A k) = 3 := by
  have h : (({i, j, k} : Finset V) ∩ A).card = ∑ v ∈ ({i, j, k} : Finset V), (1 - kap A v) := by
    rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold kap; split_ifs <;> simp
  rw [h, Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]), Finset.sum_singleton]
  have := kap_le A i; have := kap_le A j; have := kap_le A k; omega

/-- A triple of distinct vertices that lies in exactly one of `G` and `O(A, B)` is bad. -/
theorem bad_eq_one {i j k : V} (h : ({i, j, k} : Finset V) ∈ symmDiff G.edges (odd A).edges) : bad G A i j k = 1 := by
  have h3 : ({i, j, k} : Finset V).card = 3 := by
    rcases Finset.mem_symmDiff.1 h with h | h
    · exact G.card_eq_three _ h.1
    · exact (odd A).card_eq_three _ h.1
  obtain ⟨hij, hik, hjk⟩ : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · rw [Finset.insert_eq_of_mem (by simp)] at h3; have := Finset.card_le_two (a := i) (b := k); omega
    · rw [Finset.insert_eq_of_mem (by simp)] at h3; have := Finset.card_le_two (a := j) (b := i); omega
    · rw [Finset.insert_comm, Finset.insert_eq_of_mem (by simp)] at h3; have := Finset.card_le_two (a := i) (b := j); omega
  have hc := card_inter hij hik hjk A
  have ho : ({i, j, k} : Finset V) ∈ (odd A).edges ↔ (({i, j, k} : Finset V) ∩ A).card = 2 := by
    simp only [odd, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, h3]
  rcases Finset.mem_symmDiff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ho] at h2
    unfold bad; rw [ite_eq_right (by omega), ind_eq_one.2 h1]; simp
  · rw [ho] at h1
    have : ind G i j k = 0 := by unfold ind; rw [ite_eq_right h2]
    unfold bad; rw [ite_eq_left (by omega), this]; simp

/-- Every bad triple is counted six times. -/
theorem six_dist_le (S : Setup G x A a) : 6 * distW G (odd A) x ≤ ∑ i, ∑ j, ∑ k, x i * x j * x k * bad G A i j k := by
  have hx := S.weight.nonneg
  set D := symmDiff G.edges (odd A).edges with hD
  have h1 : ∑ i, ∑ j, ∑ k, x i * x j * x k * bad G A i j k =
      ∑ t : V × V × V, x t.1 * x t.2.1 * x t.2.2 * bad G A t.1 t.2.1 t.2.2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => by rw [Fintype.sum_prod_type]
  rw [h1]
  have h2 : ∑ t ∈ univ.filter (fun t : V × V × V => ({t.1, t.2.1, t.2.2} : Finset V) ∈ D), x t.1 * x t.2.1 * x t.2.2 ≤
      ∑ t : V × V × V, x t.1 * x t.2.1 * x t.2.2 * bad G A t.1 t.2.1 t.2.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs with h
    · rw [bad_eq_one h, mul_one]
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hx _) (hx _)) (hx _)) (bad_nonneg S.free _ _ _ _)
  refine le_trans ?_ h2
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : V × V × V => ({t.1, t.2.1, t.2.2} : Finset V)) (t := D)
    fun t ht => (Finset.mem_filter.1 ht).2]
  unfold distW
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  have h3 : e.card = 3 := by
    rcases Finset.mem_symmDiff.1 he with h | h
    · exact G.card_eq_three _ h.1
    · exact (odd A).card_eq_three _ h.1
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.1 h3
  have hsub : ({(u, v, w), (u, w, v), (v, u, w), (v, w, u), (w, u, v), (w, v, u)} : Finset (V × V × V)) ⊆
      (univ.filter fun t : V × V × V => ({t.1, t.2.1, t.2.2} : Finset V) ∈ D).filter
        fun t => ({t.1, t.2.1, t.2.2} : Finset V) = {u, v, w} := by
    intro t ht
    have : ({t.1, t.2.1, t.2.2} : Finset V) = {u, v, w} := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> ext y <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto
    rw [Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, by rw [this]; exact he⟩, this⟩
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => mul_nonneg (mul_nonneg (hx _) (hx _)) (hx _))
  rw [Finset.prod_insert (by simp [huv, huw]), Finset.prod_insert (by simp [hvw]), Finset.prod_singleton]
  have n : ∀ {p q : V}, p ≠ q → q ≠ p := fun h => h.symm
  rw [Finset.sum_insert (by simp [huv, huw, hvw]), Finset.sum_insert (by simp [huv, huw, hvw, n huv, n huw, n hvw]),
    Finset.sum_insert (by simp [huv, huw, hvw, n huv, n huw, n hvw]), Finset.sum_insert (by simp [huv, huw, hvw, n huv, n huw, n hvw]),
    Finset.sum_insert (by simp [huv, huw, hvw, n huv, n huw, n hvw]), Finset.sum_singleton]
  ring

theorem E_three (hx : IsWeight x) (f : V → V → V → ℝ) : E x (fun i j k _ _ => f i j k) = ∑ i, ∑ j, ∑ k, x i * x j * x k * f i j k := by
  unfold E
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have : ∀ l p, x i * x j * x k * x l * x p * f i j k = x i * x j * x k * f i j k * x l * x p := fun l p => by ring
  simp only [this, ← Finset.mul_sum, hx.sum_one, mul_one]

theorem hinge_zero (S : Setup G x A a) : G.hinge x 0 = ∑ i, ∑ j, ∑ k, x i * x j * x k * ind G i j k := by
  unfold ThreeGraph.hinge ThreeGraph.S
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : ∑ k, x i * x j * x k * ind G i j k = x i * x j * G.w x i j := by
    rw [w_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [this]
  beta_reduce
  rw [sub_zero, max_eq_left (S.w_nonneg i j)]
  split_ifs with h
  · subst h; rw [w_diag, mul_zero]
  · rfl

theorem gL_ev {P Q : ℝ} (h : P + Q = 1) (pen : ℕ) (c : ℕ) {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (l : ℕ) (hl : l < 4) :
    ev P Q (gL pen (4 * (a + (2 * b + 4 * c)) + l)) =
      if l = 0 then (if a + b + c = 1 then (pen : ℝ) else 0) else if l = 1 then (if a + b + c = 1 then 2 ^ 58 - (pen : ℝ) else 2 ^ 58 + pen)
      else 0 := by
  have e : gL pen (4 * (a + (2 * b + 4 * c)) + l) = fun k => one k * nthZ (nth [[0, ((288230376151711744 + pen : ℕ) : ℤ)],
      [(pen : ℤ), 288230376151711744 - (pen : ℤ)]] (cond (Nat.beq ((4 * (a + (2 * b + 4 * c)) + l) / 4 % 2 +
        ((4 * (a + (2 * b + 4 * c)) + l) / 8 % 2 + (4 * (a + (2 * b + 4 * c)) + l) / 16)) 1) 1 0)) ((4 * (a + (2 * b + 4 * c)) + l) % 4) := rfl
  rw [e, ev_mul_one h, show (4 * (a + (2 * b + 4 * c)) + l) / 4 % 2 + ((4 * (a + (2 * b + 4 * c)) + l) / 8 % 2 +
    (4 * (a + (2 * b + 4 * c)) + l) / 16) = a + b + c by omega, show (4 * (a + (2 * b + 4 * c)) + l) % 4 = l by omega, Bool.cond_eq_ite]
  simp only [Nat.beq_eq]
  have n0 : ∀ a b : List ℤ, nth [a, b] 0 = a := fun _ _ => rfl
  have n1 : ∀ a b : List ℤ, nth [a, b] 1 = b := fun _ _ => rfl
  have m0 : ∀ a b : ℤ, nthZ [a, b] 0 = a := fun _ _ => rfl
  have m1 : ∀ a b : ℤ, nthZ [a, b] 1 = b := fun _ _ => rfl
  have m2 : ∀ a b : ℤ, nthZ [a, b] 2 = 0 := fun _ _ => rfl
  have m3 : ∀ a b : ℤ, nthZ [a, b] 3 = 0 := fun _ _ => rfl
  interval_cases l <;> split_ifs <;> simp_all <;> norm_num

/-- The certificates for `S_(0)`. -/
theorem density_le {B : Box} (hB : check B cls = true) {pen : ℕ} (hg : B.g = gL pen) (S : Setup G x A a)
    (hlt : B.lo < B.hi) (h1 : (B.lo : ℝ) / 8192 ≤ a) (h2 : a ≤ (B.hi : ℝ) / 8192) {T : ℝ}
    (hT : ∀ P Q : ℝ, 0 ≤ P → 0 ≤ Q → P + Q = 1 → 8192 * a = B.lo * P + B.hi * Q → bin a P Q B.cs ≤ 120 * 2 ^ 58 * T) :
    G.hinge x 0 + pen / 2 ^ 58 * (6 * distW G (odd A) x) ≤ T := by
  obtain ⟨P, Q, hP, hQ, hPQ, ha⟩ := exists_PQ hlt h1 h2
  have b2 : 120 * E x (fun i j k l p => ev P Q (FO B.g (iO (kap A) (ind G) i j k l p))) ≤ 120 * 2 ^ 58 * T :=
    le_trans (box_bound hB S.free S.weight S.indep hP hQ hPQ ha S.sum_A S.le) (hT P Q hP hQ hPQ ha)
  have e : ∀ i j k l p, ev P Q (FO B.g (iO (kap A) (ind G) i j k l p)) = 2 ^ 58 * ind G i j k + pen * bad G A i j k := by
    intro i j k l p
    have := gL_ev hPQ pen (kap A k) (kap_le A i) (kap_le A j) 0 (by norm_num)
    rw [Nat.add_zero] at this
    rw [ev_FO P Q _ (kap_le A) (ind_good S.free).le_one, hg, this, gL_ev hPQ pen (kap A k) (kap_le A i) (kap_le A j) 1 (by norm_num),
      gL_ev hPQ pen (kap A k) (kap_le A i) (kap_le A j) 2 (by norm_num), gL_ev hPQ pen (kap A k) (kap_le A i) (kap_le A j) 3 (by norm_num)]
    unfold bad
    by_cases hs : kap A i + kap A j + kap A k = 1
    · simp only [hs, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]; ring
    · simp only [hs, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]; ring
  simp only [e] at b2
  rw [E_three S.weight fun i j k => 2 ^ 58 * ind G i j k + pen * bad G A i j k] at b2
  have e2 : ∑ i, ∑ j, ∑ k, x i * x j * x k * (2 ^ 58 * ind G i j k + pen * bad G A i j k) =
      2 ^ 58 * G.hinge x 0 + pen * ∑ i, ∑ j, ∑ k, x i * x j * x k * bad G A i j k := by
    rw [hinge_zero S]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [e2] at b2
  have b3 := mul_le_mul_of_nonneg_left (six_dist_le S) (Nat.cast_nonneg (α := ℝ) pen)
  have b4 : (2 : ℝ) ^ 58 * (G.hinge x 0 + pen / 2 ^ 58 * (6 * distW G (odd A) x)) ≤ 2 ^ 58 * T := by
    have : (2 : ℝ) ^ 58 * (G.hinge x 0 + pen / 2 ^ 58 * (6 * distW G (odd A) x)) =
      2 ^ 58 * G.hinge x 0 + pen * (6 * distW G (odd A) x) := by field_simp
    rw [this]; linarith
  exact le_of_mul_le_mul_left b4 (by norm_num)

end Three.Cert
