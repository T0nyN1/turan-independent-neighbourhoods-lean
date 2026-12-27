import Powers.LowCore
import Powers.Stable.Glue

/-!
# The bound for `1 ≤ p ≤ 8/5` and `1/2 ≤ a ≤ 0.722`

The proof is by hand apart from two polynomial inequalities (`Powers/LowPoly.lean`).
1. If a triple `S` with two vertices in `B` has `κ x(S) + y(S) ≥ b`, then the vertices of `N(S) ∩ A` have small degree, so equal contributions
   give a smaller value than `F_p(a)`, unless `x(S) ≤ C e`.
2. So `s ^ p` is at most `b ^ p` plus a multiple of `x` for these triples, and the edge identities give `F_p(a)`, except for the triples with one
   vertex in `B`.
3. For these the best triple `S` is taken; the triples inside `N(S)` lose more than all of them gain.
-/

namespace Powers.Low

open Finset Powers.Hinges

variable {n : ℕ}

/-- The sum of the powers as a sum over ordered triples. -/
theorem sum_pow (G : KGraph 4 (Fin n)) {p : ℝ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    6 * G.S p / (n : ℝ) ^ (3 + p) * (n : ℝ) ^ 3 = ∑ x, ∑ y, ∑ z, (((G.nbhd {x, y, z}).card : ℝ) / n) ^ p := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sum_triples (fun T => (((G.nbhd T).card : ℝ) / n) ^ p) fun T hT => by
    rw [insert_nbhd_empty G hT, card_empty, Nat.cast_zero, zero_div, Real.zero_rpow (by linarith)]]
  have e : ∑ T ∈ (univ : Finset (Fin n)).powersetCard 3, (((G.nbhd T).card : ℝ) / n) ^ p = G.S p / (n : ℝ) ^ p := by
    unfold KGraph.S
    rw [sum_div]
    exact sum_congr rfl fun T _ => Real.div_rpow (Nat.cast_nonneg _) hnR.le _
  rw [e, Real.rpow_add hnR, show (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ 3 by exact_mod_cast Real.rpow_natCast (n : ℝ) 3]
  have : (n : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hnR p).ne'
  field_simp

/-- Equal contributions, as a bound for a sum over the vertices of `X`. -/
theorem equal_le (G : KGraph 4 (Fin n)) {p e : ℝ} (hp : 1 ≤ p) (X : Finset (Fin n)) (he : |equalErr G p X| ≤ e * (n : ℝ) ^ 3) :
    (3 + p) * ((X.card : ℝ) / n) * ∑ x, ∑ y, ∑ z, (((G.nbhd {x, y, z}).card : ℝ) / n) ^ p ≤
      ∑ w ∈ X, (3 * ∑ y, ∑ z, (((G.nbhd {w, y, z}).card : ℝ) / n) ^ p +
        p / n * ∑ x, ∑ y, ∑ z, (if w ∈ G.nbhd {x, y, z} then (((G.nbhd {x, y, z}).card : ℝ) / n) ^ (p - 1) else 0)) + 6 * (e * (n : ℝ) ^ 3) := by
  obtain ⟨s, hs⟩ : ∃ s : Finset (Fin n) → ℝ, s = fun T => ((G.nbhd T).card : ℝ) / n := ⟨_, rfl⟩
  have hs' : ∀ T, ((G.nbhd T).card : ℝ) / n = s T := fun T => by rw [hs]
  have s0 : ∀ T, 0 ≤ s T := fun T => by rw [hs]; positivity
  have h1 := sum_triples (fun T => ((T ∩ X).card : ℝ) * s T ^ p + p * s T ^ (p - 1) * (((G.nbhd T ∩ X).card : ℝ) / n) -
    (3 + p) * ((X.card : ℝ) / n) * s T ^ p) fun T hT => by
      have : s T = 0 := by rw [hs]; dsimp only; rw [insert_nbhd_empty G hT, card_empty, Nat.cast_zero, zero_div]
      rw [this, insert_nbhd_empty G hT, Real.zero_rpow (by linarith)]
      simp
  have h2 : ∑ T ∈ (univ : Finset (Fin n)).powersetCard 3, (((T ∩ X).card : ℝ) * s T ^ p + p * s T ^ (p - 1) * (((G.nbhd T ∩ X).card : ℝ) / n) -
    (3 + p) * ((X.card : ℝ) / n) * s T ^ p) = equalErr G p X := by simp only [hs, equalErr]
  rw [h2] at h1
  simp only [hs']
  -- the vertices of the triple
  have h3 : ∑ x, ∑ y, ∑ z, ((({x, y, z} : Finset (Fin n)) ∩ X).card : ℝ) * s {x, y, z} ^ p ≤ ∑ w ∈ X, 3 * ∑ y, ∑ z, s {w, y, z} ^ p := by
    have ind : ∀ x : Fin n, ∀ t : ℝ, (if x ∈ X then t else 0) = (if x ∈ X then 1 else 0) * t := fun x t => by split_ifs <;> simp
    have c1 : ∀ x y z : Fin n, ((({x, y, z} : Finset (Fin n)) ∩ X).card : ℝ) ≤
        (if x ∈ X then 1 else 0) + (if y ∈ X then 1 else 0) + if z ∈ X then 1 else 0 := fun x y z => by
      have hc : (({x, y, z} : Finset (Fin n)) ∩ X).card = ∑ v ∈ ({x, y, z} : Finset (Fin n)), if v ∈ X then 1 else 0 := by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one, filter_mem_eq_inter]
      have hle : ∀ (v : Fin n) (T : Finset (Fin n)), ∑ v ∈ insert v T, (if v ∈ X then 1 else 0) ≤ (if v ∈ X then 1 else 0) + ∑ v ∈ T, (if v ∈ X then 1 else 0) := by
        intro v T
        by_cases hv : v ∈ T
        · rw [insert_eq_self.2 hv]; exact Nat.le_add_left _ _
        · rw [sum_insert hv]
      have h4 := hle x {y, z}
      have h5 := hle y {z}
      rw [sum_singleton] at h5
      have h6 : (({x, y, z} : Finset (Fin n)) ∩ X).card ≤ (if x ∈ X then 1 else 0) + (if y ∈ X then 1 else 0) + if z ∈ X then 1 else 0 := by
        rw [hc]; omega
      exact_mod_cast h6
    have c2 : ∑ x, ∑ y, ∑ z, (if x ∈ X then (1 : ℝ) else 0) * s {x, y, z} ^ p = ∑ w ∈ X, ∑ y, ∑ z, s {w, y, z} ^ p := by
      rw [← sum_filter_add_sum_filter_not univ (· ∈ X), sum_eq_zero (s := univ.filter fun x => ¬ x ∈ X) fun x hx => by
        simp only [ite_eq_right (mem_filter.1 hx).2, zero_mul, sum_const_zero], add_zero, filter_mem_eq_inter, univ_inter]
      exact sum_congr rfl fun x hx => by simp only [ite_eq_left hx, one_mul]
    have c3 : ∑ x, ∑ y, ∑ z, (if y ∈ X then (1 : ℝ) else 0) * s {x, y, z} ^ p = ∑ w ∈ X, ∑ y, ∑ z, s {w, y, z} ^ p := by
      rw [← c2, sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => sum_congr rfl fun z _ => by rw [insert_comm]
    have c4 : ∑ x, ∑ y, ∑ z, (if z ∈ X then (1 : ℝ) else 0) * s {x, y, z} ^ p = ∑ w ∈ X, ∑ y, ∑ z, s {w, y, z} ^ p := by
      rw [← c3]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by rw [pair_comm]
    rw [← mul_sum]
    calc _ ≤ ∑ x, ∑ y, ∑ z, ((if x ∈ X then (1 : ℝ) else 0) * s {x, y, z} ^ p + (if y ∈ X then (1 : ℝ) else 0) * s {x, y, z} ^ p +
          (if z ∈ X then (1 : ℝ) else 0) * s {x, y, z} ^ p) := by
          refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
          rw [← add_mul, ← add_mul]
          exact mul_le_mul_of_nonneg_right (c1 x y z) (Real.rpow_nonneg (s0 _) _)
      _ = _ := by
          simp only [sum_add_distrib]
          rw [c2, c3, c4]; ring
  -- the vertices of the neighbourhood
  have h4 : ∑ x, ∑ y, ∑ z, p * s {x, y, z} ^ (p - 1) * (((G.nbhd {x, y, z} ∩ X).card : ℝ) / n) =
      ∑ w ∈ X, p / n * ∑ x, ∑ y, ∑ z, (if w ∈ G.nbhd {x, y, z} then s {x, y, z} ^ (p - 1) else 0) := by
    symm
    rw [← mul_sum, sum_comm, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [card_inter_sum, ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at h1 h4 ⊢
  have h5 := (abs_le.1 he).1
  rw [← mul_sum] at h3
  rw [h4] at h1
  linarith

/-- The gain. -/
theorem missing_ordered {G : KGraph 4 (Fin n)} {A : Finset (Fin n)} (hs : Setup G A) (hn : 1 ≤ n) :
    6 * (missing G A / n) ≤ ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, ((Aᶜ.card : ℝ) / n - ((G.nbhd {x, y, z} ∩ Aᶜ).card : ℝ) / n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hN := nb_of hs
  have h1 := sum_triples (fun T : Finset (Fin n) => if T.card = 3 ∧ T ⊆ A then (Aᶜ.card : ℝ) - (G.nbhd T).card else 0) fun T hT => by
    rw [ite_eq_right]; rintro ⟨h, -⟩; omega
  have h2 : ∑ T ∈ (univ : Finset (Fin n)).powersetCard 3, (if T.card = 3 ∧ T ⊆ A then (Aᶜ.card : ℝ) - (G.nbhd T).card else 0) = missing G A := by
    unfold missing
    rw [← sum_filter]
    refine sum_congr ?_ fun T _ => by rw [compl_eq_univ_sdiff]
    ext T
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    tauto
  rw [h2] at h1
  rw [mul_div_assoc', ← h1, ← sum_add_sum_compl A fun x => ∑ y, ∑ z, (if ({x, y, z} : Finset (Fin n)).card = 3 ∧ ({x, y, z} : Finset (Fin n)) ⊆ A then
    (Aᶜ.card : ℝ) - (G.nbhd {x, y, z}).card else 0)]
  have z1 : ∀ x y z : Fin n, x ∉ A ∨ y ∉ A ∨ z ∉ A → (if ({x, y, z} : Finset (Fin n)).card = 3 ∧ ({x, y, z} : Finset (Fin n)) ⊆ A then
      (Aᶜ.card : ℝ) - (G.nbhd {x, y, z}).card else 0) = 0 := fun x y z h => by
    rw [ite_eq_right]
    rintro ⟨-, h'⟩
    rcases h with h | h | h <;> exact h (h' (by simp))
  rw [sum_eq_zero (s := Aᶜ) fun x hx => sum_eq_zero fun y _ => sum_eq_zero fun z _ => z1 x y z (Or.inl (mem_compl.1 hx)), add_zero, sum_div]
  refine sum_le_sum fun x hx => ?_
  rw [← sum_add_sum_compl A, sum_eq_zero (s := Aᶜ) fun y hy => sum_eq_zero fun z _ => z1 x y z (Or.inr (Or.inl (mem_compl.1 hy))), add_zero, sum_div]
  refine sum_le_sum fun y hy => ?_
  rw [← sum_add_sum_compl A, sum_eq_zero (s := Aᶜ) fun z hz => z1 x y z (Or.inr (Or.inr (mem_compl.1 hz))), add_zero, sum_div]
  refine sum_le_sum fun z hz => ?_
  rw [← sub_div]
  refine div_le_div_of_nonneg_right ?_ hnR.le
  have h3 : ((G.nbhd {x, y, z} ∩ Aᶜ).card : ℝ) ≤ Aᶜ.card := by exact_mod_cast card_le_card inter_subset_right
  split_ifs
  · rw [card_split (A := A) (G.nbhd {x, y, z}), disjoint_iff_inter_eq_empty.1 (hN.inA hx hy hz), card_empty, Nat.cast_zero, zero_add]
  · linarith

/-- The theorem for one 4-graph, with explicit constants. -/
theorem low_one {G : KGraph 4 (Fin n)} {A : Finset (Fin n)} (hs : Setup G A) {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 8 / 5) (ha : 1 / 2 ≤ ratio A)
    (ha2 : ratio A ≤ 722 / 1000) {e : ℝ} (he : 0 ≤ e) (hX : ∀ X : Finset (Fin n), |equalErr G p X| ≤ e * (n : ℝ) ^ 3) :
    6 * G.S p / (n : ℝ) ^ (3 + p) + 1 / 1000 * (missing G A / (n : ℝ) ^ 4) ≤ 6 * lam 4 p + 36000 * e := by
  have hn : 1 ≤ n := by
    obtain ⟨v, -⟩ := hs.pos
    exact v.pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h := nb_of hs
  obtain ⟨a, haa⟩ : ∃ a, a = ratio A := ⟨_, rfl⟩
  have hA : (A.card : ℝ) = a * n := by rw [haa, ratio, Fintype.card_fin, div_mul_cancel₀ _ hnR.ne']
  rw [← haa] at ha ha2
  obtain ⟨τ, hw⟩ := exists_pw hp hp2 ha (by linarith)
  obtain ⟨q, hq⟩ : ∃ q, q = a ^ (p - 1) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * a - 1 := ⟨_, rfl⟩
  rw [← hq, ← hc] at hw
  have hbc : (1 - c) / 2 = 1 - a := by rw [hc]; ring
  have hB : (Aᶜ.card : ℝ) = (1 - c) / 2 * n := by
    have h1 : (A.card : ℝ) + Aᶜ.card = n := by
      have := card_add_card_compl A
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    rw [hbc]; linarith
  have hBn : Aᶜ.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < Aᶜ.card := by rw [hB, hbc]; exact mul_pos (by linarith) hnR
    exact_mod_cast this
  -- the value `F_p(a)`
  have hF : q * Fn c τ ≤ 6 * lam 4 p := by
    have h1 := F_eq (k := 4) (by norm_num) (show 0 < p by linarith) a
    have h2 := F_le_lam (k := 4) (show 0 < p by linarith) (show a ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
    have h3 : q * Fn c τ = 6 * F 4 p a := by
      norm_num [Nat.factorial, Po, Pe] at h1
      rw [h1, ← hbc, hw.pa, hw.pb, Fn, hw.ac]
      ring
    linarith
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = 6 * G.S p / (n : ℝ) ^ (3 + p) := ⟨_, rfl⟩
  have hsum := sum_pow G hp hn
  rw [← hσ] at hsum ⊢
  have q0 := hw.q0
  have q1 := hw.q1
  have n3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  have hm0 := missing_nonneg hs
  by_cases hc1 : ∃ x ∈ A, ∃ y ∈ Aᶜ, ∃ z ∈ Aᶜ, (1 - c) / 2 * n ≤ kk c * (G.nbhd {x, y, z} ∩ A).card + (G.nbhd {x, y, z} ∩ Aᶜ).card ∧
      6000 * e < ((G.nbhd {x, y, z} ∩ A).card : ℝ) / n
  · -- the first step
    obtain ⟨x, -, y, -, z, -, h1, h2⟩ := hc1
    have h3 := equal_le G hp (G.nbhd {x, y, z} ∩ A) (hX _)
    have h4 := sum_le_card_nsmul (G.nbhd {x, y, z} ∩ A) _ _ fun w hw' =>
      contrib h hp hp2 hw hnR hA hB (α := x) (β := y) (γ := z) (mem_inter.1 hw').1 (mem_inter.1 hw').2 h1
    rw [nsmul_eq_mul] at h4
    have h5 := h3.trans (add_le_add_left h4 _)
    rw [← hsum] at h5
    obtain ⟨X, hXd⟩ : ∃ X, X = ((G.nbhd {x, y, z} ∩ A).card : ℝ) / n := ⟨_, rfl⟩
    have hXn : ((G.nbhd {x, y, z} ∩ A).card : ℝ) = X * n := by rw [hXd, div_mul_cancel₀ _ hnR.ne']
    rw [← hXd] at h2
    rw [← hXd, hXn] at h5
    have hX0 : 0 < X := by linarith
    have h6 : (3 + p) * X * σ * (n : ℝ) ^ 3 ≤ (X * (q * ((3 + p) * (Fn c τ - 1 / 1000))) + 6 * e) * (n : ℝ) ^ 3 := by linarith
    have h7 := le_of_mul_le_mul_right h6 n3
    have h8 : X * ((3 + p) * σ) ≤ X * (q * ((3 + p) * (Fn c τ - 1 / 1000)) + 1 / 1000) := by linarith
    have h9 := le_of_mul_le_mul_left h8 hX0
    have h10 : (3 + p) * σ ≤ (3 + p) * (q * Fn c τ - 1 / 4000) := by
      have := mul_le_mul_of_nonneg_left q0 (show 0 ≤ (3 + p) / 1000 by linarith)
      linarith
    have h11 := le_of_mul_le_mul_left h10 (by linarith)
    have h12 : missing G A / (n : ℝ) ^ 4 ≤ 1 / 6 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [missing_le n G A]
    linarith
  · -- the other two steps
    push Not at hc1
    have hct := mul_nonneg hw.c0 hw.t0
    have hb0 : 0 ≤ (1 - c) / 2 := by linarith [hw.c1]
    have w0 : 0 ≤ (1 - c) / 2 * τ := mul_nonneg hb0 hw.t0
    have w1 : 1 + (1 - c) / 2 * τ ≤ 2 := by
      have h1 : τ ≤ 6 / 5 + 13 / 100 := by
        have := hw.t1
        unfold tm at this
        nlinarith [hw.c0, hw.c1]
      have := mul_le_mul (show (1 - c) / 2 ≤ 1 / 2 by linarith [hw.c0]) h1 hw.t0 (by norm_num)
      linarith
    have ht := total h hw hnR hA hB hs.pos hBn (η := 12000 * e) (by linarith) fun x hx y hy z hz => by
      have hx0 : 0 ≤ ((G.nbhd {x, y, z} ∩ A).card : ℝ) / n := by positivity
      have hyb : ((G.nbhd {x, y, z} ∩ Aᶜ).card : ℝ) / n ≤ (1 - c) / 2 := by
        rw [div_le_iff₀ hnR, ← hB]; exact_mod_cast card_le_card inter_subset_right
      have hsp : ((G.nbhd {x, y, z}).card : ℝ) / n = ((G.nbhd {x, y, z} ∩ A).card : ℝ) / n + ((G.nbhd {x, y, z} ∩ Aᶜ).card : ℝ) / n := by
        rw [← add_div, ← card_split]
      have hsa : ((G.nbhd {x, y, z}).card : ℝ) / n ≤ a := by
        rw [div_le_iff₀ hnR, ← hA]; exact_mod_cast h.top x y z
      have hs0 : 0 ≤ ((G.nbhd {x, y, z}).card : ℝ) / n := by positivity
      have hl : l2 c τ = (1 + (1 - c) / 2 * τ) * (1 - kk c) := rfl
      have hl0 : 0 ≤ l2 c τ * (((G.nbhd {x, y, z} ∩ A).card : ℝ) / n) := by
        rw [hl]; exact mul_nonneg (mul_nonneg (by linarith) (kk_lt hw.c0).le) hx0
      rcases le_total (((G.nbhd {x, y, z}).card : ℝ) / n) ((1 - c) / 2) with h1 | h1
      · refine (hw.le_b _ hs0 h1).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        have := mul_le_mul_of_nonneg_left h1 hw.r0.le
        linarith
      · refine (hw.chord _ h1 hsa).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        have hcase := hc1 x hx y hy z hz
        rw [hsp]
        by_cases h2 : (1 - c) / 2 * n ≤ kk c * (G.nbhd {x, y, z} ∩ A).card + (G.nbhd {x, y, z} ∩ Aᶜ).card
        · have h3 := hcase h2
          have h4 := mul_le_mul w1 (show ((G.nbhd {x, y, z} ∩ A).card : ℝ) / n + ((G.nbhd {x, y, z} ∩ Aᶜ).card : ℝ) / n - (1 - c) / 2 ≤ 6000 * e by linarith)
            (by rw [← hsp]; linarith) (by norm_num)
          linarith
        · have h3 : kk c * (((G.nbhd {x, y, z} ∩ A).card : ℝ) / n) + ((G.nbhd {x, y, z} ∩ Aᶜ).card : ℝ) / n ≤ (1 - c) / 2 := by
            rw [mul_div_assoc', ← add_div, div_le_iff₀ hnR]; linarith
          have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 + (1 - c) / 2 * τ by linarith)
          rw [hl]
          linarith
    rw [← hsum] at ht
    have hg := missing_ordered hs hn
    rw [hB, mul_div_cancel_right₀ _ hnR.ne'] at hg
    have h1 := mul_le_mul_of_nonneg_left hg (show 0 ≤ q * ((1 - c * τ) / 1000) by
      have := mul_nonneg (show 0 ≤ q by linarith) hw.r0.le; linarith)
    have h2 := mul_le_mul_of_nonneg_right (show 1 / 4000 ≤ q * ((1 - c * τ) / 1000) by linarith [hw.r1])
      (show 0 ≤ 6 * (missing G A / n) by positivity)
    have h3 : q * (3 * ((1 + c) / 2 * ((1 - c) / 2) ^ 2) * (12000 * e)) ≤ 36000 * e := by
      have b1 : (1 + c) / 2 * ((1 - c) / 2) ^ 2 ≤ 1 := by
        have := mul_le_mul (show (1 + c) / 2 ≤ 1 by linarith [hw.c1]) (pow_le_one₀ hb0 (show (1 - c) / 2 ≤ 1 by linarith [hw.c0]) (n := 2)) (by positivity) zero_le_one
        linarith
      have b2 : 0 ≤ (1 + c) / 2 * ((1 - c) / 2) ^ 2 := mul_nonneg (by linarith [hw.c0]) (sq_nonneg _)
      have b3 := mul_le_mul q1 b1 b2 zero_le_one
      have b4 := mul_le_mul_of_nonneg_right b3 (show 0 ≤ 36000 * e by linarith)
      linarith
    have e4 : missing G A / n = missing G A / (n : ℝ) ^ 4 * (n : ℝ) ^ 3 := by field_simp
    have hm4 : 0 ≤ missing G A / (n : ℝ) ^ 4 := by positivity
    rw [e4] at h1 h2
    have h5 : (σ + 1 / 4000 * (6 * (missing G A / (n : ℝ) ^ 4))) * (n : ℝ) ^ 3 ≤
        (q * Fn c τ + q * (3 * ((1 + c) / 2 * ((1 - c) / 2) ^ 2) * (12000 * e))) * (n : ℝ) ^ 3 := by linarith
    have h6 := le_of_mul_le_mul_right h5 n3
    linarith

end Powers.Low

namespace Powers

/-- The bound with equal contributions and with the gain, for `1 ≤ p ≤ 8/5` and `1/2 ≤ a ≤ 0.722`. -/
theorem low : RangeOn {q | 1 ≤ q.1 ∧ q.1 ≤ 8 / 5 ∧ 1 / 2 ≤ q.2 ∧ q.2 ≤ 722 / 1000} := by
  refine ⟨1 / 1000, 36000, by norm_num, by norm_num, 0, fun p n _ G A hs hq e he hX => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hq
  refine (Low.low_one hs h1 h2 h3 h4 he hX).trans ?_
  have : 0 ≤ 1 / (n : ℝ) := by positivity
  linarith

/-- The same as `RangeBound`. -/
theorem rangeLow : RangeBound (Set.Icc 1 (8 / 5)) (Set.Icc (1 / 2) (722 / 1000)) :=
  (rangeBound_iff _ _).2 (low.mono fun _ hx => ⟨hx.1.1, hx.1.2, hx.2.1, hx.2.2⟩)

end Powers
