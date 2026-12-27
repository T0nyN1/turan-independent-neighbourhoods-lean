import PowersFive.Local.Marg
import PowersFive.Local.MargArith

/-!
# Local comparison for 5-graphs: an exceptional vertex contributes less than a vertex of the odd 5-graph
-/

namespace PowersFive.Local

open Finset Powers
open Powers.Local (rpow_eq_mul rpow_near typ_add)

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1000000 in
theorem marg_bound {G : KGraph 5 V} (hG : G.IndepNbhds) (A : Finset V) (x : V) {n p P β b0 η τ M : ℝ}
    (hn : ((Fintype.card V : ℕ) : ℝ) = n) (hp : 1 ≤ p) (hpP : p ≤ P) (hβ : 0 < β) (hβ1 : β ≤ 1) (hb0 : 0 < b0) (hb1 : b0 ≤ 1) (hη : 0 < η)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hητ : 400 * P ^ 2 * η ≤ b0 * τ * β) (hηn : 6 ≤ η * n)
    (hd : 400 * (dist G (odd 5 A) : ℝ) ≤ η ^ 5 * n ^ 5) (hl : β * n ≤ (univ \ A).card) (hlm : ((univ \ A).card : ℝ) ≤ A.card)
    (hbB : b0 * n ^ (p - 1) ≤ ((univ \ A).card : ℝ) ^ (p - 1))
    (h0 : τ * n ^ 4 ≤ mis G A ∅ 0 x) (h1 : τ * n ^ 4 ≤ mis G A ∅ 1 x)
    (hMA : valA p A.card (univ \ A).card ((A.card : ℝ) ^ (p - 1)) (((univ \ A).card : ℝ) ^ (p - 1)) ≤ M)
    (hMB : valB p A.card (univ \ A).card ((A.card : ℝ) ^ (p - 1)) (((univ \ A).card : ℝ) ^ (p - 1)) ≤ M) :
    marg G p x ≤ M - b0 * τ / 2 * (n ^ (p - 1) * n ^ 4) := by
  have hP : 1 ≤ P := hp.trans hpP
  have hr : 0 ≤ p - 1 := by linarith
  have hn0 : 0 < n := by
    have : 0 < η * n := by linarith
    exact pos_of_mul_pos_right this hη.le
  -- the size of `η`
  have hη2 : 400 * (P ^ 2 * η) ≤ β := by
    have h1 : b0 * τ ≤ 1 := (mul_le_of_le_one_left hτ.le hb1).trans hτ1
    have h2 := mul_le_mul_of_nonneg_right h1 hβ.le
    linarith
  have hPP : P ≤ P ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_left (by linarith) hP
  have hP2 : 0 ≤ P ^ 2 * η := by positivity
  have e1 : P * η ≤ P ^ 2 * η := mul_le_mul_of_nonneg_right hPP hη.le
  have hη3 : P * (η / β) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hβ]; linarith
  have hη1 : η ≤ 1 := by
    have : η ≤ P * η := le_mul_of_one_le_left hη.le hP
    linarith
  set N := n ^ (p - 1) with hN
  have hN0 : 0 < N := Real.rpow_pos_of_pos hn0 _
  have hmn : (A.card : ℝ) ≤ n := by rw [← hn]; exact_mod_cast card_le_univ _
  have hln : ((univ \ A).card : ℝ) ≤ n := by rw [← hn]; exact_mod_cast card_le_univ _
  set m : ℝ := (A.card : ℝ) with hmdef
  set l : ℝ := ((univ \ A).card : ℝ) with hldef
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hl
  have hm0 : 0 < m := hl0.trans_le hlm
  have hm : β * n ≤ m := hl.trans hlm
  set ρA := m ^ (p - 1) with hρA
  set ρB := l ^ (p - 1) with hρB
  have hA0 : 0 < ρA := Real.rpow_pos_of_pos hm0 _
  have hB0 : 0 < ρB := Real.rpow_pos_of_pos hl0 _
  have hBA : ρB ≤ ρA := Real.rpow_le_rpow hl0.le hlm hr
  have hA2 : ρA ≤ N := Real.rpow_le_rpow hm0.le hmn hr
  have hdn : (dist G (odd 5 A) : ℝ) ≤ η ^ 5 * n ^ 5 / 400 := by linarith
  have cardn : ∀ S : Finset V, (S.card : ℝ) ≤ n := fun S => by rw [← hn]; exact_mod_cast card_le_univ _
  -- neighbourhoods are small in one of the two parts
  have hsplit : ∀ T, ((G.nbhd T).card : ℝ) = (G.nbhd T ∩ A).card + (G.nbhd T \ A).card := by
    intro T
    have := card_sdiff_add_card_inter (G.nbhd T) A
    exact_mod_cast (by omega : (G.nbhd T).card = (G.nbhd T ∩ A).card + (G.nbhd T \ A).card)
  have dAm : ∀ T, ((G.nbhd T ∩ A).card : ℝ) ≤ m := fun T => by
    rw [hmdef]; exact_mod_cast card_le_card inter_subset_right
  have dBl : ∀ T, ((G.nbhd T \ A).card : ℝ) ≤ l := fun T => by
    rw [hldef]; exact_mod_cast card_le_card (sdiff_subset_sdiff (subset_univ _) (le_refl A))
  have one : ∀ T, T.card = 4 → ((G.nbhd T ∩ A).card : ℝ) ≤ η * n ∨ ((G.nbhd T \ A).card : ℝ) ≤ η * n := by
    intro T hT
    by_contra hc
    push Not at hc
    have h1 := choose_four_ge hηn hc.1
    have h2 : ∀ v ∈ G.nbhd T \ A, (η * n) ^ 4 / 384 ≤ (mis G A ∅ 0 v : ℝ) := by
      intro v hv
      have := few hG (X := ∅) hT (mem_sdiff.1 hv).1 inter_subset_left (fun h => (mem_sdiff.1 hv).2 (mem_inter.1 h).2)
        (inter_subset_right (s₁ := G.nbhd T) (s₂ := A)) (disjoint_empty_right _)
      have h3 : ((G.nbhd T ∩ A).card.choose 4 : ℝ) ≤ mis G A ∅ 0 v := by exact_mod_cast this
      linarith
    have h4 := card_nsmul_le_sum _ _ _ h2
    have h5 : ∑ v ∈ G.nbhd T \ A, (mis G A ∅ 0 v : ℝ) ≤ dist G (odd 5 A) := by
      have h6 := (sum_le_sum_of_subset (f := fun v => mis G A ∅ 0 v) (sdiff_subset_sdiff (subset_univ (G.nbhd T)) (le_refl A))).trans
        (sum_mis_B G A)
      exact_mod_cast h6
    rw [nsmul_eq_mul] at h4
    have h7 := mul_le_mul_of_nonneg_right hc.2.le (by positivity : 0 ≤ (η * n) ^ 4 / 384)
    have h8 : η * n * ((η * n) ^ 4 / 384) = η ^ 5 * n ^ 5 / 384 := by ring
    have h9 : 0 < η ^ 5 * n ^ 5 := by positivity
    linarith
  have hPN : ∀ w z : ℝ, 0 ≤ w → 0 ≤ z → z ≤ η * n → w + z ≤ n → (w + z) ^ p ≤ w * w ^ (p - 1) + P * η * n * N := by
    intro w z hw hz hz' hwz
    have h1 := rpow_sub_le (u := w + z) (v := w) hw (by linarith) hp
    rw [rpow_eq_mul hw hp, add_sub_cancel_left] at h1
    have h2 : p * (w + z) ^ (p - 1) * z ≤ P * N * (η * n) :=
      mul_le_mul (mul_le_mul hpP (Real.rpow_le_rpow (by linarith) hwz hr) (Real.rpow_nonneg (by linarith) _) (by linarith)) hz' hz
        (by positivity)
    linarith
  have first : ∀ T, T.card = 4 → ((G.nbhd T).card : ℝ) ^ p ≤
      ρA * (G.nbhd T ∩ A).card + ρB * (G.nbhd T \ A).card + P * η * n * N := by
    intro T hT
    have h1 := cardn (G.nbhd T)
    rw [hsplit T] at h1 ⊢
    have a0 : (0 : ℝ) ≤ (G.nbhd T ∩ A).card := Nat.cast_nonneg _
    have b0' : (0 : ℝ) ≤ (G.nbhd T \ A).card := Nat.cast_nonneg _
    rcases one T hT with h | h
    · have h2 := hPN _ _ b0' a0 h (by linarith)
      have h3 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow b0' (dBl T) hr) b0'
      have h4 : 0 ≤ ρA * (G.nbhd T ∩ A).card := by positivity
      rw [add_comm ((G.nbhd T ∩ A).card : ℝ)]
      linarith
    · have h2 := hPN _ _ a0 b0' h h1
      have h3 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow a0 (dAm T) hr) a0
      have h4 : 0 ≤ ρB * (G.nbhd T \ A).card := by positivity
      linarith
  have sum1 : ∑ T ∈ (quad V).filter (fun T => x ∈ T), ((G.nbhd T).card : ℝ) ^ p ≤
      ∑ T ∈ lk G x, (ρA * (4 - (typ A T : ℝ)) + ρB * typ A T) + P * η * (N * n ^ 4) := by
    refine (sum_le_sum fun T hT => first T (mem_quad.1 (mem_filter.1 hT).1)).trans ?_
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_dA, sum_dB, sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum,
      ← mul_sum]
    have h1 : (((quad V).filter fun T => x ∈ T).card : ℝ) ≤ n ^ 3 := by
      rw [← hn]; exact_mod_cast card_quad_mem x
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ P * η * n * N)
    have h3 : n ^ 3 * (P * η * n * N) = P * η * (N * n ^ 4) := by ring
    linarith
  -- the 4-sets whose neighbourhood is not close to the one in the odd 5-graph
  set Z := (quad V).filter fun T => η * n < ((symmDiff (G.nbhd T) ((odd 5 A).nbhd T)).card : ℝ) with hZ
  have hZc : (Z.card : ℝ) ≤ η * n ^ 4 := by
    have h1 : (Z.card : ℝ) * (η * n) ≤ 5 * dist G (odd 5 A) := by
      have h2 : ∀ T ∈ Z, η * n ≤ ((symmDiff (G.nbhd T) ((odd 5 A).nbhd T)).card : ℝ) := fun T hT => (mem_filter.1 hT).2.le
      have h3 := card_nsmul_le_sum _ _ _ h2
      rw [nsmul_eq_mul] at h3
      have h4 : ∑ T ∈ Z, ((symmDiff (G.nbhd T) ((odd 5 A).nbhd T)).card : ℝ) ≤ 5 * dist G (odd 5 A) := by
        have h5 := (sum_le_sum_of_subset (f := fun T => (symmDiff (G.nbhd T) ((odd 5 A).nbhd T)).card)
          (filter_subset (fun T => η * n < ((symmDiff (G.nbhd T) ((odd 5 A).nbhd T)).card : ℝ)) (quad V))).trans_eq
          (sum_card_diff G (odd 5 A))
        exact_mod_cast h5
      exact h3.trans h4
    have h2 : 5 * (dist G (odd 5 A) : ℝ) ≤ η * n ^ 4 * (η * n) := by
      have h3 : η ^ 5 * n ^ 5 ≤ η ^ 2 * n ^ 5 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hη.le hη1 (by norm_num)) (by positivity)
      have h4 : η * n ^ 4 * (η * n) = η ^ 2 * n ^ 5 := by ring
      have h5 : 0 < η ^ 2 * n ^ 5 := by positivity
      linarith
    exact le_of_mul_le_mul_right (h1.trans h2) (by positivity)
  have good : ∀ T ∈ quad V, T ∉ Z → (Odd (typ A T) → ((A \ G.nbhd T).card : ℝ) ≤ 2 * η * n ∧ ((G.nbhd T).card : ℝ) ≤ m + η * n) ∧
      (¬ Odd (typ A T) → (typ A T ≠ 4 → (((univ \ A) \ G.nbhd T).card : ℝ) ≤ 2 * η * n) ∧ ((G.nbhd T).card : ℝ) ≤ l + η * n) := by
    intro T hT hTZ
    have h3 := mem_quad.1 hT
    have h1 : ((symmDiff (G.nbhd T) ((odd 5 A).nbhd T)).card : ℝ) ≤ η * n := by
      by_contra hc; push Not at hc; exact hTZ (mem_filter.2 ⟨hT, hc⟩)
    have h2 := nbhd_odd A (by omega : T.card + 1 = 5)
    have h5 := typ_add A T
    have key : ∀ S : Finset V, (odd 5 A).nbhd T = S \ T → ((S \ G.nbhd T).card : ℝ) ≤ 2 * η * n ∧
        ((G.nbhd T).card : ℝ) ≤ S.card + η * n := by
      intro S hS
      constructor
      · have h6 : S \ G.nbhd T ⊆ symmDiff (G.nbhd T) ((odd 5 A).nbhd T) ∪ T := by
          intro v hv
          obtain ⟨h7, h8⟩ := mem_sdiff.1 hv
          by_cases h9 : v ∈ T
          · exact mem_union_right _ h9
          · exact mem_union_left _ (mem_symmDiff.2 (Or.inr ⟨hS ▸ mem_sdiff.2 ⟨h7, h9⟩, h8⟩))
        have h7 := (card_le_card h6).trans (card_union_le _ _)
        have h8 : ((S \ G.nbhd T).card : ℝ) ≤ (symmDiff (G.nbhd T) ((odd 5 A).nbhd T)).card + T.card := by exact_mod_cast h7
        rw [h3] at h8
        push_cast at h8
        linarith
      · have h6 : G.nbhd T ⊆ S ∪ symmDiff (G.nbhd T) ((odd 5 A).nbhd T) := by
          intro v hv
          by_cases h7 : v ∈ (odd 5 A).nbhd T
          · rw [hS] at h7
            exact mem_union_left _ (mem_sdiff.1 h7).1
          · exact mem_union_right _ (mem_symmDiff.2 (Or.inl ⟨hv, h7⟩))
        have h7 := (card_le_card h6).trans (card_union_le _ _)
        have h8 : ((G.nbhd T).card : ℝ) ≤ S.card + (symmDiff (G.nbhd T) ((odd 5 A).nbhd T)).card := by exact_mod_cast h7
        linarith
    constructor
    · intro ho
      rw [ite_eq_left ho] at h2
      exact key A h2
    · intro ho
      rw [ite_eq_right ho] at h2
      by_cases h4 : typ A T = 4
      · rw [ite_eq_right (by omega)] at h2
        refine ⟨fun h => absurd h4 h, ?_⟩
        have := (key ∅ (by rw [h2, empty_sdiff])).2
        rw [card_empty, Nat.cast_zero] at this
        linarith
      · rw [ite_eq_left (by omega)] at h2
        exact ⟨fun _ => (key _ h2).1, (key _ h2).2⟩
  -- the second sum
  set δ := 2 * P * (η / β) with hδ
  have second : ∀ T ∈ quad V, ((G.nbhd T).card : ℝ) ^ (p - 1) ≤ (if Odd (typ A T) then ρA else ρB) + δ * N + if T ∈ Z then N else 0 := by
    intro T hT
    have hδ0 : 0 ≤ δ * N := by positivity
    by_cases hTZ : T ∈ Z
    · have h1 : ((G.nbhd T).card : ℝ) ^ (p - 1) ≤ N := Real.rpow_le_rpow (Nat.cast_nonneg _) (cardn _) hr
      rw [ite_eq_left hTZ]
      split_ifs <;> linarith
    · rw [ite_eq_right hTZ, add_zero]
      split_ifs with ho
      · exact (Real.rpow_le_rpow (Nat.cast_nonneg _) ((good T hT hTZ).1 ho).2 hr).trans
          (rpow_near hn0 hβ hm hmn hη.le hr (by linarith) hη3)
      · exact (Real.rpow_le_rpow (Nat.cast_nonneg _) ((good T hT hTZ).2 ho).2 hr).trans
          (rpow_near hn0 hβ hl hln hη.le hr (by linarith) hη3)
  have sum2 : ∑ T ∈ lk G x, ((G.nbhd T).card : ℝ) ^ (p - 1) ≤
      ∑ T ∈ lk G x, (if Odd (typ A T) then ρA else ρB) + (δ + η) * (N * n ^ 4) := by
    refine (sum_le_sum fun T (hT : T ∈ lk G x) => second T (mem_quad.2 (mem_lk.1 hT).1)).trans ?_
    rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
    have h1 : ((lk G x).card : ℝ) ≤ n ^ 4 := by
      rw [← hn]; exact_mod_cast (card_le_card (filter_subset _ _)).trans card_quad_le
    have h2 : (((lk G x).filter fun T => T ∈ Z).card : ℝ) ≤ η * n ^ 4 :=
      le_trans (by exact_mod_cast card_le_card fun T hT => (mem_filter.1 hT).2) hZc
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ δ * N)
    have h4 := mul_le_mul_of_nonneg_right h2 hN0.le
    have e : (δ + η) * (N * n ^ 4) = n ^ 4 * (δ * N) + η * n ^ 4 * N := by ring
    rw [e]
    linarith
  -- the numbers of 4-sets
  have f2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  have f3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  have f4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  have cA2 := choose_le A.card 2
  have cA3 := choose_le A.card 3
  have cA4 := choose_le A.card 4
  have cB2 := choose_le (univ \ A).card 2
  have cB3 := choose_le (univ \ A).card 3
  have cB4 := choose_le (univ \ A).card 4
  rw [f2] at cA2 cB2
  rw [f3] at cA3 cB3
  rw [f4] at cA4 cB4
  rw [← hmdef] at cA2 cA3 cA4
  rw [← hldef] at cB2 cB3 cB4
  have k0 : (num G A x 0 : ℝ) ≤ m ^ 4 / 24 - τ * n ^ 4 := by
    have h2 : (num G A x 0 : ℝ) + mis G A ∅ 0 x ≤ (univ \ A).card.choose 0 * A.card.choose (4 - 0) := by
      exact_mod_cast num_add_mis G A x (by norm_num)
    rw [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at h2
    linarith
  have k1 : (num G A x 1 : ℝ) ≤ m ^ 3 * l / 6 - τ * n ^ 4 := by
    have h2 : (num G A x 1 : ℝ) + mis G A ∅ 1 x ≤ (univ \ A).card.choose 1 * A.card.choose (4 - 1) := by
      exact_mod_cast num_add_mis G A x (by norm_num)
    norm_num at h2
    have h5 := mul_le_mul_of_nonneg_left cA3 hl0.le
    linarith
  have k2 : (num G A x 2 : ℝ) ≤ m ^ 2 * l ^ 2 / 4 := by
    have h2 : (num G A x 2 : ℝ) ≤ (univ \ A).card.choose 2 * A.card.choose (4 - 2) := by exact_mod_cast num_le G A x (by norm_num)
    norm_num at h2
    have h5 := mul_le_mul cB2 cA2 (Nat.cast_nonneg _) (by positivity)
    linarith
  have k4 : (num G A x 4 : ℝ) ≤ l ^ 4 / 24 := by
    have h2 : (num G A x 4 : ℝ) ≤ (univ \ A).card.choose 4 * A.card.choose (4 - 4) := by exact_mod_cast num_le G A x (by norm_num)
    rw [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one] at h2
    exact h2.trans cB4
  have adj : ∀ j : ℕ, j ≤ 3 → ∀ c : ℝ, ((univ \ A).card.choose j : ℝ) * (A.card.choose (3 - j) : ℝ) ≤ c →
      (4 - (j : ℝ)) * num G A x j * l + ((j : ℝ) + 1) * num G A x (j + 1) * m ≤ c * (m * l + η * n ^ 2) := by
    intro j hj c hc
    rw [← sum_mix_A, ← sum_mix_B, sum_mul, sum_mul, ← sum_add_distrib]
    have h1 : ∀ T ∈ mix A x j, ((G.nbhd T ∩ A).card : ℝ) * l + ((G.nbhd T \ A).card : ℝ) * m ≤ m * l + η * n ^ 2 := by
      intro T hT
      have h2 := mem_quad.1 (mem_filter.1 (mem_filter.1 hT).1).1
      have a0 : (0 : ℝ) ≤ (G.nbhd T ∩ A).card := Nat.cast_nonneg _
      have b0' : (0 : ℝ) ≤ (G.nbhd T \ A).card := Nat.cast_nonneg _
      rcases one T h2 with h | h
      · have h4 := mul_le_mul h hln hl0.le (by positivity)
        have h5 := mul_le_mul_of_nonneg_right (dBl T) hm0.le
        have e : η * n * n = η * n ^ 2 := by ring
        linarith
      · have h4 := mul_le_mul h hmn hm0.le (by positivity)
        have h5 := mul_le_mul_of_nonneg_right (dAm T) hl0.le
        have e : η * n * n = η * n ^ 2 := by ring
        linarith
    refine (sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hc) (by positivity)
    exact_mod_cast card_mix A x j hj
  have adj1 := adj 1 (by norm_num) (l * m ^ 2 / 2) (by
    norm_num
    have := mul_le_mul_of_nonneg_left cA2 hl0.le
    linarith)
  have adj2 := adj 2 (by norm_num) (l ^ 2 * m / 2) (by
    norm_num
    have := mul_le_mul_of_nonneg_right cB2 hm0.le
    linarith)
  have adj3 := adj 3 (by norm_num) (l ^ 3 / 6) (by norm_num; exact cB3)
  norm_num at adj1 adj2 adj3
  -- the exclusions
  have ex : ∀ (S : Finset V) (i j : ℕ), i ≠ j → (∀ T ∈ lk G x, T ∉ Z → (typ A T = i ∨ typ A T = j) → ((S \ G.nbhd T).card : ℝ) ≤ 2 * η * n) →
      (num G A x i : ℝ) + num G A x j ≤ η * n ^ 4 ∨ (((lk G x).filter fun T' => T' ⊆ S).card : ℝ) ≤ 2 * η * n ^ 4 := by
    intro S i j hij hS
    by_cases h : ∃ T ∈ lk G x, T ∉ Z ∧ (typ A T = i ∨ typ A T = j)
    · obtain ⟨T, hT, hTZ, ht⟩ := h
      right
      have h1 := hS T hT hTZ ht
      have h2 : (((lk G x).filter fun T' => T' ⊆ S).card : ℝ) ≤ (S \ G.nbhd T).card * n ^ 3 := by
        rw [← hn]; exact_mod_cast num_sub_le hG S x hT
      have h4 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ n ^ 3)
      have e : 2 * η * n * n ^ 3 = 2 * η * n ^ 4 := by ring
      linarith
    · left
      push Not at h
      refine le_trans ?_ hZc
      unfold num
      rw [← Nat.cast_add, ← card_union_of_disjoint (disjoint_left.2 fun T h1 h2 => hij ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)),
        ← filter_or]
      refine Nat.cast_le.2 (card_le_card fun T hT => ?_)
      obtain ⟨h1, h2⟩ := mem_filter.1 hT
      by_contra hc
      have := h T h1 hc
      tauto
  have ex1 := ex A 1 3 (by norm_num) fun T hT hTZ ht =>
    ((good T (mem_filter.1 hT).1 hTZ).1 (by rcases ht with h | h <;> rw [h] <;> decide)).1
  have ex2 := ex (univ \ A) 0 2 (by norm_num) fun T hT hTZ ht =>
    ((good T (mem_filter.1 hT).1 hTZ).2 (by rcases ht with h | h <;> rw [h] <;> decide)).1 (by omega)
  rw [← num_zero_eq] at ex1
  rw [← num_four_eq] at ex2
  -- the sum of the weights
  have hfin := marg_arith (M := M) hn0 hN0 hp hpP hβ hβ1 hb0 hη hτ hητ hl0 hlm hmn hbB hBA hA2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg (num G A x 3)) (Nat.cast_nonneg _) k0 k1 k2 k4 (by linarith only [adj1]) (by linarith only [adj2])
    (by linarith only [adj3]) ex1 ex2 hMA hMB
  have hw := sum_lk_typ G A x fun i => ρA * (4 - (i : ℝ)) + ρB * i + p * if Odd i then ρA else ρB
  have o1 : Odd 1 := by decide
  have o3 : Odd 3 := by decide
  have o0 : ¬ Odd 0 := by decide
  have o2 : ¬ Odd 2 := by decide
  have o4 : ¬ Odd 4 := by decide
  rw [ite_eq_left o1, ite_eq_left o3, ite_eq_right o0, ite_eq_right o2, ite_eq_right o4] at hw
  push_cast at hw
  have hE : P * η * (N * n ^ 4) + p * ((δ + η) * (N * n ^ 4)) ≤ 4 * P ^ 2 / β * η * (N * n ^ 4) := by
    have h1 : p * ((δ + η) * (N * n ^ 4)) ≤ P * ((δ + η) * (N * n ^ 4)) := mul_le_mul_of_nonneg_right hpP (by positivity)
    have h2 : P * η * (N * n ^ 4) + P * ((δ + η) * (N * n ^ 4)) = (2 * P * η + 2 * P ^ 2 / β * η) * (N * n ^ 4) := by rw [hδ]; ring
    have h4 : P * η ≤ P ^ 2 / β * η := by
      refine mul_le_mul_of_nonneg_right ?_ hη.le
      rw [le_div_iff₀ hβ]
      exact (mul_le_of_le_one_right (by linarith) hβ1).trans hPP
    have h5 : (2 * P * η + 2 * P ^ 2 / β * η) * (N * n ^ 4) ≤ 4 * P ^ 2 / β * η * (N * n ^ 4) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have e1 : 2 * P ^ 2 / β * η = 2 * (P ^ 2 / β * η) := by ring
      have e2 : 4 * P ^ 2 / β * η = 4 * (P ^ 2 / β * η) := by ring
      rw [e1, e2]; linarith
    linarith
  have h2 := mul_le_mul_of_nonneg_left sum2 (by linarith : 0 ≤ p)
  rw [sum_add_distrib, ← mul_sum] at hw
  unfold marg
  linarith only [sum1, h2, hw, hE, hfin]

end PowersFive.Local
