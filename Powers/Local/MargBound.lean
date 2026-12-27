import Powers.Local.Marg

/-!
# Local comparison: an exceptional vertex contributes less than a vertex of the odd 4-graph
-/

namespace Powers.Local

open Finset

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A set of size `z ≥ β n` has `z ^ (p - 1) ≥ β ^ P n ^ (p - 1)`. -/
theorem weight_ge {β P p n z : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hp : 1 ≤ p) (hpP : p ≤ P) (hn : 0 < n) (hz : β * n ≤ z) :
    β ^ P * n ^ (p - 1) ≤ z ^ (p - 1) := by
  have hr : 0 ≤ p - 1 := by linarith
  have h1 : (β * n) ^ (p - 1) ≤ z ^ (p - 1) := Real.rpow_le_rpow (by positivity) hz hr
  rw [Real.mul_rpow hβ.le hn.le] at h1
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn.le _)) h1
  exact Real.rpow_le_rpow_of_exponent_ge hβ hβ1 (by linarith)

theorem marg_bound {G : KGraph 4 V} (hG : G.IndepNbhds) (A : Finset V) (x : V) {n p P β b0 η τ : ℝ}
    (hn : ((Fintype.card V : ℕ) : ℝ) = n) (hp : 1 ≤ p) (hpP : p ≤ P) (hβ : 0 < β) (hβ1 : β ≤ 1) (hb0 : b0 = β ^ P) (hη : 0 < η)
    (hτ : 0 < τ) (hητ : 25 * P ^ 2 * η ≤ b0 * τ * β ^ 2) (hτβ : 50 * τ ≤ β ^ 3) (hηn : 4 ≤ η * n)
    (hd : 50 * (dist G (odd 4 A) : ℝ) ≤ η ^ 4 * n ^ 4) (hm : β * n ≤ A.card) (hl : β * n ≤ (univ \ A).card)
    (h0 : τ * n ^ 3 ≤ miss G A x) (h3 : τ * n ^ 3 ≤ miss G (univ \ A) x)
    (hV : val p (univ \ A).card A.card (((univ \ A).card : ℝ) ^ (p - 1)) ((A.card : ℝ) ^ (p - 1)) ≤
      val p A.card (univ \ A).card ((A.card : ℝ) ^ (p - 1)) (((univ \ A).card : ℝ) ^ (p - 1))) :
    marg G p x ≤ val p A.card (univ \ A).card ((A.card : ℝ) ^ (p - 1)) (((univ \ A).card : ℝ) ^ (p - 1)) -
      b0 * τ * (n ^ (p - 1) * n ^ 3) := by
  have hP : 1 ≤ P := hp.trans hpP
  have hr : 0 ≤ p - 1 := by linarith
  have hb0' : 0 < b0 := hb0 ▸ Real.rpow_pos_of_pos hβ P
  have hb1 : b0 ≤ 1 := hb0 ▸ Real.rpow_le_one hβ.le hβ1 (by linarith)
  have hn0 : 0 < n := by
    have : 0 < η * n := by linarith
    exact pos_of_mul_pos_right this hη.le
  -- the size of `η`
  have hη2 : 25 * P ^ 2 * η ≤ β ^ 2 := by
    refine hητ.trans ?_
    have : b0 * τ ≤ 1 := by
      have : β ^ 3 ≤ 1 := pow_le_one₀ hβ.le hβ1
      exact (mul_le_of_le_one_left hτ.le hb1).trans (by linarith)
    exact mul_le_of_le_one_left (by positivity) this
  have hPP : P ≤ P ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_left (by linarith) hP
  have hη3 : P * (η / β) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hβ]
    have e1 : P * η ≤ P ^ 2 * η := mul_le_mul_of_nonneg_right hPP hη.le
    have e2 : β ^ 2 ≤ β := by rw [pow_two]; exact mul_le_of_le_one_left hβ.le hβ1
    have e3 : 0 ≤ P ^ 2 * η := by positivity
    linarith
  have hη1 : η ≤ 1 := by
    have e1 : η ≤ P * (η / β) := by
      have : η ≤ η / β := by rw [le_div_iff₀ hβ]; exact mul_le_of_le_one_right hη.le hβ1
      exact this.trans (le_mul_of_one_le_left (by positivity) hP)
    linarith
  set N := n ^ (p - 1) with hN
  have hN0 : 0 < N := Real.rpow_pos_of_pos hn0 _
  have hmn : (A.card : ℝ) ≤ n := by rw [← hn]; exact_mod_cast card_le_univ _
  have hln : ((univ \ A).card : ℝ) ≤ n := by rw [← hn]; exact_mod_cast card_le_univ _
  set m : ℝ := (A.card : ℝ) with hmdef
  set l : ℝ := ((univ \ A).card : ℝ) with hldef
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hl
  set ρA := m ^ (p - 1) with hρA
  set ρB := l ^ (p - 1) with hρB
  have hA0 : 0 < ρA := Real.rpow_pos_of_pos hm0 _
  have hB0 : 0 < ρB := Real.rpow_pos_of_pos hl0 _
  have hA1 : b0 * N ≤ ρA := hb0 ▸ weight_ge hβ hβ1 hp hpP hn0 hm
  have hB1 : b0 * N ≤ ρB := hb0 ▸ weight_ge hβ hβ1 hp hpP hn0 hl
  have hA2 : ρA ≤ N := Real.rpow_le_rpow hm0.le hmn hr
  have hB2 : ρB ≤ N := Real.rpow_le_rpow hl0.le hln hr
  have hdn : (dist G (odd 4 A) : ℝ) ≤ η ^ 4 * n ^ 4 / 50 := by linarith
  have cardn : ∀ S : Finset V, (S.card : ℝ) ≤ n := fun S => by rw [← hn]; exact_mod_cast card_le_univ _
  -- neighbourhoods are small in one of the two parts
  have hsplit : ∀ T, T.card = 3 → ((G.nbhd T).card : ℝ) = (G.nbhd T ∩ A).card + (G.nbhd T \ A).card := by
    intro T _
    have := card_sdiff_add_card_inter (G.nbhd T) A
    exact_mod_cast (by omega : (G.nbhd T).card = (G.nbhd T ∩ A).card + (G.nbhd T \ A).card)
  have dAm : ∀ T, ((G.nbhd T ∩ A).card : ℝ) ≤ m := fun T => by
    rw [hmdef]; exact_mod_cast card_le_card inter_subset_right
  have dBl : ∀ T, ((G.nbhd T \ A).card : ℝ) ≤ l := fun T => by
    rw [hldef]; exact_mod_cast card_le_card (sdiff_subset_sdiff (subset_univ _) (le_refl A))
  have one : ∀ T, T.card = 3 → ((G.nbhd T ∩ A).card : ℝ) ≤ η * n ∨ ((G.nbhd T \ A).card : ℝ) ≤ η * n := by
    intro T hT
    by_contra hc
    push Not at hc
    have h1 := choose_three_ge hηn hc.1
    have h2 : ∀ v ∈ G.nbhd T \ A, (η * n) ^ 3 / 48 ≤ (miss G A v : ℝ) := by
      intro v hv
      have := few hG hT (mem_sdiff.1 hv).1 inter_subset_left (inter_subset_right (s₁ := G.nbhd T) (s₂ := A))
      have h3 : ((G.nbhd T ∩ A).card.choose 3 : ℝ) ≤ miss G A v := by exact_mod_cast this
      linarith
    have h4 := card_nsmul_le_sum _ _ _ h2
    have h5 : ∑ v ∈ G.nbhd T \ A, (miss G A v : ℝ) ≤ dist G (odd 4 A) := by
      have h6 := (sum_le_sum_of_subset (f := fun v => miss G A v) (sdiff_subset_sdiff (subset_univ (G.nbhd T)) (le_refl A))).trans
        (sum_miss_B G A)
      exact_mod_cast h6
    rw [nsmul_eq_mul] at h4
    have h7 := mul_le_mul_of_nonneg_right hc.2.le (by positivity : 0 ≤ (η * n) ^ 3 / 48)
    have h8 : η * n * ((η * n) ^ 3 / 48) = η ^ 4 * n ^ 4 / 48 := by ring
    have h9 : 0 < η ^ 4 * n ^ 4 := by positivity
    linarith
  have hPN : ∀ w z : ℝ, 0 ≤ w → 0 ≤ z → z ≤ η * n → w + z ≤ n → (w + z) ^ p ≤ w * w ^ (p - 1) + P * η * n * N := by
    intro w z hw hz hz' hwz
    have h1 := rpow_sub_le (u := w + z) (v := w) hw (by linarith) hp
    rw [rpow_eq_mul hw hp, add_sub_cancel_left] at h1
    have h2 : p * (w + z) ^ (p - 1) * z ≤ P * N * (η * n) :=
      mul_le_mul (mul_le_mul hpP (Real.rpow_le_rpow (by linarith) hwz hr) (Real.rpow_nonneg (by linarith) _) (by linarith)) hz' hz
        (by positivity)
    linarith
  have first : ∀ T, T.card = 3 → ((G.nbhd T).card : ℝ) ^ p ≤
      ρA * (G.nbhd T ∩ A).card + ρB * (G.nbhd T \ A).card + P * η * n * N := by
    intro T hT
    have h1 := cardn (G.nbhd T)
    rw [hsplit T hT] at h1 ⊢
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
  have sum1 : ∑ T ∈ (tri V).filter (fun T => x ∈ T), ((G.nbhd T).card : ℝ) ^ p ≤
      ∑ T ∈ lk G x, (ρA * (3 - (typ A T : ℝ)) + ρB * typ A T) + P * η * (N * n ^ 3) := by
    refine (sum_le_sum fun T hT => first T (mem_tri.1 (mem_filter.1 hT).1)).trans ?_
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_dA, sum_dB, sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum,
      ← mul_sum]
    have h1 : (((tri V).filter fun T => x ∈ T).card : ℝ) ≤ n ^ 2 := by
      rw [← hn]; exact_mod_cast card_tri_mem x
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ P * η * n * N)
    have h3 : n ^ 2 * (P * η * n * N) = P * η * (N * n ^ 3) := by ring
    linarith
  -- the triples whose neighbourhood is not close to the one in the odd 4-graph
  set Z := (tri V).filter fun T => η * n < ((symmDiff (G.nbhd T) ((odd 4 A).nbhd T)).card : ℝ) with hZ
  have hZc : (Z.card : ℝ) ≤ η * n ^ 3 := by
    have h1 : (Z.card : ℝ) * (η * n) ≤ 4 * dist G (odd 4 A) := by
      have h2 : ∀ T ∈ Z, η * n ≤ ((symmDiff (G.nbhd T) ((odd 4 A).nbhd T)).card : ℝ) := fun T hT => (mem_filter.1 hT).2.le
      have h3 := card_nsmul_le_sum _ _ _ h2
      rw [nsmul_eq_mul] at h3
      have h4 : ∑ T ∈ Z, ((symmDiff (G.nbhd T) ((odd 4 A).nbhd T)).card : ℝ) ≤ 4 * dist G (odd 4 A) := by
        have h5 := (sum_le_sum_of_subset (f := fun T => (symmDiff (G.nbhd T) ((odd 4 A).nbhd T)).card)
          (filter_subset (fun T => η * n < ((symmDiff (G.nbhd T) ((odd 4 A).nbhd T)).card : ℝ)) (tri V))).trans_eq
          (sum_card_diff G (odd 4 A))
        exact_mod_cast h5
      exact h3.trans h4
    have h2 : 4 * (dist G (odd 4 A) : ℝ) ≤ η * n ^ 3 * (η * n) := by
      have h3 : η ^ 4 * n ^ 4 ≤ η ^ 2 * n ^ 4 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hη.le hη1 (by norm_num)) (by positivity)
      have h4 : η * n ^ 3 * (η * n) = η ^ 2 * n ^ 4 := by ring
      have h5 : 0 < η ^ 2 * n ^ 4 := by positivity
      linarith
    exact le_of_mul_le_mul_right (h1.trans h2) (by positivity)
  have good : ∀ T ∈ tri V, T ∉ Z → (Odd (typ A T) → ((A \ G.nbhd T).card : ℝ) ≤ 2 * η * n ∧ ((G.nbhd T).card : ℝ) ≤ m + η * n) ∧
      (¬ Odd (typ A T) → (((univ \ A) \ G.nbhd T).card : ℝ) ≤ 2 * η * n ∧ ((G.nbhd T).card : ℝ) ≤ l + η * n) := by
    intro T hT hTZ
    have h3 := mem_tri.1 hT
    have h1 : ((symmDiff (G.nbhd T) ((odd 4 A).nbhd T)).card : ℝ) ≤ η * n := by
      by_contra hc; push Not at hc; exact hTZ (mem_filter.2 ⟨hT, hc⟩)
    have h2 := nbhd_odd A (by omega : T.card + 1 = 4)
    have h5 := typ_add A T
    have key : ∀ S : Finset V, (odd 4 A).nbhd T = S \ T → ((S \ G.nbhd T).card : ℝ) ≤ 2 * η * n ∧
        ((G.nbhd T).card : ℝ) ≤ S.card + η * n := by
      intro S hS
      constructor
      · have h6 : S \ G.nbhd T ⊆ symmDiff (G.nbhd T) ((odd 4 A).nbhd T) ∪ T := by
          intro v hv
          obtain ⟨h7, h8⟩ := mem_sdiff.1 hv
          by_cases h9 : v ∈ T
          · exact mem_union_right _ h9
          · exact mem_union_left _ (mem_symmDiff.2 (Or.inr ⟨hS ▸ mem_sdiff.2 ⟨h7, h9⟩, h8⟩))
        have h7 := (card_le_card h6).trans (card_union_le _ _)
        have h8 : ((S \ G.nbhd T).card : ℝ) ≤ (symmDiff (G.nbhd T) ((odd 4 A).nbhd T)).card + T.card := by exact_mod_cast h7
        rw [h3] at h8
        push_cast at h8
        linarith
      · have h6 : G.nbhd T ⊆ S ∪ symmDiff (G.nbhd T) ((odd 4 A).nbhd T) := by
          intro v hv
          by_cases h7 : v ∈ (odd 4 A).nbhd T
          · rw [hS] at h7
            exact mem_union_left _ (mem_sdiff.1 h7).1
          · exact mem_union_right _ (mem_symmDiff.2 (Or.inl ⟨hv, h7⟩))
        have h7 := (card_le_card h6).trans (card_union_le _ _)
        have h8 : ((G.nbhd T).card : ℝ) ≤ S.card + (symmDiff (G.nbhd T) ((odd 4 A).nbhd T)).card := by exact_mod_cast h7
        linarith
    constructor
    · intro ho
      rw [ite_eq_left ho] at h2
      exact key A h2
    · intro ho
      rw [ite_eq_right ho, ite_eq_left (by rw [Nat.odd_iff] at ho; omega)] at h2
      exact key _ h2
  -- the second sum
  set δ := 2 * P * (η / β) with hδ
  have second : ∀ T ∈ tri V, ((G.nbhd T).card : ℝ) ^ (p - 1) ≤ (if Odd (typ A T) then ρA else ρB) + δ * N + if T ∈ Z then N else 0 := by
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
      ∑ T ∈ lk G x, (if Odd (typ A T) then ρA else ρB) + (δ + η) * (N * n ^ 3) := by
    refine (sum_le_sum fun T (hT : T ∈ lk G x) => second T (mem_tri.2 (mem_lk.1 hT).1)).trans ?_
    rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
    have h1 : ((lk G x).card : ℝ) ≤ n ^ 3 := by
      rw [← hn]; exact_mod_cast (card_le_card (filter_subset _ _)).trans card_tri_le
    have h2 : (((lk G x).filter fun T => T ∈ Z).card : ℝ) ≤ η * n ^ 3 :=
      le_trans (by exact_mod_cast card_le_card fun T hT => (mem_filter.1 hT).2) hZc
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ δ * N)
    have h4 := mul_le_mul_of_nonneg_right h2 hN0.le
    have e : (δ + η) * (N * n ^ 3) = n ^ 3 * (δ * N) + η * n ^ 3 * N := by ring
    rw [e]
    linarith
  -- the numbers of triples
  have hchoose : ∀ S : Finset V, τ * n ^ 3 ≤ miss G S x → (num G S x 0 : ℝ) ≤ (S.card : ℝ) ^ 3 / 6 - τ * n ^ 3 := by
    intro S hS
    have h1 : (num G S x 0 : ℝ) + miss G S x ≤ S.card.choose 3 := by exact_mod_cast num_zero_add G S x
    have h2 := choose_le S.card 3
    have h4 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h4] at h2
    linarith
  have k0 := hchoose A h0
  have k3 := hchoose (univ \ A) h3
  rw [num_compl G A x (by norm_num : 0 + 3 = 3)] at k3
  have k1 : (num G A x 1 : ℝ) ≤ m ^ 2 * l / 2 := by
    have h1 : (num G A x 1 : ℝ) ≤ (univ \ A).card.choose 1 * A.card.choose (3 - 1) := by exact_mod_cast num_le G A x (by norm_num)
    have h2 := choose_le A.card 2
    rw [Nat.choose_one_right] at h1
    have h4 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [h4] at h2
    have h5 := mul_le_mul_of_nonneg_left h2 hl0.le
    norm_num at h1
    rw [← hmdef] at h5
    linarith
  have k2 : (num G A x 2 : ℝ) ≤ m * l ^ 2 / 2 := by
    have h1 : (num G A x 2 : ℝ) ≤ (univ \ A).card.choose 2 * A.card.choose (3 - 2) := by exact_mod_cast num_le G A x (by norm_num)
    have h2 := choose_le (univ \ A).card 2
    norm_num at h1
    have h4 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [h4] at h2
    have h5 := mul_le_mul_of_nonneg_right h2 hm0.le
    rw [← hldef] at h5
    linarith
  have adj : 2 * (num G A x 1 : ℝ) * l + 2 * (num G A x 2 : ℝ) * m ≤ m * l * (m * l + η * n ^ 2) := by
    rw [← sum_mixed_A, ← sum_mixed_B, sum_mul, sum_mul, ← sum_add_distrib]
    have h1 : ∀ T ∈ mixed A x, ((G.nbhd T ∩ A).card : ℝ) * l + ((G.nbhd T \ A).card : ℝ) * m ≤ m * l + η * n ^ 2 := by
      intro T hT
      have h2 := mem_tri.1 (mem_filter.1 (mem_filter.1 hT).1).1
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
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [hmdef, hldef]; exact_mod_cast card_mixed A x
  have ex : ∀ S : Finset V, (∀ T ∈ lk G x, T ∉ Z → typ S T ≠ 1 ∧ typ S T ≠ 3 ∨ ((S \ G.nbhd T).card : ℝ) ≤ 2 * η * n) →
      (num G S x 1 : ℝ) + num G S x 3 ≤ η * n ^ 3 ∨ (num G S x 0 : ℝ) ≤ 2 * η * n ^ 3 := by
    intro S hS
    by_cases h : ∃ T ∈ lk G x, T ∉ Z ∧ (typ S T = 1 ∨ typ S T = 3)
    · obtain ⟨T, hT, hTZ, ht⟩ := h
      right
      have h1 : ((S \ G.nbhd T).card : ℝ) ≤ 2 * η * n := by
        rcases hS T hT hTZ with h2 | h2
        · exact absurd ht (by tauto)
        · exact h2
      have h2 : (num G S x 0 : ℝ) ≤ (S \ G.nbhd T).card * n ^ 2 := by
        rw [← hn]; exact_mod_cast num_zero_le hG S x hT
      have h4 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ n ^ 2)
      have e : 2 * η * n * n ^ 2 = 2 * η * n ^ 3 := by ring
      linarith
    · left
      push Not at h
      refine le_trans ?_ hZc
      unfold num
      rw [← Nat.cast_add, ← card_union_of_disjoint (disjoint_left.2 fun T h1 h2 => by
        have := (mem_filter.1 h1).2; have := (mem_filter.1 h2).2; omega), ← filter_or]
      refine Nat.cast_le.2 (card_le_card fun T hT => ?_)
      obtain ⟨h1, h2⟩ := mem_filter.1 hT
      by_contra hc
      have := h T h1 hc
      tauto
  have ex1 := ex A fun T hT hTZ => by
    by_cases ho : Odd (typ A T)
    · exact Or.inr ((good T (mem_filter.1 hT).1 hTZ).1 ho).1
    · left; rw [Nat.odd_iff] at ho; omega
  have ex2 := ex (univ \ A) fun T hT hTZ => by
    have h5 := typ_add A T
    rw [(mem_lk.1 hT).1] at h5
    by_cases ho : Odd (typ A T)
    · left; rw [typ_compl]; rw [Nat.odd_iff] at ho; omega
    · exact Or.inr ((good T (mem_filter.1 hT).1 hTZ).2 ho).1
  rw [num_compl G A x (by norm_num : 1 + 2 = 3), num_compl G A x (by norm_num : 3 + 0 = 3),
    num_compl G A x (by norm_num : 0 + 3 = 3), add_comm] at ex2
  -- the sum of the weights
  have hfin := marg_arith hn0 hN0 hp hpP hβ hβ1 hb0' hη hτ hητ hτβ hm hl hmn hln hA1 hB1 hA2 hB2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) k0 k3 k1 k2 adj ex1 ex2 hV
  have hw := sum_lk_typ G A x fun i => ρA * (3 - (i : ℝ)) + ρB * i + p * if Odd i then ρA else ρB
  have o1 : Odd 1 := by decide
  have o3 : Odd 3 := by decide
  have o0 : ¬ Odd 0 := by decide
  have o2 : ¬ Odd 2 := by decide
  rw [ite_eq_left o1, ite_eq_left o3, ite_eq_right o0, ite_eq_right o2] at hw
  push_cast at hw
  have hE : P * η * (N * n ^ 3) + p * ((δ + η) * (N * n ^ 3)) ≤ 4 * P ^ 2 / β * η * (N * n ^ 3) := by
    have h1 : p * ((δ + η) * (N * n ^ 3)) ≤ P * ((δ + η) * (N * n ^ 3)) := mul_le_mul_of_nonneg_right hpP (by positivity)
    have h2 : P * η * (N * n ^ 3) + P * ((δ + η) * (N * n ^ 3)) = (2 * P * η + 2 * P ^ 2 / β * η) * (N * n ^ 3) := by rw [hδ]; ring
    have h4 : P * η ≤ P ^ 2 / β * η := by
      refine mul_le_mul_of_nonneg_right ?_ hη.le
      rw [le_div_iff₀ hβ]
      exact (mul_le_of_le_one_right (by linarith) hβ1).trans hPP
    have h5 : (2 * P * η + 2 * P ^ 2 / β * η) * (N * n ^ 3) ≤ 4 * P ^ 2 / β * η * (N * n ^ 3) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have e1 : 2 * P ^ 2 / β * η = 2 * (P ^ 2 / β * η) := by ring
      have e2 : 4 * P ^ 2 / β * η = 4 * (P ^ 2 / β * η) := by ring
      rw [e1, e2]; linarith
    linarith
  have h2 := mul_le_mul_of_nonneg_left sum2 (by linarith : 0 ≤ p)
  rw [sum_add_distrib, ← mul_sum] at hw
  unfold marg
  linarith

end Powers.Local
