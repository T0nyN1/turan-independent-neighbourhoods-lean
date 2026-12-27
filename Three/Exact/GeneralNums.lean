import Three.Exact.Core
import Three.Exact.Slopes

/-! # The numbers for a general strictly convex function, and lower bounds for the sums -/

namespace Three.Exact

open Finset

variable {φ : ℝ → ℝ}

/-- The numbers of Step 2 when all error terms are at most `X`. -/
theorem nums_general {a h Λ pA pB p0 Q X g s : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 8) (ha0 : 1 / 2 ≤ a)
    (ha1 : a < 1) (hpA : 0 ≤ pA ∧ pA ≤ Λ) (hpB : 0 ≤ pB ∧ pB ≤ Λ) (hp0 : 0 ≤ p0 ∧ p0 ≤ Λ)
    (hs : 0 < s) (hφa : s ≤ φ a) (hφb : 0 ≤ φ (1 - a)) (hφb' : φ (1 - a) ≤ Λ) (hg : 0 < g)
    (hA : qA φ a pA + 10 * Λ * h ≤ Q + X) (hB : qB φ a pB + 10 * Λ * h ≤ Q + X)
    (hT : (1 - a) * φ (1 - a) + 1 / 2 * (1 - a) ^ 2 * p0 + g ≤ qA φ a pA) (hX0 : 0 ≤ X) (hX : X < g) :
    Nums φ a (h ^ 2) h h h Λ pA pB p0 (X / g) Q (4 * h + X / g + 2 * (X + 2 * Λ * (X / g)) / s)
      (4 * h + X / s) := by
  obtain ⟨b, hb⟩ : ∃ b, b = 1 - a := ⟨_, rfl⟩
  have hb0 : 0 < b := by linarith
  have hb1 : b ≤ 1 := by linarith
  have ha' : 0 < a := by linarith
  have hΛ : 0 ≤ Λ := hpA.1.trans hpA.2
  have hΛh : 0 ≤ Λ * h := by positivity
  have hh2 : h ^ 2 ≤ h := by nlinarith
  rw [← hb] at hφb hφb' hT
  -- `σ_A`, `σ_B`
  obtain ⟨σA, hσA⟩ : ∃ σ, σ = φ a / a + φ b / b + pA := ⟨_, rfl⟩
  obtain ⟨σB, hσB⟩ : ∃ σ, σ = φ a / a + 1 / 2 * pB := ⟨_, rfl⟩
  have eA : a * b * σA = qA φ a pA := by
    rw [hσA, qA, ← hb]; field_simp; ring
  have eB : σB * a ^ 2 = qB φ a pB := by
    rw [hσB, qB]; field_simp
  have hra : s ≤ φ a / a := by
    rw [le_div_iff₀ ha']; nlinarith
  have hrb : 0 ≤ φ b / b := by positivity
  have sA : s ≤ σA := by rw [hσA]; linarith [hpA.1]
  have sB : s ≤ σB := by rw [hσB]; linarith [hpB.1]
  obtain ⟨t, ht⟩ : ∃ t, t = φ b + 1 / 2 * b * p0 := ⟨_, rfl⟩
  have hbt : b * t = b * φ b + 1 / 2 * b ^ 2 * p0 := by rw [ht]; ring
  have ht2 : t ≤ 2 * Λ := by
    have : b * p0 ≤ 1 * Λ := mul_le_mul hb1 hp0.2 hp0.1 one_pos.le
    rw [ht]; linarith
  have hZ1 : g ≤ b * (a * σA - t) := by linarith
  have hZ : g ≤ a * σA - t := by
    have h1 : 0 < a * σA - t := pos_of_mul_pos_right (hg.trans_le hZ1) hb0.le
    have := mul_le_mul_of_nonneg_right hb1 h1.le
    linarith
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = X / g := ⟨_, rfl⟩
  have hξ0 : 0 ≤ ξ := by rw [hξ]; positivity
  have hξg : ξ * g = X := by rw [hξ]; field_simp
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 * (X + 2 * Λ * ξ) / s := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hYs : s * Y = 2 * (X + 2 * Λ * ξ) := by rw [hY]; field_simp
  obtain ⟨U, hU⟩ : ∃ U, U = X / s := ⟨_, rfl⟩
  have hU0 : 0 ≤ U := by rw [hU]; positivity
  have hUs : s * U = X := by rw [hU]; field_simp
  have hbh : b * h ≤ 1 * h := mul_le_mul_of_nonneg_right hb1 hh0.le
  have hah : a * h ≤ 1 * h := mul_le_mul_of_nonneg_right ha1.le hh0.le
  have hbh2 : b * h ^ 2 ≤ 1 * h := mul_le_mul hb1 hh2 (by positivity) one_pos.le
  have hbξ : b * ξ ≤ 1 * ξ := mul_le_mul_of_nonneg_right hb1 hξ0
  have hsum : h * a + h * b = h := by rw [hb]; ring
  have k0 := mul_le_mul_of_nonneg_left hbh2 hΛ
  refine ⟨hpA, hpB, hp0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hb]; linarith
  · rw [← hb, ← hσB, ← hU]
    have h1 : s * U ≤ σB * (4 * h + U - 2 * h - 2 * h ^ 2 * b) :=
      mul_le_mul sB (by linarith) hU0 (by linarith)
    linarith
  · rw [← hb, ← hσA, ← ht]; linarith
  · rw [← hb, ← hσA, ← ht, ← hξ, eA, hsum]
    have := mul_le_mul_of_nonneg_left hZ hξ0
    linarith
  · rw [← hb, ← hσA, ← ht, ← hξ, ← hY, hsum]
    have h1 : s * Y ≤ σA * (4 * h + ξ + Y - 2 * h * a - ξ * b - h * b) :=
      mul_le_mul sA (by linarith) hY0 (by linarith)
    have h2 := mul_le_mul_of_nonneg_left ht2 hξ0
    linarith

/-- The sum for `odd A` with `|A| = ⌊a N⌋`. -/
theorem f_ge (hφ : StrictAdmissible φ) {a ρ Λ : ℝ} (hs : Slope φ ρ Λ) (hΛ0 : 0 ≤ Λ) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (haρ : a ≤ ρ) {N m : ℕ} (hN0 : (0 : ℝ) < N) (hm0 : 1 ≤ m) (hm1 : (m : ℝ) ≤ a * N)
    (hm2 : a * N < m + 1) : F φ a * N ^ 2 - (5 * φ 1 + 4 * Λ) * N ≤ 2 * f φ N m := by
  have φa0 := hφ.nonneg a ⟨ha0, ha1⟩
  have φb0 := hφ.nonneg (1 - a) ⟨by linarith, by linarith⟩
  have φa1 := mono hφ ha0 ha1 le_rfl
  have φb1 := mono hφ (sub_nonneg.2 ha1) (by linarith : 1 - a ≤ 1) le_rfl
  have haN : a * N ≤ N := by
    have := mul_le_mul_of_nonneg_right ha1 hN0.le
    linarith
  have haN0 : 0 ≤ a * N := mul_nonneg ha0 hN0.le
  have hm0R : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hmNR : (m : ℝ) ≤ N := hm1.trans haN
  -- the two values of `φ`
  have v1 : φ (1 - a) ≤ φ (((N : ℝ) - m) / N) := by
    refine mono hφ (by linarith) ?_ ?_
    · rw [le_div_iff₀ hN0]; linarith
    · rw [div_le_one hN0]; linarith
  have v2 : φ a - 2 * Λ / N ≤ φ (((m : ℝ) - 1) / N) := by
    have e : a - 2 / N ≤ ((m : ℝ) - 1) / N := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN0]; linarith
    have e0 : 0 ≤ ((m : ℝ) - 1) / N := div_nonneg (by linarith) hN0.le
    have e1 : ((m : ℝ) - 1) / N ≤ a := by rw [div_le_iff₀ hN0]; linarith
    have e2 := hs _ _ e0 e1 haρ
    have e3 := mul_le_mul_of_nonneg_left (by linarith : a - ((m : ℝ) - 1) / N ≤ 2 / N) hΛ0
    have e4 : 2 * Λ / N = Λ * (2 / N) := by ring
    linarith
  have c1 : a ^ 2 * N ^ 2 - 3 * N ≤ (m : ℝ) * (m - 1) := by
    rcases le_or_gt 2 (a * N) with h2 | h2
    · have := mul_le_mul (by linarith : a * N - 1 ≤ m) (by linarith : a * N - 2 ≤ m - 1)
        (by linarith) (by linarith)
      linarith
    · have h3 : 0 ≤ (m : ℝ) * (m - 1) := mul_nonneg (by linarith) (by linarith)
      have h4 : 0 ≤ a * N * (3 - a * N) := mul_nonneg haN0 (by linarith)
      linarith
  have c2 : a * (1 - a) * N ^ 2 - N ≤ (m : ℝ) * (N - m) := by
    have h2 : (m : ℝ) * ((1 - a) * N) ≤ m * (N - m) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : (a * N - 1) * ((1 - a) * N) ≤ m * ((1 - a) * N) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) hN0.le)
    linarith
  have c4 : 0 ≤ (m : ℝ) * (N - m) := mul_nonneg (by linarith) (by linarith)
  have c3 : (m : ℝ) * (N - m) ≤ N ^ 2 := by
    have := mul_le_mul hmNR (by linarith : (N : ℝ) - m ≤ N) (by linarith) hN0.le
    linarith
  have c5 : 0 ≤ (m : ℝ) * (m - 1) := mul_nonneg (by linarith) (by linarith)
  have d1 := (mul_le_mul_of_nonneg_right c1 φb0).trans (mul_le_mul_of_nonneg_left v1 c5)
  have d2 := (mul_le_mul_of_nonneg_left v2 c4)
  have d3 := mul_le_mul_of_nonneg_right c2 φa0
  have d4 := mul_le_mul_of_nonneg_right c3 (div_nonneg (by linarith) hN0.le : 0 ≤ 2 * Λ / N)
  have d5 : (N : ℝ) ^ 2 * (2 * Λ / N) = 2 * Λ * N := by field_simp
  have d6 := mul_le_mul_of_nonneg_left φb1 hN0.le
  have d7 := mul_le_mul_of_nonneg_left φa1 hN0.le
  unfold f F
  rw [Nat.cast_choose_two]
  linarith

/-- The best `odd A` has a sum of at least `n² M_φ / 2 - O(n)`. -/
theorem lower (hφ : StrictAdmissible φ) : ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ m, 1 ≤ m ∧ m ≤ N ∧
    (M φ - K / N) * N ^ 2 ≤ 2 * f φ N m := by
  have hM := M_pos hφ
  have hΦ := pos hφ one_pos le_rfl
  obtain ⟨c, hc⟩ : ∃ c, c = M φ / (6 * φ 1) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hΛ0 : 0 < φ 1 / c := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((6 * φ 1 + 2) / M φ)
  refine ⟨1 + (5 * φ 1 + 4 * (φ 1 / c)), by positivity, N₀, fun N hN => ?_⟩
  have hNR : (6 * φ 1 + 2) / M φ < N := hN₀.trans_le (by exact_mod_cast hN)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hNR
  rw [div_lt_iff₀ hM] at hNR
  obtain ⟨a, ha0, ha1, hF⟩ := exists_near (φ := φ) (e := 1 / N) (by positivity)
  have hF2 := F_le hφ ha0 ha1
  have hNinv : (1 : ℝ) / N * N = 1 := by field_simp
  have h1 : 1 / (N : ℝ) ≤ M φ / 2 := by rw [div_le_iff₀ hN0]; linarith
  have hac : a ≤ 1 - c := by
    have : c ≤ 1 - a := by rw [hc, div_le_iff₀ (by positivity)]; linarith
    linarith
  have hm1 : (⌊a * N⌋₊ : ℝ) ≤ a * N := Nat.floor_le (by positivity)
  have hm2 : a * N < ⌊a * N⌋₊ + 1 := Nat.lt_floor_add_one _
  have hm0 : 1 ≤ ⌊a * N⌋₊ := by
    by_contra hc
    have h0 : ⌊a * N⌋₊ = 0 := by omega
    rw [h0, Nat.cast_zero, zero_add] at hm2
    have φa0 := hφ.nonneg a ⟨ha0, ha1⟩
    have φb0 := hφ.nonneg (1 - a) ⟨by linarith, by linarith⟩
    have φa1 := mono hφ ha0 ha1 le_rfl
    have φb1 := mono hφ (sub_nonneg.2 ha1) (by linarith : 1 - a ≤ 1) le_rfl
    have h2 : F φ a ≤ 3 * a * φ 1 := by
      unfold F
      have e1 : a ^ 2 * φ (1 - a) ≤ a * φ 1 := mul_le_mul (by nlinarith) φb1 φb0 ha0
      have e2 : 2 * a * (1 - a) * φ a ≤ 2 * a * φ 1 :=
        mul_le_mul (by nlinarith) φa1 φa0 (by linarith)
      linarith
    have h3 := mul_lt_mul_of_pos_right (hF.trans_le h2) hN0
    have h4 := mul_lt_mul_of_pos_right hm2 hΦ
    rw [sub_mul, hNinv] at h3
    linarith
  have hmN : ⌊a * N⌋₊ ≤ N := by
    have : (⌊a * N⌋₊ : ℝ) ≤ N := hm1.trans (by nlinarith)
    exact_mod_cast this
  refine ⟨⌊a * N⌋₊, hm0, hmN, ?_⟩
  have h2 := f_ge hφ (fun s t h1 h2 h3 => slope_le hφ hc0 h1 h2 h3) hΛ0.le ha0 ha1 hac hN0 hm0 hm1 hm2
  have d8 := mul_lt_mul_of_pos_right hF (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)
  have d9 : (M φ - 1 / N) * (N : ℝ) ^ 2 = M φ * N ^ 2 - N := by field_simp
  have d10 : ∀ K : ℝ, (M φ - (1 + K) / N) * (N : ℝ) ^ 2 = M φ * N ^ 2 - (1 + K) * N := fun K => by
    field_simp
  rw [d10]
  linarith

section SumQ

variable {V : Type*} [Fintype V] [DecidableEq V]

local notation "n" => (Fintype.card V : ℝ)

/-- A lower bound for the sum of the contributions from the typical pairs. -/
theorem sum_codeg_inc (hφ : StrictAdmissible φ) (hn : 0 < n) (G : ThreeGraph V) (A : Finset V)
    {a γ κ lA lB Λ : ℝ} (ha : (A.card : ℝ) = a * n) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hγ : 2 / n ≤ γ)
    (hab : 2 * γ ≤ 1 - a) (hab' : 2 * γ ≤ a)
    (sA : ∀ s t, a - 2 * γ ≤ s → s ≤ t → t ≤ 1 → lA * (t - s) ≤ φ t - φ s)
    (sB : ∀ s t, 1 - a - 2 * γ ≤ s → s ≤ t → t ≤ 1 → lB * (t - s) ≤ φ t - φ s)
    (hlA : 0 ≤ lA ∧ lA ≤ Λ) (hlB : 0 ≤ lB ∧ lB ≤ Λ)
    (hnt : ((nontyp G (odd A) (γ * n)).card : ℝ) ≤ κ * n ^ 2) :
    (a ^ 2 * (1 - a) * lB + 2 * a ^ 2 * (1 - a) * lA - Λ * (6 * γ + 2 * κ)) * n ^ 2
      ≤ ∑ x, ∑ y, (G.codeg x y : ℝ) * inc φ n (G.codeg x y) := by
  set b := 1 - a with hb
  have hγ0 : 0 ≤ γ := le_trans (by positivity) hγ
  have hγn : 2 ≤ γ * n := by rwa [div_le_iff₀ hn] at hγ
  have hΛ : 0 ≤ Λ := hlA.1.trans hlA.2
  have hinc0 : ∀ x y, 0 ≤ (G.codeg x y : ℝ) * inc φ n (G.codeg x y) := fun x y => by
    rcases Nat.eq_zero_or_pos (G.codeg x y) with h0 | h0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ G.codeg x y := by exact_mod_cast h0
      refine mul_nonneg (by linarith) (sub_nonneg.2 (mono hφ (div_nonneg (by linarith) hn.le) ?_ ?_))
      · gcongr; linarith
      · exact (div_le_one hn).2 (codeg_le_card G x y)
  -- one pair with a large codegree
  have hone : ∀ (t l : ℝ) (x y : V), 0 ≤ l → 0 ≤ t - 2 * γ →
      (∀ s r, t - 2 * γ ≤ s → s ≤ r → r ≤ 1 → l * (r - s) ≤ φ r - φ s) →
      (t * n - 1 - γ * n ≤ G.codeg x y) → (t - 2 * γ) * l ≤ (G.codeg x y : ℝ) * inc φ n (G.codeg x y) := by
    intro t l x y hl ht0 hsl hd
    have h1 := hsl (((G.codeg x y : ℝ) - 1) / n) ((G.codeg x y : ℝ) / n)
      (by rw [le_div_iff₀ hn]; linarith) (by gcongr; linarith) ((div_le_one hn).2 (codeg_le_card G x y))
    have h2 : (G.codeg x y : ℝ) / n - ((G.codeg x y : ℝ) - 1) / n = 1 / n := by ring
    rw [h2] at h1
    have h3 : (t - 2 * γ) * n ≤ G.codeg x y := by linarith
    calc (t - 2 * γ) * l = (t - 2 * γ) * n * (l * (1 / n)) := by field_simp
      _ ≤ _ := mul_le_mul h3 h1 (by positivity) (Nat.cast_nonneg _)
  -- the codegree of a typical pair
  have hcod : ∀ x y, (x, y) ∉ nontyp G (odd A) (γ * n) →
      ((odd A).codeg x y : ℝ) - γ * n ≤ G.codeg x y := by
    intro x y hxy
    have hm : ((mis G (odd A) x y).card : ℝ) ≤ γ * n := by
      by_contra hc
      exact hxy (mem_filter.2 ⟨mem_univ _, not_le.1 hc⟩)
    have h1 : (odd A).codeg x y ≤ G.codeg x y + (mis G (odd A) x y).card := by
      unfold ThreeGraph.codeg
      refine (Finset.card_le_card fun z hz => ?_).trans (Finset.card_union_le _ _)
      rw [mem_union, mem_nbhd, mem_mis]
      rw [mem_nbhd] at hz
      tauto
    have h1' : ((odd A).codeg x y : ℝ) ≤ G.codeg x y + (mis G (odd A) x y).card := by exact_mod_cast h1
    linarith
  set T := nontyp G (odd A) (γ * n) with hT
  -- typical pairs in `A` and between `A` and its complement
  have hS1 : (((KA A \ T).card : ℝ)) * ((b - 2 * γ) * lB)
      ≤ ∑ p ∈ KA A \ T, (G.codeg p.1 p.2 : ℝ) * inc φ n (G.codeg p.1 p.2) := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun p hp => ?_
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hp
    simp only [KA, mem_filter, mem_univ, true_and] at h1
    refine hone b lB _ _ hlB.1 (by linarith) sB ?_
    have h3 := hcod p.1 p.2 h2
    rw [ThreeGraph.codeg, odd_in_in A h1.1 h1.2.1 h1.2.2, card_compl_real, ha] at h3
    have : b * n = n - a * n := by rw [hb]; ring
    linarith
  have hS2 : (((KAB A \ T).card : ℝ)) * ((a - 2 * γ) * lA)
      ≤ ∑ p ∈ KAB A \ T, (G.codeg p.1 p.2 : ℝ) * inc φ n (G.codeg p.1 p.2) := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun p hp => ?_
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hp
    simp only [KAB, mem_filter, mem_univ, true_and] at h1
    refine hone a lA _ _ hlA.1 (by linarith) sA ?_
    have h3 := hcod p.1 p.2 h2
    have h4 : ((odd A).codeg p.1 p.2 : ℝ) = A.card - 1 := by
      rcases h1 with h1 | h1
      · rw [ThreeGraph.codeg, odd_in_out A h1.1 h1.2, card_erase_real h1.1]
      · rw [codeg_comm, ThreeGraph.codeg, odd_in_out A h1.2 h1.1, card_erase_real h1.2]
    rw [h4, ha] at h3
    linarith
  have hsum : ∑ p ∈ KA A \ T, (G.codeg p.1 p.2 : ℝ) * inc φ n (G.codeg p.1 p.2)
      + ∑ p ∈ KAB A \ T, (G.codeg p.1 p.2 : ℝ) * inc φ n (G.codeg p.1 p.2)
      ≤ ∑ x, ∑ y, (G.codeg x y : ℝ) * inc φ n (G.codeg x y) := by
    rw [← Finset.sum_union]
    · rw [← Fintype.sum_prod_type (f := fun p : V × V => (G.codeg p.1 p.2 : ℝ) * inc φ n (G.codeg p.1 p.2))]
      exact Finset.sum_le_univ_sum_of_nonneg fun p => hinc0 p.1 p.2
    · exact Finset.disjoint_of_subset_left sdiff_subset
        (Finset.disjoint_of_subset_right sdiff_subset (disjoint_KA_KAB A))
  have hcard : ∀ S : Finset (V × V), (S.card : ℝ) - κ * n ^ 2 ≤ ((S \ T).card : ℝ) := fun S => by
    have h1 : S.card ≤ (S \ T).card + T.card := by
      rw [← Finset.card_sdiff_add_card_inter S T]
      exact Nat.add_le_add_left (Finset.card_le_card inter_subset_right) _
    have h2 : (S.card : ℝ) ≤ (S \ T).card + T.card := by exact_mod_cast h1
    linarith
  have hc1 := hcard (KA A)
  have hc2 := hcard (KAB A)
  rw [card_KA, ha] at hc1
  rw [card_KAB, ha] at hc2
  have hb1 : b ≤ 1 := by linarith
  have hn2 : 0 < n ^ 2 := by positivity
  have hκ0 : 0 ≤ κ := nonneg_of_mul_nonneg_left (le_trans (Nat.cast_nonneg _) hnt) hn2
  -- both products
  have hanγ : a * n ≤ γ * n ^ 2 := by nlinarith
  have e1 : (a ^ 2 * b * lB - Λ * (3 * γ + κ)) * n ^ 2 ≤ (KA A \ T).card * ((b - 2 * γ) * lB) := by
    have h1 : (a ^ 2 - γ - κ) * n ^ 2 * ((b - 2 * γ) * lB) ≤ (KA A \ T).card * ((b - 2 * γ) * lB) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg (by linarith) hlB.1)
    refine le_trans ?_ h1
    have h2 : a ^ 2 * b * lB - Λ * (3 * γ + κ) ≤ (a ^ 2 - γ - κ) * ((b - 2 * γ) * lB) := by
      have t1 : a ^ 2 * (2 * γ * lB) ≤ 1 * (2 * γ * Λ) :=
        mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_left hlB.2 (by linarith))
          (mul_nonneg (by linarith) hlB.1) one_pos.le
      have t2 : (γ + κ) * ((b - 2 * γ) * lB) ≤ (γ + κ) * (1 * Λ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hlB.2 hlB.1 one_pos.le) (by linarith)
      linarith
    have := mul_le_mul_of_nonneg_right h2 hn2.le
    linarith
  have e2 : (2 * a ^ 2 * b * lA - Λ * (3 * γ + κ)) * n ^ 2 ≤ (KAB A \ T).card * ((a - 2 * γ) * lA) := by
    have h1 : (2 * a * b - κ) * n ^ 2 * ((a - 2 * γ) * lA) ≤ (KAB A \ T).card * ((a - 2 * γ) * lA) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by linarith) hlA.1)
      have : 2 * (a * n) * (n - a * n) = 2 * a * b * n ^ 2 := by rw [hb]; ring
      linarith
    refine le_trans ?_ h1
    have h2 : 2 * a ^ 2 * b * lA - Λ * (3 * γ + κ) ≤ (2 * a * b - κ) * ((a - 2 * γ) * lA) := by
      have t1 : 2 * a * b * (2 * γ * lA) ≤ 1 / 2 * (2 * γ * Λ) :=
        mul_le_mul (by rw [hb]; nlinarith [sq_nonneg (2 * a - 1)]) (mul_le_mul_of_nonneg_left hlA.2 (by linarith))
          (mul_nonneg (by linarith) hlA.1) (by norm_num)
      have t2 : κ * ((a - 2 * γ) * lA) ≤ κ * (1 * Λ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hlA.2 hlA.1 one_pos.le) hκ0
      have t3 : 0 ≤ Λ * γ := mul_nonneg hΛ hγ0
      linarith
    have := mul_le_mul_of_nonneg_right h2 hn2.le
    linarith
  linarith

end SumQ

end Three.Exact
