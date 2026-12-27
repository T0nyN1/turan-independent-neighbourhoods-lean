import Powers.Main.Sums

/-!
# Part Main: the vertices with a large neighbourhood, parts (a) and (d) of the main inequality

The set `large G A c` is `B_L` for `c = ξ n`. Instead of the families `𝒪_L` and `𝒪_S` of the paper we use all sets of odd type that meet
`B_L`, and all sets of odd type that do not.
-/

namespace Powers

open Finset

set_option linter.unusedSectionVars false

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- `B_L`: the vertices `v` outside `A` for which some edge `e ∋ v` has at least `c` vertices of `A` in the neighbourhood of `e \ {v}`. -/
noncomputable def large (G : KGraph k V) (A : Finset V) (c : ℝ) : Finset V :=
  (univ \ A).filter fun v => ∃ e ∈ G.edges, v ∈ e ∧ c ≤ ((G.nbhd (e.erase v) ∩ A).card : ℝ)

theorem mem_large {G : KGraph k V} {A : Finset V} {c : ℝ} {v : V} :
    v ∈ large G A c ↔ v ∉ A ∧ ∃ e ∈ G.edges, v ∈ e ∧ c ≤ ((G.nbhd (e.erase v) ∩ A).card : ℝ) := by
  simp [large]

theorem large_sub (G : KGraph k V) (A : Finset V) (c : ℝ) : large G A c ⊆ univ \ A := filter_subset _ _

/-- The losses of the sets inside `A`. -/
noncomputable def lossIn (G : KGraph k V) (A : Finset V) (p : ℝ) : ℝ :=
  ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter (fun T => typ A T = 0), (((univ \ A).card : ℝ) ^ p - ((G.nbhd T).card : ℝ) ^ p)

/-- The losses of the sets of odd type that meet `X`. -/
noncomputable def lossMeet (G : KGraph k V) (A : Finset V) (p : ℝ) (X : Finset V) : ℝ :=
  ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter (fun T => Odd (typ A T) ∧ ¬ Disjoint T X),
    ((A.card : ℝ) ^ p - ((G.nbhd T).card : ℝ) ^ p)

/-- The losses of the sets of odd type that do not meet `X`. -/
noncomputable def lossAvoid (G : KGraph k V) (A : Finset V) (p : ℝ) (X : Finset V) : ℝ :=
  ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter (fun T => Odd (typ A T) ∧ Disjoint T X),
    ((A.card : ℝ) ^ p - ((G.nbhd T).card : ℝ) ^ p)

theorem loss_eq (hk : 2 ≤ k) (G : KGraph k V) (A : Finset V) (p : ℝ) (X : Finset V) :
    loss G A p = lossIn G A p + lossMeet G A p X + lossAvoid G A p X := by
  unfold loss lossIn lossMeet lossAvoid
  rw [sum_filter, sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  by_cases h0 : typ A T = 0
  · have h1 : ¬ Odd (typ A T) := by rw [h0]; decide
    simp [h0, target_zero hk h0]
  · by_cases h1 : Odd (typ A T)
    · by_cases h2 : Disjoint T X
      · simp [h0, h1, h2, target_odd h1]
      · simp [h0, h1, h2, target_odd h1]
    · simp [h0, h1]

variable {G : KGraph k V} {A : Finset V}

theorem Setup.odd_term_nonneg (h : Setup G A) {p : ℝ} (hp : 0 ≤ p) {T : Finset V} (hT : T.card + 1 = k) :
    0 ≤ (A.card : ℝ) ^ p - ((G.nbhd T).card : ℝ) ^ p := by
  rw [sub_nonneg]
  exact Real.rpow_le_rpow (by positivity) (h.codeg_le hT) hp

theorem Setup.lossMeet_nonneg (h : Setup G A) (hk : 1 ≤ k) {p : ℝ} (hp : 0 ≤ p) (X : Finset V) : 0 ≤ lossMeet G A p X :=
  sum_nonneg fun _ hT => h.odd_term_nonneg hp ((mem_sets hk).1 (mem_filter.1 hT).1)

theorem Setup.lossAvoid_nonneg (h : Setup G A) (hk : 1 ≤ k) {p : ℝ} (hp : 0 ≤ p) (X : Finset V) : 0 ≤ lossAvoid G A p X :=
  sum_nonneg fun _ hT => h.odd_term_nonneg hp ((mem_sets hk).1 (mem_filter.1 hT).1)

theorem Setup.lossIn_nonneg (h : Setup G A) (hk : 2 ≤ k) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ lossIn G A p := by
  refine sum_nonneg fun T hT => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hT
  rw [sub_nonneg]
  exact Real.rpow_le_rpow (by positivity) (h.codeg_le_compl ((mem_sets (by omega)).1 h1) (typ_eq_zero.1 h2)) hp

/-! ## Part (d) -/

/-- Part (d): every vertex of `B_L` forces a loss. -/
theorem Setup.partD (h : Setup G A) (hk : 3 ≤ k) {p : ℝ} (hp : 0 ≤ p) {c : ℝ} (hc : c ≤ Fintype.card V)
    (hcA : (Fintype.card V : ℝ) - c ≤ A.card) :
    ((large G A c).card : ℝ) * ((⌈c⌉₊.choose (k - 2) : ℝ) * ((A.card : ℝ) ^ p - ((Fintype.card V : ℝ) - c) ^ p)) ≤
      lossMeet G A p (large G A c) := by
  have hw : 0 ≤ (A.card : ℝ) ^ p - ((Fintype.card V : ℝ) - c) ^ p := by
    rw [sub_nonneg]
    exact Real.rpow_le_rpow (by linarith) hcA hp
  have hX : ∀ v ∈ large G A c, ∃ X : Finset V, X ⊆ A ∧ ⌈c⌉₊ ≤ X.card ∧
      ∀ S ⊆ X, S.card = k - 2 → ((G.nbhd (insert v S)).card : ℝ) ≤ Fintype.card V - c := by
    intro v hv
    obtain ⟨hvA, e, he, hve, hce⟩ := mem_large.1 hv
    refine ⟨G.nbhd (e.erase v) ∩ A, inter_subset_right, Nat.ceil_le.2 hce, fun S hS hSc => ?_⟩
    have h1 : (e.erase v).card + 1 = k := by rw [card_erase_add_one hve, G.card_eq e he]
    have h2 : v ∉ S := fun h' => hvA (mem_inter.1 (hS h')).2
    have h3 : (insert v S).card + 1 = k := by rw [card_insert_of_notMem h2]; omega
    have h4 : insert v S ⊆ G.nbhd (e.erase v) := by
      intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · rw [mem_nbhd, insert_erase hve]; exact he
      · exact (mem_inter.1 (hS hw)).1
    have h5 : ((G.nbhd (insert v S)).card : ℝ) + (G.nbhd (e.erase v)).card ≤ Fintype.card V := by
      exact_mod_cast codeg_add_le h.indep h1 h3 h4
    have h6 : ((G.nbhd (e.erase v) ∩ A).card : ℝ) ≤ (G.nbhd (e.erase v)).card := by exact_mod_cast card_le_card inter_subset_left
    linarith
  choose! X hXA hXc hXd using hX
  set O : Finset (Finset V) := ((large G A c).sigma fun v => (X v).powersetCard (k - 2)).image fun q => insert q.1 q.2 with hO
  have hvA : ∀ v ∈ large G A c, v ∉ A := fun v hv => (mem_large.1 hv).1
  have hcard : O.card = ∑ v ∈ large G A c, (X v).card.choose (k - 2) := by
    rw [hO, card_image_of_injOn, card_sigma]
    · exact sum_congr rfl fun v _ => card_powersetCard _ _
    · rintro ⟨v, S⟩ hq ⟨v', S'⟩ hq' heq
      obtain ⟨hv, hS⟩ := mem_sigma.1 hq
      obtain ⟨hv', hS'⟩ := mem_sigma.1 hq'
      dsimp only at hv hS hv' hS' heq
      have hSA : S ⊆ A := ((mem_powersetCard.1 hS).1).trans (hXA v hv)
      have hSA' : S' ⊆ A := ((mem_powersetCard.1 hS').1).trans (hXA v' hv')
      have h1 : v = v' := by
        have h2 : v ∈ insert v' S' := heq ▸ mem_insert_self v S
        rcases mem_insert.1 h2 with h2 | h2
        · exact h2
        · exact absurd (hSA' h2) (hvA v hv)
      subst h1
      have h2 : S = S' := by
        rw [← erase_insert (fun h' => hvA v hv (hSA h')), heq, erase_insert (fun h' => hvA v hv (hSA' h'))]
      rw [h2]
  have hsub : O ⊆ ((univ : Finset V).powersetCard (k - 1)).filter (fun T => Odd (typ A T) ∧ ¬ Disjoint T (large G A c)) := by
    intro T hT
    obtain ⟨⟨v, S⟩, hq, rfl⟩ := mem_image.1 hT
    obtain ⟨hv, hS⟩ := mem_sigma.1 hq
    dsimp only at hv hS ⊢
    obtain ⟨hS1, hS2⟩ := mem_powersetCard.1 hS
    have hSA : S ⊆ A := hS1.trans (hXA v hv)
    refine mem_filter.2 ⟨(mem_sets (by omega)).2 ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem fun h' => hvA v hv (hSA h')]; omega
    · rw [typ_insert_notMem (hvA v hv) hSA]; decide
    · exact not_disjoint_iff.2 ⟨v, mem_insert_self _ _, hv⟩
  have h1 : O.card • ((A.card : ℝ) ^ p - ((Fintype.card V : ℝ) - c) ^ p) ≤
      ∑ T ∈ O, ((A.card : ℝ) ^ p - ((G.nbhd T).card : ℝ) ^ p) := by
    refine card_nsmul_le_sum _ _ _ fun T hT => ?_
    obtain ⟨⟨v, S⟩, hq, rfl⟩ := mem_image.1 hT
    obtain ⟨hv, hS⟩ := mem_sigma.1 hq
    obtain ⟨hS1, hS2⟩ := mem_powersetCard.1 hS
    exact sub_le_sub_left (Real.rpow_le_rpow (by positivity) (hXd v hv S hS1 hS2) hp) _
  have h2 : ∑ T ∈ O, ((A.card : ℝ) ^ p - ((G.nbhd T).card : ℝ) ^ p) ≤ lossMeet G A p (large G A c) :=
    sum_le_sum_of_subset_of_nonneg hsub fun T hT _ => h.odd_term_nonneg hp ((mem_sets (by omega)).1 (mem_filter.1 hT).1)
  have h3 : (large G A c).card * ⌈c⌉₊.choose (k - 2) ≤ O.card := by
    rw [hcard, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun v hv => Nat.choose_le_choose _ (hXc v hv)
  have h4 : ((large G A c).card : ℝ) * (⌈c⌉₊.choose (k - 2) : ℝ) ≤ O.card := by exact_mod_cast h3
  calc _ = ((large G A c).card : ℝ) * (⌈c⌉₊.choose (k - 2) : ℝ) * ((A.card : ℝ) ^ p - ((Fintype.card V : ℝ) - c) ^ p) := by ring
    _ ≤ O.card * ((A.card : ℝ) ^ p - ((Fintype.card V : ℝ) - c) ^ p) := mul_le_mul_of_nonneg_right h4 hw
    _ ≤ _ := by rw [← nsmul_eq_mul]; exact h1.trans h2

/-! ## Part (a) -/

/-- The number of sets of even type that contain a given vertex outside `A`. -/
theorem card_even_contain_le (A : Finset V) (hk : 2 ≤ k) {v : V} (hv : v ∉ A) :
    ((((univ : Finset V).powersetCard (k - 1)).filter fun T => v ∈ T ∧ Even (typ A T)).card : ℝ) ≤
      (1 - (2 * ratio A - 1) ^ (k - 2)) / 2 / (k - 2).factorial * (Fintype.card V : ℝ) ^ (k - 2) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
  have hV : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  have h1 := card_contain_le A r hv (fun j => Even j)
  have h2 := sum_typ_le A hV r (fun j => if Odd j then 1 else 0) (fun j => by split_ifs <;> norm_num)
  rw [sum_odd_eq] at h2
  have h3 : ((((univ : Finset V).powersetCard r).filter fun T => Even (typ A T + 1)).card : ℝ) =
      ∑ T ∈ (univ : Finset V).powersetCard r, if Odd (typ A T) then (1 : ℝ) else 0 := by
    rw [sum_boole]
    congr 2
    refine filter_congr fun T _ => ?_
    rw [Nat.even_add_one, Nat.not_even_iff_odd]
  calc _ ≤ ((((univ : Finset V).powersetCard r).filter fun T => Even (typ A T + 1)).card : ℝ) := by exact_mod_cast h1
    _ ≤ _ := by rw [h3]; exact h2

/-- The excess of the sets that meet `X ⊆ V \ A`. -/
theorem Setup.excess_meet_le (h : Setup G A) (hk : 2 ≤ k) {p : ℝ} (hp : 0 ≤ p) {X : Finset V} (hX : X ⊆ univ \ A) :
    ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter (fun T => (2 ≤ typ A T ∧ Even (typ A T)) ∧ ¬ Disjoint T X),
        Max.max 0 (((G.nbhd T).card : ℝ) ^ p - (target k A T : ℝ) ^ p) ≤
      X.card * ((1 - (2 * ratio A - 1) ^ (k - 2)) / 2 / (k - 2).factorial * (Fintype.card V : ℝ) ^ (k - 2)) * (A.card : ℝ) ^ p := by
  have h1 : ((univ : Finset V).powersetCard (k - 1)).filter (fun T => (2 ≤ typ A T ∧ Even (typ A T)) ∧ ¬ Disjoint T X) ⊆
      X.biUnion fun v => ((univ : Finset V).powersetCard (k - 1)).filter fun T => v ∈ T ∧ Even (typ A T) := by
    intro T hT
    obtain ⟨h1, ⟨_, h2⟩, h3⟩ := mem_filter.1 hT
    obtain ⟨v, hv, hvX⟩ := not_disjoint_iff.1 h3
    exact mem_biUnion.2 ⟨v, hvX, mem_filter.2 ⟨h1, hv, h2⟩⟩
  have h2 : ((((univ : Finset V).powersetCard (k - 1)).filter
      (fun T => (2 ≤ typ A T ∧ Even (typ A T)) ∧ ¬ Disjoint T X)).card : ℝ) ≤
      X.card * ((1 - (2 * ratio A - 1) ^ (k - 2)) / 2 / (k - 2).factorial * (Fintype.card V : ℝ) ^ (k - 2)) := by
    calc _ ≤ ((X.biUnion fun v => ((univ : Finset V).powersetCard (k - 1)).filter fun T => v ∈ T ∧ Even (typ A T)).card : ℝ) := by
          exact_mod_cast card_le_card h1
      _ ≤ ((∑ v ∈ X, (((univ : Finset V).powersetCard (k - 1)).filter fun T => v ∈ T ∧ Even (typ A T)).card : ℕ) : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ X.card • ((1 - (2 * ratio A - 1) ^ (k - 2)) / 2 / (k - 2).factorial * (Fintype.card V : ℝ) ^ (k - 2)) := by
          rw [Nat.cast_sum]
          exact sum_le_card_nsmul _ _ _ fun v hv => card_even_contain_le A hk (mem_sdiff.1 (hX hv)).2
      _ = _ := nsmul_eq_mul _ _
  have h3 := sum_le_card_nsmul (((univ : Finset V).powersetCard (k - 1)).filter
    (fun T => (2 ≤ typ A T ∧ Even (typ A T)) ∧ ¬ Disjoint T X))
    (fun T => Max.max 0 (((G.nbhd T).card : ℝ) ^ p - (target k A T : ℝ) ^ p)) ((A.card : ℝ) ^ p) (fun T hT => by
      have hT' : T.card + 1 = k := (mem_sets (by omega)).1 (mem_filter.1 hT).1
      have h4 : (0 : ℝ) ≤ (target k A T : ℝ) ^ p := by positivity
      have h5 : ((G.nbhd T).card : ℝ) ^ p ≤ (A.card : ℝ) ^ p := Real.rpow_le_rpow (by positivity) (h.codeg_le hT') hp
      exact max_le (by positivity) (by linarith))
  rw [nsmul_eq_mul] at h3
  exact h3.trans (mul_le_mul_of_nonneg_right h2 (by positivity))

/-- The number `θ₁` in terms of `D`. -/
theorem θ₁_mul (hV : 0 < Fintype.card V) {p ξ : ℝ} (hp : 0 < p) (hA : 0 < ratio A) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hξ : 1 - ratio A < ξ) :
    θ₁ k p (ratio A) ξ * ((ξ * Fintype.card V) ^ (k - 2) * ((A.card : ℝ) ^ p - ((1 - ξ) * Fintype.card V) ^ p)) =
      (1 - (2 * ratio A - 1) ^ (k - 2)) / 2 * (Fintype.card V : ℝ) ^ (k - 2) * (A.card : ℝ) ^ p := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have h1 : ((1 - ξ) / ratio A) ^ p < 1 := by
    refine Real.rpow_lt_one (div_nonneg (by linarith) hA.le) ?_ hp
    rw [div_lt_one hA]; linarith
  have h2 : (A.card : ℝ) ^ p - ((1 - ξ) * Fintype.card V) ^ p = (A.card : ℝ) ^ p * (1 - ((1 - ξ) / ratio A) ^ p) := by
    have h3 : (1 - ξ) * Fintype.card V = ((1 - ξ) / ratio A) * A.card := by
      rw [card_eq_ratio A hV]; field_simp
    rw [h3, Real.mul_rpow (div_nonneg (by linarith) hA.le) (by positivity)]
    ring
  rw [h2]
  unfold θ₁
  have h4 : (1 - ((1 - ξ) / ratio A) ^ p) ≠ 0 := by linarith
  have h5 : ξ ^ (k - 2) ≠ 0 := by positivity
  rw [mul_pow]
  field_simp

theorem θ₁_nonneg {p a ξ : ℝ} (hp : 0 < p) (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hξ : 1 - a < ξ) :
    0 ≤ θ₁ k p a ξ := by
  have h1 : ((1 - ξ) / a) ^ p < 1 := by
    refine Real.rpow_lt_one (div_nonneg (by linarith) (by linarith)) ?_ hp
    rw [div_lt_one (by linarith)]; linarith
  have h2 : (2 * a - 1) ^ (k - 2) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h3 : 0 < ξ ^ (k - 2) := by positivity
  unfold θ₁
  exact div_nonneg (by linarith) (mul_nonneg h3.le (by linarith))

/-- Part (a). -/
theorem Setup.partA (h : Setup G A) (hk : 3 ≤ k) {p ξ : ℝ} (hp : 0 < p) (ha : 1 / 2 ≤ ratio A) (hξ1 : ξ ≤ 1)
    (hξ : 1 - ratio A < ξ) :
    ∑ T ∈ ((univ : Finset V).powersetCard (k - 1)).filter
        (fun T => (2 ≤ typ A T ∧ Even (typ A T)) ∧ ¬ Disjoint T (large G A (ξ * Fintype.card V))),
        Max.max 0 (((G.nbhd T).card : ℝ) ^ p - (target k A T : ℝ) ^ p) ≤
      θ₁ k p (ratio A) ξ * (lossMeet G A p (large G A (ξ * Fintype.card V)) + (k : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ ((k : ℝ) - 2 + p)) := by
  have hV := h.card_V
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have hA1 := ratio_le_one A
  have hξ0 : 0 < ξ := by linarith
  have hDn : (A.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ A
  have hXn : ((large G A (ξ * Fintype.card V)).card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  set X := large G A (ξ * n) with hXdef
  set w : ℝ := (A.card : ℝ) ^ p - ((1 - ξ) * n) ^ p with hw
  have hcA : (1 - ξ) * n ≤ A.card := by
    rw [card_eq_ratio A hV]
    exact mul_le_mul_of_nonneg_right (by linarith) hn.le
  have h1ξ : 0 ≤ (1 - ξ) * n := mul_nonneg (by linarith) hn.le
  have hw0 : 0 ≤ w := by
    rw [hw, sub_nonneg]
    exact Real.rpow_le_rpow h1ξ hcA hp.le
  have hw1 : w ≤ n ^ p := by
    have h1 : 0 ≤ ((1 - ξ) * n) ^ p := by positivity
    have h2 : (A.card : ℝ) ^ p ≤ n ^ p := Real.rpow_le_rpow (by positivity) hDn hp.le
    linarith
  have hθ : 0 ≤ θ₁ k p (ratio A) ξ := θ₁_nonneg hp ha hA1 hξ0 hξ1 hξ
  have h1 := h.excess_meet_le (by omega) hp.le (large_sub G A (ξ * n))
  have h2 := θ₁_mul (k := k) hV hp h.ratio_pos hξ0 hξ1 hξ
  have hcn : n - ξ * n = (1 - ξ) * n := by ring
  have h3 := h.partD hk hp.le (c := ξ * n) (by nlinarith) (by rw [hcn]; exact hcA)
  rw [← hndef, hcn] at h3
  have hceil : ⌈ξ * n⌉₊ ≤ Fintype.card V := Nat.ceil_le.2 (by nlinarith)
  have h4 := choose_ge (r := k - 2) hceil (by omega)
  have h5 : ((ξ * n) ^ (k - 2) - (((k - 2 : ℕ) : ℝ)) ^ 2 * n ^ (k - 2 - 1)) / (k - 2).factorial ≤ (⌈ξ * n⌉₊.choose (k - 2) : ℝ) := by
    refine le_trans ?_ h4
    have h6 : (ξ * n) ^ (k - 2) ≤ (⌈ξ * n⌉₊ : ℝ) ^ (k - 2) := pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
    gcongr
  have hf : (1 : ℝ) ≤ (k - 2).factorial := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
  -- the error term
  have h7 : (X.card : ℝ) * ((((k - 2 : ℕ) : ℝ)) ^ 2 * n ^ (k - 2 - 1) / (k - 2).factorial * w) ≤ (k : ℝ) ^ 2 * n ^ ((k : ℝ) - 2 + p) := by
    have h8 : (((k - 2 : ℕ) : ℝ)) ^ 2 ≤ (k : ℝ) ^ 2 := by
      have : ((k - 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le _ _
      gcongr
    have h9 : (((k - 2 : ℕ) : ℝ)) ^ 2 * n ^ (k - 2 - 1) / (k - 2).factorial ≤ (k : ℝ) ^ 2 * n ^ (k - 2 - 1) :=
      (div_le_self (by positivity) hf).trans (by gcongr)
    calc _ ≤ n * ((k : ℝ) ^ 2 * n ^ (k - 2 - 1) * n ^ p) := by gcongr
      _ = (k : ℝ) ^ 2 * (n ^ (k - 2 - 1 + 1) * n ^ p) := by rw [pow_succ]; ring
      _ = _ := by rw [show k - 2 - 1 + 1 = k - 2 by omega, hndef, pow_mul_rpow' hV (by omega)]
  have h10 : (X.card : ℝ) * ((ξ * n) ^ (k - 2) / (k - 2).factorial * w) ≤ lossMeet G A p X + (k : ℝ) ^ 2 * n ^ ((k : ℝ) - 2 + p) := by
    have h11 : (X.card : ℝ) * (((ξ * n) ^ (k - 2) - (((k - 2 : ℕ) : ℝ)) ^ 2 * n ^ (k - 2 - 1)) / (k - 2).factorial * w) ≤
        lossMeet G A p X := le_trans (by gcongr) h3
    have h12 : (X.card : ℝ) * ((ξ * n) ^ (k - 2) / (k - 2).factorial * w) =
        (X.card : ℝ) * (((ξ * n) ^ (k - 2) - (((k - 2 : ℕ) : ℝ)) ^ 2 * n ^ (k - 2 - 1)) / (k - 2).factorial * w) +
          (X.card : ℝ) * ((((k - 2 : ℕ) : ℝ)) ^ 2 * n ^ (k - 2 - 1) / (k - 2).factorial * w) := by ring
    linarith
  refine h1.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h10 hθ))
  have hf0 : ((k - 2).factorial : ℝ) ≠ 0 := by positivity
  calc _ = (X.card : ℝ) / (k - 2).factorial * ((1 - (2 * ratio A - 1) ^ (k - 2)) / 2 * n ^ (k - 2) * (A.card : ℝ) ^ p) := by ring
    _ = _ := by rw [← h2]; ring

end Powers
