import Powers.Steps
import Powers.More
import Powers.Hinge.Vertex

/-!
# 4-graphs: all convex functions when the largest codegree is at least `0.722 n`

The hinge inequality and the bound for convex functions are proved without error term (`Hinges.hinge_exact`, `convexFour_exact`,
`powersFour_exact`).
-/

namespace Powers

open Finset

namespace Hinges

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem insert_nbhd_empty (G : KGraph 4 V) {T : Finset V} (hT : T.card < 3) : G.nbhd T = ∅ := by
  refine eq_empty_of_forall_notMem fun v hv => ?_
  have h1 := G.card_eq _ (mem_nbhd.1 hv)
  have h2 := card_insert_le v T
  omega

/-- The neighbourhoods of a 4-graph as functions of ordered triples. -/
theorem nb_of {G : KGraph 4 V} {A : Finset V} (h : Setup G A) : Nb (fun x y z => G.nbhd {x, y, z}) A := by
  have ins : ∀ {w x y z : V}, w ∈ G.nbhd {x, y, z} → x ∈ G.nbhd {w, y, z} := fun {w x y z} hw => by
    rw [mem_nbhd] at hw ⊢
    rwa [insert_comm]
  have small : ∀ p q r : V, ({p, q, r} : Finset V).card + 1 = 4 ∨ G.nbhd {p, q, r} = ∅ := fun p q r => by
    rcases (card_le_three (a := p) (b := q) (c := r)).lt_or_eq with h1 | h1
    · exact Or.inr (insert_nbhd_empty G h1)
    · exact Or.inl (by omega)
  have dj : ∀ {x y z p q r : V}, p ∈ G.nbhd {x, y, z} → q ∈ G.nbhd {x, y, z} → r ∈ G.nbhd {x, y, z} →
      Disjoint (G.nbhd {p, q, r}) (G.nbhd {x, y, z}) := fun {x y z p q r} hp hq hr => by
    rcases small x y z with h1 | h1
    · rcases small p q r with h2 | h2
      · refine nbhd_disjoint h.indep h1 h2 fun w hw => ?_
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      · rw [h2]; exact disjoint_empty_left _
    · rw [h1]; exact disjoint_empty_right _
  refine ⟨fun x y z => by rw [insert_comm], fun x y z => by rw [pair_comm], ins, dj, fun x y z => ?_, fun {x y z} hx hy hz => ?_⟩
  · rcases small x y z with h1 | h1
    · exact h.max _ h1
    · rw [h1]; exact Nat.zero_le _
  · obtain ⟨T, hT, hA⟩ := h.nbhd
    rcases small x y z with h2 | h2
    · rw [← hA]
      refine nbhd_disjoint h.indep hT h2 fun w hw => ?_
      rw [hA]
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    · rw [h2]; exact disjoint_empty_left _

/-- Every set with `r + 1` elements is counted once for each of its elements. -/
theorem sum_insert_all (r : ℕ) (f : Finset V → ℝ) :
    ∑ T ∈ (univ : Finset V).powersetCard r, ∑ v ∈ Tᶜ, f (insert v T) = (r + 1) * ∑ T ∈ (univ : Finset V).powersetCard (r + 1), f T := by
  let K : KGraph (r + 1) V := ⟨(univ : Finset V).powersetCard (r + 1), fun e he => (mem_powersetCard.1 he).2⟩
  have h1 := sum_nbhd K (Nat.le_add_left 1 r) fun T v => f (insert v T)
  have h2 : ∀ T ∈ (univ : Finset V).powersetCard r, K.nbhd T = Tᶜ := fun T hT => by
    have hc := (mem_powersetCard.1 hT).2
    ext v
    rw [mem_nbhd, mem_compl]
    change insert v T ∈ (univ : Finset V).powersetCard (r + 1) ↔ _
    rw [mem_powersetCard]
    constructor
    · rintro ⟨-, h3⟩ hv
      rw [insert_eq_self.2 hv] at h3
      omega
    · intro hv
      exact ⟨subset_univ _, by rw [card_insert_of_notMem hv, hc]⟩
  rw [Nat.add_sub_cancel, sum_congr rfl fun T hT => by rw [h2 T hT]] at h1
  rw [h1, mul_sum]
  refine sum_congr rfl fun e he => ?_
  have hc := (mem_powersetCard.1 he).2
  rw [sum_congr rfl fun v hv => by rw [insert_erase hv], sum_const, hc, nsmul_eq_mul]
  push_cast
  rfl

/-- The sum over the triples as a sum over ordered triples. -/
theorem sum_triples (f : Finset V → ℝ) (hf : ∀ T : Finset V, T.card < 3 → f T = 0) :
    ∑ x, ∑ y, ∑ z, f {x, y, z} = 6 * ∑ T ∈ (univ : Finset V).powersetCard 3, f T := by
  have full : ∀ (g : Finset V → ℝ) (r : ℕ), (∀ T : Finset V, T.card ≤ r → g T = 0) →
      ∑ T ∈ (univ : Finset V).powersetCard r, ∑ v, g (insert v T) = (r + 1) * ∑ T ∈ (univ : Finset V).powersetCard (r + 1), g T := by
    intro g r hg
    rw [← sum_insert_all]
    refine sum_congr rfl fun T hT => ?_
    have hc := (mem_powersetCard.1 hT).2
    rw [← sum_add_sum_compl T fun v => g (insert v T), sum_eq_zero, zero_add]
    intro v hv
    rw [insert_eq_self.2 hv]
    exact hg T hc.le
  have h1 := full f 2 fun T hT => hf T (by omega)
  have h2 := full (fun T => ∑ v, f (insert v T)) 1 fun T hT => sum_eq_zero fun v _ => hf _ (by have := card_insert_le v T; omega)
  have h3 := full (fun T => ∑ w, ∑ v, f (insert v (insert w T))) 0 fun T hT => sum_eq_zero fun v _ => sum_eq_zero fun w _ => hf _ (by
    have := card_insert_le w (insert v T)
    have := card_insert_le v T
    omega)
  simp only [powersetCard_zero, sum_singleton] at h3
  have h4 : ∑ x, ∑ y, ∑ z, f {x, y, z} = ∑ v : V, ∑ w, ∑ v_1, f (insert v_1 (insert w (insert v ∅))) := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    congr 1
    ext w
    simp only [mem_insert, mem_singleton, insert_empty_eq]
    tauto
  rw [h4, h3]
  norm_num at h2 h1 ⊢
  rw [h2, h1]
  ring

/-- The hinge inequality without error term. -/
theorem hinge_exact {G : KGraph 4 V} {A : Finset V} (h : Setup G A) (hD : 722 / 1000 * (Fintype.card V : ℝ) ≤ A.card) :
    ∑ T ∈ (univ : Finset V).powersetCard 3, max 0 (((G.nbhd T).card : ℝ) - (univ \ A).card) ≤
      ((A.card : ℝ) ^ 2 / 2 * (univ \ A).card + ((univ \ A).card : ℝ) ^ 3 / 6) * ((A.card : ℝ) - (univ \ A).card) := by
  have hn : (A.card : ℝ) + (Aᶜ.card : ℝ) = Fintype.card V := by exact_mod_cast card_add_card_compl A
  have h1 := sum_ex_le (nb_of h) (by unfold bb dd; rw [← hn] at hD; linarith)
  have h2 := sum_triples (fun T => max 0 (((G.nbhd T).card : ℝ) - (Aᶜ.card : ℝ))) fun T hT => by
    rw [insert_nbhd_empty G hT]
    simp
  unfold ex bb dd at h1
  rw [h2] at h1
  rw [← compl_eq_univ_sdiff]
  linarith

end Hinges

open Hinges

/-- The hinge inequality. -/
theorem hinge : Hinge := by
  intro n G A h hD
  have h1 := hinge_exact h (by rwa [Fintype.card_fin])
  refine h1.trans ?_
  have hn : (A.card : ℝ) + ((univ \ A).card : ℝ) = n := by
    rw [← compl_eq_univ_sdiff]
    have := card_add_card_compl A
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hD0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ (univ \ A).card := Nat.cast_nonneg _
  have c2 : (A.card.choose 2 : ℝ) = (A.card : ℝ) * (A.card - 1) / 2 := Nat.cast_choose_two ℝ _
  have c3 := choose_ge (le_refl (univ \ A).card) (show 1 ≤ 3 by norm_num)
  norm_num [Nat.factorial] at c3
  rw [c2]
  set D := (A.card : ℝ)
  set B := ((univ \ A).card : ℝ)
  have hBD : 0 ≤ D - B := by rw [← hn] at hD; linarith
  have h3 := mul_le_mul_of_nonneg_right c3 hBD
  rw [← hn]
  have h4 : 0 ≤ B * (D - B) := mul_nonneg hB0 hBD
  nlinarith [mul_nonneg h4 hB0, mul_nonneg h4 hD0, mul_nonneg hD0 (sq_nonneg (D - 2 * B)), pow_nonneg hD0 3, pow_nonneg hB0 3,
    mul_nonneg (mul_nonneg hD0 hD0) hB0, mul_nonneg (mul_nonneg hB0 hB0) hD0]

/-! ## Convex functions -/

namespace Hinges

/-- A largest neighbourhood. -/
theorem setup_of {k n : ℕ} {G : KGraph k (Fin n)} {D : ℕ} (hG : G.IndepNbhds) (hm : G.MaxCodeg D) (hD : 0 < D) :
    ∃ A : Finset (Fin n), Setup G A ∧ A.card = D := by
  obtain ⟨h1, T, hT, hTD⟩ := hm
  exact ⟨G.nbhd T, ⟨hG, ⟨T, hT, rfl⟩, fun T' hT' => (h1 T' hT').trans_eq hTD.symm, card_pos.1 (by omega)⟩, hTD⟩

/-- A convex nondecreasing function is at most a hinge function on `[0, a]`. -/
theorem le_hinge {φ : ℝ → ℝ} (hc : ConvexOn ℝ (Set.Icc 0 1) φ) (hmo : MonotoneOn φ (Set.Icc 0 1)) {a b x : ℝ} (hb : 0 ≤ b) (hba : b < a)
    (ha : a ≤ 1) (hx : 0 ≤ x) (hxa : x ≤ a) : φ x ≤ φ b + (φ a - φ b) / (a - b) * max 0 (x - b) := by
  have hab : 0 < a - b := sub_pos.2 hba
  rcases le_total x b with h | h
  · rw [max_eq_left (by linarith), mul_zero, add_zero]
    exact hmo ⟨hx, by linarith⟩ ⟨hb, by linarith⟩ h
  · rw [max_eq_right (by linarith)]
    have h1 := hc.2 (⟨hb, by linarith⟩ : b ∈ Set.Icc (0 : ℝ) 1) (⟨by linarith, ha⟩ : a ∈ Set.Icc (0 : ℝ) 1)
      (div_nonneg (sub_nonneg.2 hxa) hab.le) (div_nonneg (sub_nonneg.2 h) hab.le) (by field_simp; ring)
    simp only [smul_eq_mul] at h1
    have e1 : (a - x) / (a - b) * b + (x - b) / (a - b) * a = x := by field_simp; ring
    rw [e1] at h1
    refine h1.trans (le_of_eq ?_)
    field_simp
    ring

end Hinges

/-- Theorem 6.2 without error term. -/
theorem convexFour_exact {n : ℕ} {G : KGraph 4 (Fin n)} {D : ℕ} {φ : ℝ → ℝ} (hn : 1 ≤ n) (hG : G.IndepNbhds) (hm : G.MaxCodeg D)
    (hD : 722 / 1000 * (n : ℝ) ≤ D) (hc : ConvexOn ℝ (Set.Icc 0 1) φ) (hmo : MonotoneOn φ (Set.Icc 0 1)) (h0 : 0 ≤ φ 0) :
    ∑ T ∈ (univ : Finset (Fin n)).powersetCard 3, φ (((G.nbhd T).card : ℝ) / n) ≤ (n : ℝ) ^ 3 / 6 * Fconv φ ((D : ℝ) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hD0 : (0 : ℝ) < D := by linarith
  obtain ⟨A, hA, hAD⟩ := setup_of hG hm (by exact_mod_cast hD0)
  have key := hinge_exact hA (by rwa [Fintype.card_fin, hAD])
  rw [hAD] at key
  have hBn : ((univ \ A).card : ℝ) = n - D := by
    have := card_add_card_compl A
    rw [Fintype.card_fin, hAD, compl_eq_univ_sdiff] at this
    have h : (D : ℝ) + ((univ \ A).card : ℝ) = n := by exact_mod_cast this
    linarith
  rw [hBn] at key
  have hDn : (D : ℝ) ≤ n := by linarith [show (0 : ℝ) ≤ (univ \ A).card from Nat.cast_nonneg _]
  obtain ⟨a, ha⟩ : ∃ a, a = (D : ℝ) / n := ⟨_, rfl⟩
  have eD : (D : ℝ) = a * n := by rw [ha]; field_simp
  rw [← ha]
  have ha1 : a ≤ 1 := by rw [ha]; exact (div_le_one hn0).2 hDn
  have ha2 : 722 / 1000 ≤ a := by rw [ha]; exact (le_div_iff₀ hn0).2 hD
  have hb : (0 : ℝ) ≤ 1 - a := by linarith
  have hba : 1 - a < a := by linarith
  have hφb : 0 ≤ φ (1 - a) := h0.trans (hmo ⟨le_rfl, zero_le_one⟩ ⟨hb, by linarith⟩ hb)
  set μ := (φ a - φ (1 - a)) / (a - (1 - a)) with hμ
  have hμ0 : 0 ≤ μ := div_nonneg (sub_nonneg.2 (hmo ⟨hb, by linarith⟩ ⟨by linarith, ha1⟩ hba.le)) (by linarith)
  have h1 : ∀ T ∈ (univ : Finset (Fin n)).powersetCard 3,
      φ (((G.nbhd T).card : ℝ) / n) ≤ φ (1 - a) + μ / n * max 0 (((G.nbhd T).card : ℝ) - (n - D)) := by
    intro T hT
    have h2 : ((G.nbhd T).card : ℝ) / n ≤ a := by
      rw [ha]
      exact div_le_div_of_nonneg_right (Nat.cast_le.2 (hm.1 T (by rw [(mem_powersetCard.1 hT).2]))) hn0.le
    refine (le_hinge hc hmo hb hba ha1 (div_nonneg (Nat.cast_nonneg _) hn0.le) h2).trans (le_of_eq ?_)
    have e : ((G.nbhd T).card : ℝ) / n - (1 - a) = (((G.nbhd T).card : ℝ) - (n - D)) / n := by
      rw [eq_div_iff hn0.ne', sub_mul, div_mul_cancel₀ _ hn0.ne', eD]; ring
    rw [← hμ, e, ← zero_div (n : ℝ), max_div_div_right hn0.le, zero_div]
    ring
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 := mul_le_mul_of_nonneg_left key (div_nonneg hμ0 hn0.le)
  have h4 := choose_le n 3
  norm_num [Nat.factorial] at h4
  have h5 := mul_le_mul_of_nonneg_right h4 hφb
  refine (add_le_add h5 h3).trans (le_of_eq ?_)
  have e2 : μ * (a - (1 - a)) = φ a - φ (1 - a) := div_mul_cancel₀ _ (by linarith)
  have e3 : μ / n * (((D : ℝ) ^ 2 / 2 * (n - D) + (n - D) ^ 3 / 6) * (D - (n - D)))
      = (n : ℝ) ^ 3 / 6 * (3 * a ^ 2 * (1 - a) + (1 - a) ^ 3) * (μ * (a - (1 - a))) := by
    rw [eD]; field_simp; ring
  rw [e3, e2]
  unfold Fconv
  ring

/-- Theorem 6.2, for all convex functions. -/
theorem convexFour : ConvexFour := by
  intro n G D φ s hn hG hm hD hc hmo h0 hs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hD0 : (0 : ℝ) < D := by linarith
  have ha0 : 0 < (D : ℝ) / n := div_pos hD0 hn0
  have hD1 : (D : ℝ) / n ≤ 1 := by
    obtain ⟨-, T, -, hT⟩ := hm
    have := card_le_univ (G.nbhd T)
    rw [hT, Fintype.card_fin] at this
    exact (div_le_one hn0).2 (Nat.cast_le.2 this)
  have h1 := hs 0 le_rfl ha0
  have h2 := hmo ⟨le_rfl, zero_le_one⟩ ⟨ha0.le, hD1⟩ ha0.le
  have hs0 : 0 ≤ s := by
    by_contra h3
    push Not at h3
    have := mul_neg_of_neg_of_pos h3 ha0
    rw [sub_zero] at h1
    linarith
  have := convexFour_exact (by omega) hG hm hD hc hmo h0
  have h4 : 0 ≤ s * (n : ℝ) ^ 2 := by positivity
  linarith

/-- The convex functions from the hinge inequality; the version without error term is used, so the hypothesis is not needed. -/
theorem convexFour_of (_ : Hinge) : ConvexFour := convexFour

/-! ## Powers -/

namespace Hinges

/-- `F_φ = 6 F_{4,p}` for the `p`-th power. -/
theorem Fconv_rpow (p a : ℝ) : Fconv (fun t => t ^ p) a = 6 * F 4 p a := by
  simp only [Fconv, F, sum_range_succ, range_zero, sum_empty, g]
  norm_num [Nat.factorial, Nat.odd_iff]
  ring

/-- `S_p` in terms of the relative codegrees. -/
theorem S_eq_sum {k n : ℕ} (G : KGraph k (Fin n)) (hn : 1 ≤ n) (p : ℝ) :
    G.S p = (n : ℝ) ^ p * ∑ T ∈ (univ : Finset (Fin n)).powersetCard (k - 1), (((G.nbhd T).card : ℝ) / n) ^ p := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold KGraph.S
  rw [mul_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [Real.div_rpow (Nat.cast_nonneg _) hn0.le]
  field_simp

end Hinges

/-- The second part of Theorem 6.2 without error terms. -/
theorem powersFour_exact {n : ℕ} {G : KGraph 4 (Fin n)} {D : ℕ} (hn : 1 ≤ n) (hG : G.IndepNbhds) (hm : G.MaxCodeg D)
    (hD : 722 / 1000 * (n : ℝ) ≤ D) :
    (∀ p : ℝ, 1 ≤ p → G.S p ≤ F 4 p ((D : ℝ) / n) * (n : ℝ) ^ (3 + p)) ∧
    (G.edges.card : ℝ) ≤ (((D : ℝ) / n) ^ 3 * (1 - (D : ℝ) / n) + (D : ℝ) / n * (1 - (D : ℝ) / n) ^ 3) / 6 * (n : ℝ) ^ 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ p : ℝ, 1 ≤ p → G.S p ≤ F 4 p ((D : ℝ) / n) * (n : ℝ) ^ (3 + p) := by
    intro p hp
    have h2 := convexFour_exact (φ := fun t => t ^ p) hn hG hm hD
      ((convexOn_rpow hp).subset Set.Icc_subset_Ici_self (convex_Icc _ _))
      (fun x hx y _ hxy => Real.rpow_le_rpow hx.1 hxy (by linarith)) (Real.rpow_nonneg le_rfl p)
    rw [Fconv_rpow] at h2
    rw [S_eq_sum G hn, Real.rpow_add hn0, show (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ 3 by exact_mod_cast Real.rpow_natCast (n : ℝ) 3]
    refine (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hn0.le p)).trans (le_of_eq ?_)
    ring
  refine ⟨h1, ?_⟩
  have h2 := h1 1 le_rfl
  have h3 := Fconv_rpow 1 ((D : ℝ) / n)
  simp only [Fconv, Real.rpow_one] at h3
  rw [S_one G (by norm_num), show (n : ℝ) ^ (3 + 1 : ℝ) = (n : ℝ) ^ 4 by rw [← Real.rpow_natCast]; norm_num] at h2
  push_cast at h2
  set a := (D : ℝ) / n
  have h4 : F 4 1 a = 4 * ((a ^ 3 * (1 - a) + a * (1 - a) ^ 3) / 6) := by linarith
  rw [h4] at h2
  linarith

/-- The second part of Theorem 6.2. -/
theorem powersFour : PowersFour := by
  intro n G D hn hG hm hD
  obtain ⟨h1, h2⟩ := powersFour_exact (by omega) hG hm hD
  refine ⟨fun p hp => (h1 p hp).trans (le_add_of_nonneg_right ?_), h2.trans (le_add_of_nonneg_right (by positivity))⟩
  exact mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- As in `convexFour_of`, the hypothesis is not needed. -/
theorem powersFour_of (_ : ConvexFour) : PowersFour := powersFour

end Powers
