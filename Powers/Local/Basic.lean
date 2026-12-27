import Powers.Steps

/-!
# Local comparison: deletion of vertices, small counts, powers

`V` is the vertex set, `n = |V|`. Everything in `Powers/Local` works for a partition `(A, V \ A)` whose parts have at least `β n` vertices;
the maximiser of `F_{4,p}` is not used.
-/

namespace Powers.Local

open Finset

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The triples. -/
abbrev tri (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset V) := (univ : Finset V).powersetCard 3

theorem mem_tri {T : Finset V} : T ∈ tri V ↔ T.card = 3 := by simp [tri]

/-! ## Deletion of vertices -/

/-- The 4-graph without the edges that meet `X`. -/
def del (G : KGraph 4 V) (X : Finset V) : KGraph 4 V where
  edges := G.edges.filter fun e => Disjoint e X
  card_eq := fun e he => G.card_eq e (mem_filter.1 he).1

theorem mem_del {G : KGraph 4 V} {X e : Finset V} : e ∈ (del G X).edges ↔ e ∈ G.edges ∧ Disjoint e X := mem_filter

theorem del_indep {G : KGraph 4 V} (hG : G.IndepNbhds) (X : Finset V) : (del G X).IndepNbhds := by
  intro T hT e he hs
  exact hG T hT e (mem_del.1 he).1 fun v hv => mem_nbhd.2 (mem_del.1 (mem_nbhd.1 (hs hv))).1

theorem nbhd_del (G : KGraph 4 V) {X T : Finset V} (hT : Disjoint T X) : (del G X).nbhd T = G.nbhd T \ X := by
  ext v
  rw [mem_nbhd, mem_del, mem_sdiff, mem_nbhd, disjoint_insert_left]
  tauto

theorem nbhd_del_empty (G : KGraph 4 V) {X T : Finset V} (hT : ¬ Disjoint T X) : (del G X).nbhd T = ∅ := by
  ext v
  rw [mem_nbhd, mem_del, disjoint_insert_left]
  simp [hT]

theorem del_empty (G : KGraph 4 V) : del G ∅ = G := by
  ext e; simp [mem_del]

/-! ## Odd 4-graphs -/

theorem mem_odd4 {A e : Finset V} : e ∈ (odd 4 A).edges ↔ e.card = 4 ∧ Odd (typ A e) ∧ typ A e < 4 := by
  simp [odd, typ, mem_filter, mem_powersetCard]

theorem typ_add (A T : Finset V) : typ A T + (T ∩ A).card = T.card := card_sdiff_add_card_inter T A

theorem typ_compl (A T : Finset V) : typ (univ \ A) T = (T ∩ A).card := by
  unfold typ; congr 1; ext v; simp

/-- Interchanging the parts does not change the odd 4-graph. -/
theorem odd4_compl (A : Finset V) : odd 4 (univ \ A) = odd 4 A := by
  ext e
  have h := typ_add A e
  simp only [mem_odd4, typ_compl, Nat.odd_iff]
  constructor <;> intro ⟨h1, h2, h3⟩ <;> refine ⟨h1, ?_, ?_⟩ <;> omega

theorem typ_insert_mem {A T : Finset V} {v : V} (hv : v ∈ A) : typ A (insert v T) = typ A T := by
  unfold typ; rw [insert_sdiff_of_mem _ hv]

theorem typ_insert_notMem {A T : Finset V} {v : V} (hv : v ∉ A) (hvT : v ∉ T) : typ A (insert v T) = typ A T + 1 := by
  unfold typ
  rw [insert_sdiff_of_notMem _ hv, card_insert_of_notMem fun h => hvT (mem_sdiff.1 h).1]

/-! ## Counts -/

/-- The number of sets that meet `Z`. -/
theorem card_meet (Z : Finset V) (r : ℕ) :
    (((univ : Finset V).powersetCard (r + 1)).filter fun T => ¬ Disjoint T Z).card ≤ Z.card * Fintype.card V ^ r := by
  have h1 : (((univ : Finset V).powersetCard (r + 1)).filter fun T => ¬ Disjoint T Z) ⊆
      (Z ×ˢ (univ : Finset V).powersetCard r).image fun q => insert q.1 q.2 := by
    intro T hT
    obtain ⟨h2, h3⟩ := mem_filter.1 hT
    obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.1 h3
    refine mem_image.2 ⟨(z, T.erase z), mem_product.2 ⟨hz', mem_powersetCard.2 ⟨subset_univ _, ?_⟩⟩, insert_erase hz⟩
    rw [card_erase_of_mem hz, (mem_powersetCard.1 h2).2]; rfl
  refine (card_le_card h1).trans (card_image_le.trans ?_)
  rw [card_product, card_powersetCard]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)

theorem card_tri_mem (x : V) : ((tri V).filter fun T => x ∈ T).card ≤ Fintype.card V ^ 2 := by
  have h := card_meet ({x} : Finset V) 2
  rw [card_singleton, one_mul] at h
  refine le_trans (card_le_card fun T hT => ?_) h
  rw [mem_filter] at hT ⊢
  exact ⟨hT.1, by simpa using hT.2⟩

theorem card_tri_le : (tri V).card ≤ Fintype.card V ^ 3 := by
  rw [card_powersetCard]; exact Nat.choose_le_pow _ _

/-- The triples of `S` that do not form an edge with `v`. -/
def miss (G : KGraph 4 V) (S : Finset V) (v : V) : ℕ := ((S.powersetCard 3).filter fun T => insert v T ∉ G.edges).card

theorem sum_miss_aux (G : KGraph 4 V) (A S : Finset V)
    (h : ∀ v ∉ S, ∀ T ⊆ S, T.card = 3 → insert v T ∈ (odd 4 A).edges) :
    ∑ v ∈ univ \ S, miss G S v ≤ dist G (odd 4 A) := by
  unfold miss dist
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun q => insert q.1 q.2) ?_ ?_
  · rintro ⟨v, T⟩ hq
    obtain ⟨h1, h2⟩ := mem_sigma.1 (mem_coe.1 hq)
    obtain ⟨h3, h4⟩ := mem_filter.1 h2
    obtain ⟨h5, h6⟩ := mem_powersetCard.1 h3
    exact mem_coe.2 (mem_symmDiff.2 (Or.inr ⟨h v (mem_sdiff.1 h1).2 T h5 h6, h4⟩))
  · rintro ⟨v, T⟩ hq ⟨v', T'⟩ hq' he
    have h1 := (mem_sdiff.1 (mem_sigma.1 (mem_coe.1 hq)).1).2
    have h1' := (mem_sdiff.1 (mem_sigma.1 (mem_coe.1 hq')).1).2
    have h2 := (mem_powersetCard.1 (mem_filter.1 (mem_sigma.1 (mem_coe.1 hq)).2).1).1
    have h2' := (mem_powersetCard.1 (mem_filter.1 (mem_sigma.1 (mem_coe.1 hq')).2).1).1
    dsimp only at h1 h1' h2 h2' he
    have e1 : T = T' := by
      have := congrArg (· ∩ S) he
      simpa [insert_inter_of_notMem h1, insert_inter_of_notMem h1', inter_eq_left.2 h2, inter_eq_left.2 h2'] using this
    subst e1
    have e2 : v = v' := by
      have h3 : v ∈ insert v' T := he ▸ mem_insert_self v T
      rcases mem_insert.1 h3 with h4 | h4
      · exact h4
      · exact absurd (h2 h4) h1
    subst e2
    rfl

/-- The missing sets with one vertex outside of `A`. -/
theorem sum_miss_B (G : KGraph 4 V) (A : Finset V) : ∑ v ∈ univ \ A, miss G A v ≤ dist G (odd 4 A) := by
  refine sum_miss_aux G A A fun v hv T hT h3 => ?_
  have h4 : v ∉ T := fun h => hv (hT h)
  have h5 : typ A T = 0 := by unfold typ; rw [card_eq_zero, sdiff_eq_empty_iff_subset]; exact hT
  rw [mem_odd4, card_insert_of_notMem h4, typ_insert_notMem hv h4, h5, h3]
  exact ⟨rfl, by decide, by decide⟩

/-- The missing sets with one vertex in `A`. -/
theorem sum_miss_A (G : KGraph 4 V) (A : Finset V) : ∑ v ∈ A, miss G (univ \ A) v ≤ dist G (odd 4 A) := by
  have h := sum_miss_B G (univ \ A)
  rwa [odd4_compl, Finset.sdiff_sdiff_eq_self (subset_univ A)] at h

theorem sum_card_diff (G H : KGraph 4 V) : ∑ T ∈ tri V, (symmDiff (G.nbhd T) (H.nbhd T)).card = 4 * dist G H := by
  let D : KGraph 4 V := ⟨symmDiff G.edges H.edges, fun e he => by
    rcases mem_symmDiff.1 he with h | h
    · exact G.card_eq e h.1
    · exact H.card_eq e h.1⟩
  have h := sum_nbhd D (by norm_num) fun _ _ => (1 : ℝ)
  have h1 : ∀ T, D.nbhd T = symmDiff (G.nbhd T) (H.nbhd T) := by
    intro T; ext v
    rw [mem_nbhd, mem_symmDiff (s := G.nbhd T), mem_nbhd, mem_nbhd]; exact mem_symmDiff
  have h2 : ∑ e ∈ D.edges, ∑ v ∈ e, (1 : ℝ) = 4 * dist G H := by
    have : ∀ e ∈ D.edges, ∑ v ∈ e, (1 : ℝ) = 4 := fun e he => by rw [sum_const, D.card_eq e he]; norm_num
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_comm]; rfl
  rw [h2] at h
  simp only [sum_const, nsmul_eq_mul, mul_one, h1] at h
  exact_mod_cast h

/-! ## Powers -/

theorem rpow_eq_mul {x p : ℝ} (hx : 0 ≤ x) (hp : 1 ≤ p) : x ^ p = x * x ^ (p - 1) := by
  rcases hx.eq_or_lt with h | h
  · subst h; rw [Real.zero_rpow (by linarith), zero_mul]
  · rw [Real.rpow_sub_one h.ne']; field_simp

/-- The tangent. -/
theorem tangent {u v p : ℝ} (hv : 0 < v) (huv : v ≤ u) (hp : 1 ≤ p) : p * v ^ (p - 1) * (u - v) ≤ u ^ p - v ^ p := by
  have h1 := one_add_mul_self_le_rpow_one_add (s := (u - v) / v) (by have := div_nonneg (sub_nonneg.2 huv) hv.le; linarith) hp
  have h2 : 1 + (u - v) / v = u / v := by field_simp; ring
  rw [h2, Real.div_rpow (by linarith) hv.le, le_div_iff₀ (Real.rpow_pos_of_pos hv p)] at h1
  have h3 := rpow_eq_mul hv.le hp
  have h4 : (1 + p * ((u - v) / v)) * v ^ p = v ^ p + p * v ^ (p - 1) * (u - v) := by
    rw [h3]; field_simp
  linarith

/-- `(t + η n) ^ r ≤ t ^ r + 2 P η / β n ^ r` -/
theorem rpow_near {t n β η r P : ℝ} (hn : 0 < n) (hβ : 0 < β) (ht : β * n ≤ t) (htn : t ≤ n) (hη : 0 ≤ η) (hr : 0 ≤ r) (hrP : r ≤ P)
    (hs : P * (η / β) ≤ 1) : (t + η * n) ^ r ≤ t ^ r + 2 * P * (η / β) * n ^ r := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hx : 0 ≤ η / β := by positivity
  have h1 : t + η * n ≤ t * Real.exp (η / β) := by
    have h2 := Real.add_one_le_exp (η / β)
    have h3 := mul_le_mul_of_nonneg_left h2 ht0.le
    have h4 : η * n ≤ t * (η / β) := by
      have := mul_le_mul_of_nonneg_right ht hx
      have e : β * n * (η / β) = η * n := by field_simp
      linarith
    linarith
  have h5 : (t + η * n) ^ r ≤ t ^ r * Real.exp (η / β * r) := by
    refine (Real.rpow_le_rpow (by positivity) h1 hr).trans (le_of_eq ?_)
    rw [Real.mul_rpow ht0.le (Real.exp_pos _).le, ← Real.exp_mul]
  have hy : 0 ≤ η / β * r := by positivity
  have hy' : η / β * r ≤ P * (η / β) := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hrP hx
  have h6 : Real.exp (η / β * r) ≤ 1 + 2 * (P * (η / β)) := by
    have h7 := Real.abs_exp_sub_one_le (x := η / β * r) (by rw [abs_of_nonneg hy]; linarith)
    rw [abs_of_nonneg hy] at h7
    have := (abs_le.1 h7).2
    linarith
  have h8 : t ^ r ≤ n ^ r := Real.rpow_le_rpow ht0.le htn hr
  have h9 : 0 < t ^ r := Real.rpow_pos_of_pos ht0 r
  have h10 := mul_le_mul_of_nonneg_left h6 h9.le
  have h11 : t ^ r * (2 * (P * (η / β))) ≤ n ^ r * (2 * (P * (η / β))) :=
    mul_le_mul_of_nonneg_right h8 (by have : 0 ≤ P := hr.trans hrP; positivity)
  linarith

/-- Lower bound for the number of triples. -/
theorem choose_three_ge {z : ℕ} {t : ℝ} (ht : 4 ≤ t) (h : t < z) : t ^ 3 / 48 < (z.choose 3 : ℝ) := by
  have h2 : 2 ≤ z := by
    have : (4 : ℝ) < z := lt_of_le_of_lt ht h
    exact_mod_cast (show (2 : ℝ) ≤ z by linarith)
  have h3 : (z.choose 3 : ℝ) = z * (z - 1) * (z - 2) / 6 := by
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' h2
    rw [Nat.cast_choose_eq_ascPochhammer_div]
    simp [ascPochhammer, Nat.factorial]
    ring
  have h4 : t / 2 < z - 2 := by linarith
  have h5 : (t / 2) ^ 3 < (z - 2 : ℝ) ^ 3 := pow_lt_pow_left₀ h4 (by linarith) (by norm_num)
  have h6 : (z - 2 : ℝ) ^ 3 ≤ z * (z - 1) * (z - 2) := by
    have : 0 ≤ (z : ℝ) - 2 := by linarith
    nlinarith [mul_nonneg this this]
  rw [h3]
  have h7 : (t / 2) ^ 3 = t ^ 3 / 8 := by ring
  linarith

end Powers.Local
