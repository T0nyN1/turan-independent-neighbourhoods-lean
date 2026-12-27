import Three.Exact.Clone

/-! # Counting in links: fibres, symmetric neighbourhood systems, distances to `K(A)` and `K(A, B)` -/

set_option linter.unusedSectionVars false

namespace Three.Exact

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

local notation "n" => (Fintype.card V : ℝ)

/-- A set of pairs that is given by a relation is counted fibre by fibre. -/
theorem card_filter_pairs (R : V → V → Prop) [DecidableRel R] :
    (univ.filter fun p : V × V => R p.1 p.2).card = ∑ x, (univ.filter fun y => R x y).card := by
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type]

/-- `|P Δ Q| = |P| + |Q| - 2 |P ∩ Q|` for subsets given by predicates. -/
theorem card_filter_not_iff {α : Type*} (s : Finset α) (P Q : α → Prop) [DecidablePred P]
    [DecidablePred Q] :
    ((s.filter fun y => ¬(P y ↔ Q y)).card : ℝ)
      = (s.filter P).card + (s.filter Q).card - 2 * (s.filter fun y => P y ∧ Q y).card := by
  simp only [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hP : P y <;> by_cases hQ : Q y <;> simp [hP, hQ]
  norm_num

/-- The triangle inequality for the size of the symmetric difference. -/
theorem card_symmDiff_triangle {α : Type*} [DecidableEq α] (s t u : Finset α) :
    (symmDiff s u).card ≤ (symmDiff s t).card + (symmDiff t u).card :=
  (Finset.card_le_card (symmDiff_triangle s t u)).trans (Finset.card_union_le _ _)

/-- The vertices that lie in exactly one of the neighbourhoods of `x, y` in `G` and in `H`. -/
def mis (G H : ThreeGraph V) (x y : V) : Finset V :=
  univ.filter fun z => ¬(Adj G x y z ↔ Adj H x y z)

theorem mem_mis {G H : ThreeGraph V} {x y z : V} :
    z ∈ mis G H x y ↔ ¬(Adj G x y z ↔ Adj H x y z) := by simp [mis]

/-- `diff` counted by the first two coordinates. -/
theorem card_diff_eq_sum_mis (G H : ThreeGraph V) :
    (diff G H).card = ∑ x, ∑ y, (mis G H x y).card := by
  unfold diff mis
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]

/-- `diff` counted by the first coordinate. -/
theorem card_diff_eq_sum_link (G H : ThreeGraph V) :
    (diff G H).card = ∑ v, (symmDiff (link G v) (link H v)).card := by
  unfold diff
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.card_filter]
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and, Finset.mem_symmDiff, mem_link]
  tauto

/-- The number of neighbours of `x` in `S`. -/
def dg (N : V → Finset V) (S : Finset V) (x : V) : ℕ := ((N x).filter (· ∈ S)).card

/-- The number of ordered pairs `(x, y)` with `x ∈ S`, `y ∈ T` and `y ∈ N x`. -/
def cnt (N : V → Finset V) (S T : Finset V) : ℕ := ∑ x ∈ S, dg N T x

variable (N : V → Finset V)

theorem dg_le_card (S : Finset V) (x : V) : dg N S x ≤ S.card :=
  Finset.card_le_card fun _ hy => (mem_filter.1 hy).2

theorem dg_add_compl (S : Finset V) (x : V) : dg N S x + dg N Sᶜ x = (N x).card := by
  unfold dg
  simp only [mem_compl]
  exact Finset.card_filter_add_card_filter_not _

theorem dg_filter_add (S : Finset V) (P : V → Prop) [DecidablePred P] (x : V) :
    dg N (S.filter P) x + dg N (S.filter fun y => ¬P y) x = dg N S x := by
  unfold dg
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext y; simp only [mem_union, mem_filter]; tauto
  · rw [Finset.disjoint_left]; intro y h1 h2; simp only [mem_filter] at h1 h2; tauto

theorem dg_eq_sum (S : Finset V) (x : V) : dg N S x = ∑ y ∈ S, if y ∈ N x then 1 else 0 := by
  unfold dg
  rw [← Finset.card_filter]
  congr 1; ext y; simp [and_comm]

theorem cnt_comm (hN : ∀ x y, y ∈ N x ↔ x ∈ N y) (S T : Finset V) : cnt N S T = cnt N T S := by
  unfold cnt
  simp only [dg_eq_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [hN x y]

theorem cnt_filter_left (S T : Finset V) (P : V → Prop) [DecidablePred P] :
    cnt N (S.filter P) T + cnt N (S.filter fun y => ¬P y) T = cnt N S T :=
  Finset.sum_filter_add_sum_filter_not S P _

theorem cnt_filter_right (S T : Finset V) (P : V → Prop) [DecidablePred P] :
    cnt N S (T.filter P) + cnt N S (T.filter fun y => ¬P y) = cnt N S T := by
  unfold cnt
  rw [← Finset.sum_add_distrib]
  exact sum_congr rfl fun x _ => dg_filter_add N T P x

theorem cnt_le (S T : Finset V) : cnt N S T ≤ S.card * T.card := by
  unfold cnt
  calc ∑ x ∈ S, dg N T x ≤ ∑ _x ∈ S, T.card := sum_le_sum fun x _ => dg_le_card N T x
    _ = S.card * T.card := by simp

/-- `cnt` as the number of elements of a set of pairs. -/
theorem card_pairs_eq_cnt (S T : Finset V) :
    ((S ×ˢ T).filter fun p => p.2 ∈ N p.1).card = cnt N S T := by
  rw [Finset.card_filter, Finset.sum_product]
  unfold cnt
  simp only [dg_eq_sum]

/-- Summing a bound that holds vertex by vertex. -/
theorem sum_le_cnt (S T₁ T₂ T₃ : Finset V) (f : V → ℝ) (c₁ c₂ c₃ c₄ : ℝ)
    (h : ∀ x ∈ S, f x ≤ c₁ * dg N T₁ x + c₂ * dg N T₂ x + c₃ * dg N T₃ x + c₄) :
    ∑ x ∈ S, f x ≤ c₁ * cnt N S T₁ + c₂ * cnt N S T₂ + c₃ * cnt N S T₃ + c₄ * S.card := by
  calc ∑ x ∈ S, f x
      ≤ ∑ x ∈ S, (c₁ * dg N T₁ x + c₂ * dg N T₂ x + c₃ * dg N T₃ x + c₄) := sum_le_sum h
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, cnt, Nat.cast_sum]
      ring

/-- If every pair counted by `cnt N S S` meets `X`, there are at most `2 |X| |S|` such pairs. -/
theorem cnt_le_of_cover (S X : Finset V)
    (h : ∀ x ∈ S, ∀ y ∈ S, y ∈ N x → x ∈ X ∨ y ∈ X) :
    cnt N S S ≤ 2 * X.card * S.card := by
  have h1 : ∀ x ∈ S.filter (· ∈ X), dg N S x ≤ S.card := fun x _ => dg_le_card N S x
  have h2 : ∀ x ∈ S.filter (fun x => ¬ x ∈ X), dg N S x ≤ X.card := by
    intro x hx
    obtain ⟨hxS, hxX⟩ := mem_filter.1 hx
    refine Finset.card_le_card fun y hy => ?_
    obtain ⟨hyN, hyT⟩ := mem_filter.1 hy
    exact (h x hxS y hyT hyN).resolve_left hxX
  have h3 : (S.filter (· ∈ X)).card ≤ X.card :=
    Finset.card_le_card fun x hx => (mem_filter.1 hx).2
  have h4 : (S.filter (fun x => ¬ x ∈ X)).card ≤ S.card := Finset.card_filter_le _ _
  unfold cnt
  rw [← Finset.sum_filter_add_sum_filter_not S (· ∈ X)]
  calc _ ≤ ∑ _x ∈ S.filter (· ∈ X), S.card + ∑ _x ∈ S.filter (fun x => ¬ x ∈ X), X.card :=
        add_le_add (sum_le_sum h1) (sum_le_sum h2)
    _ = (S.filter (· ∈ X)).card * S.card + (S.filter (fun x => ¬ x ∈ X)).card * X.card := by
        simp
    _ ≤ X.card * S.card + S.card * X.card :=
        add_le_add (Nat.mul_le_mul_right _ h3) (Nat.mul_le_mul_right _ h4)
    _ = 2 * X.card * S.card := by ring

/-! ### Real-valued versions -/

theorem card_eq_real (A : Finset V) (x : V) :
    ((N x).card : ℝ) = dg N A x + dg N Aᶜ x := by
  rw [← dg_add_compl N A x]; push_cast; ring

theorem card_le_real (x : V) : ((N x).card : ℝ) ≤ Fintype.card V := by
  exact_mod_cast Finset.card_le_univ _


theorem dg_le_card_real (S : Finset V) (x : V) : (dg N S x : ℝ) ≤ S.card := by
  exact_mod_cast dg_le_card N S x


/-- The size of a fibre of a symmetric difference. -/
theorem card_fiber (S : Finset V) (x : V) :
    ((univ.filter fun y => ¬(y ∈ N x ↔ y ∈ S)).card : ℝ)
      = (N x).card + S.card - 2 * dg N S x := by
  rw [card_filter_not_iff]
  simp only [Finset.filter_univ_mem]
  congr 3
  unfold dg
  congr 1
  ext y
  simp

/-- The distance to `K(A, B)`, fibre by fibre. -/
theorem sum_fiber_KAB (hN : ∀ x y, y ∈ N x ↔ x ∈ N y) (A : Finset V) :
    ∑ x, ((univ.filter fun y => ¬(y ∈ N x ↔ ((x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A)))).card : ℝ)
      = cnt N A A + cnt N Aᶜ Aᶜ + 2 * A.card * (n - A.card) - 2 * cnt N A Aᶜ := by
  have h1 : ∀ x ∈ A,
      ((univ.filter fun y => ¬(y ∈ N x ↔ ((x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A)))).card : ℝ)
        = dg N A x + (n - A.card) - dg N Aᶜ x := by
    intro x hx
    have : (univ.filter fun y => ¬(y ∈ N x ↔ ((x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A))))
        = univ.filter fun y => ¬(y ∈ N x ↔ y ∈ Aᶜ) := by
      ext y; simp [hx]
    rw [this, card_fiber, card_eq_real N A x, card_compl_real]
    ring
  have h2 : ∀ x ∈ Aᶜ,
      ((univ.filter fun y => ¬(y ∈ N x ↔ ((x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A)))).card : ℝ)
        = dg N Aᶜ x + A.card - dg N A x := by
    intro x hx
    have hx' : x ∉ A := mem_compl.1 hx
    have : (univ.filter fun y => ¬(y ∈ N x ↔ ((x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A))))
        = univ.filter fun y => ¬(y ∈ N x ↔ y ∈ A) := by
      ext y; simp [hx']
    rw [this, card_fiber, card_eq_real N A x]
    ring
  rw [← Finset.sum_add_sum_compl A, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [card_compl_real]
  have hc : (∑ x ∈ Aᶜ, (dg N A x : ℝ)) = ∑ x ∈ A, (dg N Aᶜ x : ℝ) := by
    have := cnt_comm N hN Aᶜ A
    unfold cnt at this
    exact_mod_cast this
  unfold cnt
  push_cast
  rw [hc]
  ring

/-- The distance to `K(A)`, fibre by fibre. -/
theorem sum_fiber_KA_le (hN : ∀ x y, y ∈ N x ↔ x ∈ N y) (hirr : ∀ x, x ∉ N x) (A : Finset V) :
    ∑ x, ((univ.filter fun y => ¬(y ∈ N x ↔ (x ∈ A ∧ y ∈ A ∧ x ≠ y))).card : ℝ)
      ≤ 2 * cnt N A Aᶜ + cnt N Aᶜ Aᶜ + (A.card : ℝ) ^ 2 - cnt N A A := by
  have h1 : ∀ x ∈ A,
      ((univ.filter fun y => ¬(y ∈ N x ↔ (x ∈ A ∧ y ∈ A ∧ x ≠ y))).card : ℝ)
        ≤ dg N Aᶜ x + A.card - dg N A x := by
    intro x hx
    have : (univ.filter fun y => ¬(y ∈ N x ↔ (x ∈ A ∧ y ∈ A ∧ x ≠ y)))
        ⊆ univ.filter fun y => ¬(y ∈ N x ↔ y ∈ A) := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      intro h
      apply hy
      by_cases hxy : x = y
      · subst hxy
        simp [hirr x]
      · simp [hx, hxy, h]
    have h' : ((univ.filter fun y => ¬(y ∈ N x ↔ (x ∈ A ∧ y ∈ A ∧ x ≠ y))).card : ℝ)
        ≤ (univ.filter fun y => ¬(y ∈ N x ↔ y ∈ A)).card := by
      exact_mod_cast Finset.card_le_card this
    rw [card_fiber, card_eq_real N A x] at h'
    linarith
  have h2 : ∀ x ∈ Aᶜ,
      ((univ.filter fun y => ¬(y ∈ N x ↔ (x ∈ A ∧ y ∈ A ∧ x ≠ y))).card : ℝ)
        ≤ dg N A x + dg N Aᶜ x := by
    intro x hx
    have hx' : x ∉ A := mem_compl.1 hx
    have : (univ.filter fun y => ¬(y ∈ N x ↔ (x ∈ A ∧ y ∈ A ∧ x ≠ y))) = N x := by
      ext y; simp [hx']
    rw [this, card_eq_real N A x]
  rw [← Finset.sum_add_sum_compl A]
  refine (add_le_add (sum_le_sum h1) (sum_le_sum h2)).trans (le_of_eq ?_)
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hc : (∑ x ∈ Aᶜ, (dg N A x : ℝ)) = ∑ x ∈ A, (dg N Aᶜ x : ℝ) := by
    have := cnt_comm N hN Aᶜ A
    unfold cnt at this
    exact_mod_cast this
  unfold cnt
  push_cast
  rw [hc]
  ring


end Three.Exact
