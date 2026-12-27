import Turan5.Local.Count

/-!
# Part (ii): all links are close to the prescribed ones

`A` and `B` are disjoint, all edges of `G` lie in `A ∪ B`. If the links of the vertices of `A` contain almost all 4-sets
with one vertex in `B` and the links of the vertices of `B` contain almost all 4-sets in `A`, then the number of edges
of `G` outside of `O(A, B)` is at most `9 / 10` of the number of missing edges.
-/

namespace Turan5.Local

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Neighbourhoods contain no edge; for `T` with fewer than four elements they are empty. -/
theorem indep_nbhd {G : FiveGraph V} (hG : G.IndepNbhds) {T : Finset V} (hT : T.card ≤ 4)
    {e : Finset V} (he : e ∈ G.edges) : ¬ e ⊆ G.nbhd T := by
  rcases hT.eq_or_lt with h | h
  · exact hG T h e he
  · intro hs
    have h5 := G.card_eq_five e he
    obtain ⟨v, hv⟩ : e.Nonempty := by rw [← Finset.card_pos]; omega
    have h1 := (mem_filter.1 (hs hv)).2
    have h2 := G.card_eq_five _ h1
    have := Finset.card_insert_le v T
    omega

theorem mem_nbhd {G : FiveGraph V} {T : Finset V} {v : V} : v ∈ G.nbhd T ↔ insert v T ∈ G.edges := by
  simp [FiveGraph.nbhd]

omit [Fintype V] [DecidableEq V] in
/-- Sums of nonnegative terms over quadruples grow with the set. -/
theorem sum4_mono {I A : Finset V} (h : I ⊆ A) (f : V → V → V → V → ℝ) (hf : ∀ p q r s, 0 ≤ f p q r s) :
    ∑ p ∈ I, ∑ q ∈ I, ∑ r ∈ I, ∑ s ∈ I, f p q r s ≤ ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, f p q r s := by
  refine (Finset.sum_le_sum fun p _ => (Finset.sum_le_sum fun q _ => (Finset.sum_le_sum fun r _ =>
    Finset.sum_le_sum_of_subset_of_nonneg h fun s _ _ => hf p q r s).trans
    (Finset.sum_le_sum_of_subset_of_nonneg h fun r _ _ => Finset.sum_nonneg fun s _ => hf p q r s)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg h fun q _ _ => Finset.sum_nonneg fun r _ =>
      Finset.sum_nonneg fun s _ => hf p q r s)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg h fun p _ _ => Finset.sum_nonneg fun q _ =>
      Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => hf p q r s)

/-- A 4-set with a neighbour `z` whose link contains almost all 4-sets in `A` has few neighbours in `A`. -/
theorem few_nbrs {G : FiveGraph V} (hG : G.IndepNbhds) {T : Finset V} (hT : T.card ≤ 4) {z : V}
    (hz : insert z T ∈ G.edges) (A : Finset V) {t : ℝ} (ht : 0 ≤ t)
    (H : ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[({z, p, q, r, s} : Finset V) ∉ G.edges] ≤ t ^ 4) :
    ((A.filter fun s => insert s T ∈ G.edges).card : ℝ) ≤ t := by
  set I := A.filter fun s => insert s T ∈ G.edges with hI
  have h1 : (I.card : ℝ) ^ 4 ≤ t ^ 4 := by
    calc (I.card : ℝ) ^ 4 = ∑ _p ∈ I, ∑ _q ∈ I, ∑ _r ∈ I, ∑ _s ∈ I, (1 : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; ring
      _ = ∑ p ∈ I, ∑ q ∈ I, ∑ r ∈ I, ∑ s ∈ I, χ[({z, p, q, r, s} : Finset V) ∉ G.edges] := by
          refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq =>
            Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => ?_
          rw [ite_eq_left]
          intro he
          refine indep_nbhd hG hT he fun v hv => ?_
          rw [mem_nbhd]
          simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact hz
          · exact (mem_filter.1 hp).2
          · exact (mem_filter.1 hq).2
          · exact (mem_filter.1 hr).2
          · exact (mem_filter.1 hs).2
      _ ≤ _ := sum4_mono (filter_subset _ _) _ fun p q r s => chi_nonneg _
      _ ≤ t ^ 4 := H
  exact le_of_pow_le_pow_left₀ (by norm_num) ht h1

omit [Fintype V] [DecidableEq V] in
/-- Move the outer sum to the inside. -/
theorem pull4 {ι : Type} (e : Finset ι) (S₁ S₂ S₃ S₄ : Finset V) (f : ι → V → V → V → V → ℝ) :
    ∑ v ∈ e, ∑ z ∈ S₁, ∑ p ∈ S₂, ∑ q ∈ S₃, ∑ r ∈ S₄, f v z p q r =
      ∑ z ∈ S₁, ∑ p ∈ S₂, ∑ q ∈ S₃, ∑ r ∈ S₄, ∑ v ∈ e, f v z p q r := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]

omit [Fintype V] [DecidableEq V] in
/-- Exchange the first two and the last two sums. -/
theorem swap22 (S : Finset V) (f : V → V → V → V → ℝ) :
    ∑ p ∈ S, ∑ q ∈ S, ∑ r ∈ S, ∑ s ∈ S, f p q r s =
      ∑ r ∈ S, ∑ s ∈ S, ∑ p ∈ S, ∑ q ∈ S, f p q r s := by
  have h1 : ∀ p, ∑ q ∈ S, ∑ r ∈ S, ∑ s ∈ S, f p q r s = ∑ r ∈ S, ∑ s ∈ S, ∑ q ∈ S, f p q r s := by
    intro p
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
  simp only [h1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_comm

/-- If the links of five vertices `v ∈ e` each miss at most `κ` of the quadruples in `S₁ × S₂ × S₃ × S₄`, and `5 κ` is
less than the number of all quadruples, then `e` is not an edge. -/
theorem no_edge {G : FiveGraph V} (hG : G.IndepNbhds) {e S₁ S₂ S₃ S₄ : Finset V} {κ : ℝ}
    (H : ∀ v ∈ e, ∑ z ∈ S₁, ∑ p ∈ S₂, ∑ q ∈ S₃, ∑ r ∈ S₄,
      χ[({v, z, p, q, r} : Finset V) ∉ G.edges] ≤ κ)
    (hκ : 5 * κ < S₁.card * (S₂.card * (S₃.card * S₄.card))) : e ∉ G.edges := by
  intro he
  have h1 : (S₁.card * (S₂.card * (S₃.card * S₄.card)) : ℝ) ≤
      ∑ v ∈ e, ∑ z ∈ S₁, ∑ p ∈ S₂, ∑ q ∈ S₃, ∑ r ∈ S₄,
        χ[({v, z, p, q, r} : Finset V) ∉ G.edges] := by
    rw [pull4]
    calc (S₁.card * (S₂.card * (S₃.card * S₄.card)) : ℝ) =
          ∑ _z ∈ S₁, ∑ _p ∈ S₂, ∑ _q ∈ S₃, ∑ _r ∈ S₄, (1 : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := by
          refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
            Finset.sum_le_sum fun r _ => ?_
          have h2 := indep_nbhd hG (Finset.card_le_four (a := z) (b := p) (c := q) (d := r)) he
          obtain ⟨v, hv, hv'⟩ := Finset.not_subset.1 h2
          rw [mem_nbhd] at hv'
          have h3 := Finset.single_le_sum (f := fun v => χ[({v, z, p, q, r} : Finset V) ∉ G.edges])
            (fun v _ => chi_nonneg _) hv
          rwa [ite_eq_left hv'] at h3
  have h2 := Finset.sum_le_sum H
  rw [Finset.sum_const, G.card_eq_five e he, nsmul_eq_mul] at h2
  push_cast at h2
  linarith

omit [Fintype V] [DecidableEq V] in
/-- A 3-graph `H` with `h` ordered edges has at most `2 l h + (h / l) ^ 2` ordered copies of `K₄⁽³⁾`. -/
theorem few_K4 (A : Finset V) (H : V → V → V → Prop) [∀ p q r, Decidable (H p q r)]
    (h1 : ∀ p q r, H p q r → H q r p) {l : ℝ} (hl : 0 < l) :
    ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[H p q r ∧ H p q s ∧ H p r s ∧ H q r s] ≤
      2 * l * (∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, χ[H p q r]) +
        ((∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, χ[H p q r]) / l) ^ 2 := by
  classical
  set d : V → V → ℝ := fun p q => ∑ r ∈ A, χ[H p q r] with hd
  have hd0 : ∀ p q, 0 ≤ d p q := fun p q => Finset.sum_nonneg fun r _ => chi_nonneg _
  set h := ∑ p ∈ A, ∑ q ∈ A, d p q with hh
  have key : ∀ p q r s, χ[H p q r ∧ H p q s ∧ H p r s ∧ H q r s] ≤
      χ[d p q ≤ l] * (χ[H p q r] * χ[H p q s]) + χ[d r s ≤ l] * (χ[H r s p] * χ[H r s q]) +
        χ[l < d p q] * χ[l < d r s] := by
    intro p q r s
    by_cases h0 : H p q r ∧ H p q s ∧ H p r s ∧ H q r s
    · obtain ⟨a1, a2, a3, a4⟩ := h0
      have a5 := h1 _ _ _ a3
      have a6 := h1 _ _ _ a4
      rcases le_or_gt (d p q) l with h3 | h3 <;> rcases le_or_gt (d r s) l with h4 | h4 <;>
        simp [a1, a2, a3, a4, a5, a6, h3, h4, not_lt.2, not_le.2]
    · rw [ite_eq_right h0]
      have c1 := chi_nonneg (d p q ≤ l)
      have c2 := chi_nonneg (d r s ≤ l)
      have c3 := chi_nonneg (l < d p q)
      have c4 := chi_nonneg (l < d r s)
      have c5 := chi_nonneg (H p q r)
      have c6 := chi_nonneg (H p q s)
      have c7 := chi_nonneg (H r s p)
      have c8 := chi_nonneg (H r s q)
      positivity
  have s1 : ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[d p q ≤ l] * (χ[H p q r] * χ[H p q s]) ≤ l * h := by
    rw [hh, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    change χ[d p q ≤ l] * (d p q * d p q) ≤ l * d p q
    split_ifs with h3
    · rw [one_mul]; exact mul_le_mul_of_nonneg_right h3 (hd0 p q)
    · rw [zero_mul]; exact mul_nonneg hl.le (hd0 p q)
  have s2 : ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[d r s ≤ l] * (χ[H r s p] * χ[H r s q]) ≤ l * h := by
    rw [swap22]; exact s1
  have s3 : ∑ p ∈ A, ∑ q ∈ A, χ[l < d p q] ≤ h / l := by
    rw [le_div_iff₀ hl, hh, Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun q _ => ?_
    split_ifs with h3
    · linarith
    · rw [zero_mul]; exact hd0 p q
  have s4 : ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[l < d p q] * χ[l < d r s] =
      (∑ p ∈ A, ∑ q ∈ A, χ[l < d p q]) ^ 2 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    rw [sq]
  have s5 : (∑ p ∈ A, ∑ q ∈ A, χ[l < d p q]) ^ 2 ≤ (h / l) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => chi_nonneg _) s3 2
  refine (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ =>
    Finset.sum_le_sum fun s _ => key p q r s).trans ?_
  simp only [Finset.sum_add_distrib]
  rw [s4]
  linarith

/-! ### The main estimates -/

/-- The 5-sets that are not edges. -/
def nonEdges (G : FiveGraph V) : Finset (Finset V) := (univ : Finset V).powersetCard 5 \ G.edges

theorem mem_nonEdges {G : FiveGraph V} {e : Finset V} : e ∈ nonEdges G ↔ e.card = 5 ∧ e ∉ G.edges := by
  simp [nonEdges, mem_powersetCard]

/-- For a 4-set `T` all but at most `t + k` elements `s` of `A` give missing edges `T + s`, where `t` bounds the number
of neighbours of `T` in `A` and `k` bounds `|T ∩ A|`. -/
theorem many_missing {G : FiveGraph V} {A T : Finset V} (hT : T.card = 4) {t k : ℝ}
    (ht : ((A.filter fun s => insert s T ∈ G.edges).card : ℝ) ≤ t) (hk : ((T ∩ A).card : ℝ) ≤ k) :
    (A.card : ℝ) - k - t ≤ ∑ s ∈ A, χ[insert s T ∈ nonEdges G] := by
  rw [sum_chi]
  have h1 : A ⊆ (A.filter fun s => insert s T ∈ nonEdges G) ∪
      ((A.filter fun s => insert s T ∈ G.edges) ∪ (T ∩ A)) := by
    intro s hs
    simp only [mem_union, mem_filter, mem_inter, mem_nonEdges, hs, true_and, and_true]
    by_cases h2 : s ∈ T
    · exact Or.inr (Or.inr h2)
    · rw [Finset.card_insert_of_notMem h2, hT]
      tauto
  have h2 := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have h3 : (A.card : ℝ) ≤ (A.filter fun s => insert s T ∈ nonEdges G).card +
      ((A.filter fun s => insert s T ∈ G.edges).card + (T ∩ A).card) := by exact_mod_cast h2
  linarith

section
variable {G : FiveGraph V} (hG : G.IndepNbhds) {A B : Finset V} (hAB : Disjoint A B) {n : ℝ}
  (hn : 10000 ≤ n) (hA : 65 / 100 * n ≤ A.card)
  (H : ∀ v ∈ B, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A,
    χ[({v, p, q, r, s} : Finset V) ∉ G.edges] ≤ (n / 50) ^ 4)
include hG hAB hn hA H

/-- Missing edges through `z ∈ B` with four vertices in `A`, compared with the number of bad 4-sets through `z`. -/
theorem missing_one {z : V} (hz : z ∈ B) :
    8 / 10 * n * (∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, χ[∃ w ∈ B, ({w, z, p, q, r} : Finset V) ∈ G.edges]) ≤
      ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[({z, p, q, r, s} : Finset V) ∈ nonEdges G] := by
  set Bad : V → V → V → Prop := fun p q r => ∃ w ∈ B, ({w, z, p, q, r} : Finset V) ∈ G.edges with hBad
  set ms : V → V → V → V → Prop := fun p q r s => ({z, p, q, r, s} : Finset V) ∈ nonEdges G with hms
  set h := ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, χ[Bad p q r] with hh
  set m := ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[ms p q r s] with hm
  have hd := Finset.disjoint_left.1 hAB
  have hzA : z ∉ A := fun h => hd h hz
  have h0 : 0 ≤ h := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => Finset.sum_nonneg
    fun r _ => chi_nonneg _
  have b1 : ∀ p q r, Bad p q r → Bad q r p := by
    rintro p q r ⟨w, hw, he⟩
    refine ⟨w, hw, ?_⟩
    convert he using 1
    ext x; simp only [mem_insert, mem_singleton]; tauto
  have m1 : ∀ p q r s, ms p q s r ↔ ms p q r s := by
    intro p q r s
    have : ({z, p, q, s, r} : Finset V) = {z, p, q, r, s} := by
      ext x; simp only [mem_insert, mem_singleton]; tauto
    simp only [hms, this]
  have m2 : ∀ p q r s, ms q r s p ↔ ms p q r s := by
    intro p q r s
    have : ({z, q, r, s, p} : Finset V) = {z, p, q, r, s} := by
      ext x; simp only [mem_insert, mem_singleton]; tauto
    simp only [hms, this]
  have ext1 : ∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, (629 / 1000 * n) * χ[Bad p q r] ≤
      ∑ s ∈ A, χ[Bad p q r] * χ[ms p q r s] := by
    intro p hp q hq r hr
    rw [← Finset.mul_sum]
    by_cases hb : Bad p q r
    · rw [ite_eq_left hb, mul_one, one_mul]
      obtain ⟨w, hw, he⟩ := hb
      have h5 := G.card_eq_five _ he
      have h4 : ({z, p, q, r} : Finset V).card = 4 := by
        have h6 := Finset.card_insert_le w ({z, p, q, r} : Finset V)
        have h7 : ({z, p, q, r} : Finset V).card ≤ 4 := Finset.card_le_four
        omega
      have h8 := few_nbrs hG h4.le he A (t := n / 50) (by linarith) (H w hw)
      have h9 : ((({z, p, q, r} : Finset V) ∩ A).card : ℝ) ≤ 3 := by
        have : ({z, p, q, r} : Finset V) ∩ A ⊆ {p, q, r} := by
          intro x hx
          simp only [mem_inter, mem_insert, mem_singleton] at hx ⊢
          rcases hx with ⟨rfl | hx, hxA⟩
          · exact absurd hxA hzA
          · exact hx
        exact_mod_cast (Finset.card_le_card this).trans Finset.card_le_three
      have h10 := many_missing (A := A) h4 h8 h9
      have h11 : ∑ s ∈ A, χ[insert s ({z, p, q, r} : Finset V) ∈ nonEdges G] = ∑ s ∈ A, χ[ms p q r s] := by
        refine Finset.sum_congr rfl fun s _ => ?_
        have : insert s ({z, p, q, r} : Finset V) = {z, p, q, r, s} := by
          ext x; simp only [mem_insert, mem_singleton]; tauto
        simp only [hms, this]
      rw [h11] at h10
      linarith
    · rw [ite_eq_right hb]; simp
  have e1 : (629 / 1000 * n) * h ≤ ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[Bad p q r] * χ[ms p q r s] := by
    rw [hh]
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun r hr => by
      simpa only [Finset.mul_sum] using ext1 p hp q hq r hr
  have e2 : ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[Bad p q s] * χ[ms p q r s] =
      ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[Bad p q r] * χ[ms p q r s] := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [chi_congr (m1 p q r s)]
  have rot : ∀ f : V → V → V → V → ℝ, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, f q r s p =
      ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, f p q r s := by
    intro f
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
  have e3 : ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[Bad q r s] * χ[ms p q r s] =
      ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[Bad p q r] * χ[ms p q r s] := by
    rw [← rot fun p q r s => χ[Bad p q r] * χ[ms p q r s]]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [chi_congr (m2 p q r s)]
  have e4 : ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[Bad p r s] * χ[ms p q r s] =
      ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[Bad p q r] * χ[ms p q r s] := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    have : ms p s q r ↔ ms p q r s := by
      have : ({z, p, s, q, r} : Finset V) = {z, p, q, r, s} := by
        ext x; simp only [mem_insert, mem_singleton]; tauto
      simp only [hms, this]
    rw [chi_congr this]
  have pt : ∀ p q r s, χ[Bad p q r] * χ[ms p q r s] + χ[Bad p q s] * χ[ms p q r s] +
      χ[Bad p r s] * χ[ms p q r s] + χ[Bad q r s] * χ[ms p q r s] ≤
      3 * χ[ms p q r s] + χ[Bad p q r ∧ Bad p q s ∧ Bad p r s ∧ Bad q r s] := by
    intro p q r s
    by_cases a1 : Bad p q r <;> by_cases a2 : Bad p q s <;> by_cases a3 : Bad p r s <;>
      by_cases a4 : Bad q r s <;> by_cases a5 : ms p q r s <;> simp [a1, a2, a3, a4, a5] <;> norm_num
  have e5 : 4 * (∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[Bad p q r] * χ[ms p q r s]) ≤ 3 * m +
      ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[Bad p q r ∧ Bad p q s ∧ Bad p r s ∧ Bad q r s] := by
    have := Finset.sum_le_sum fun p (_ : p ∈ A) => Finset.sum_le_sum fun q (_ : q ∈ A) =>
      Finset.sum_le_sum fun r (_ : r ∈ A) => Finset.sum_le_sum fun s (_ : s ∈ A) => pt p q r s
    have h3 : ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, 3 * χ[ms p q r s] = 3 * m := by
      simp only [hm, Finset.mul_sum]
    simp only [Finset.sum_add_distrib] at this
    rw [h3] at this
    linarith
  have e6 := few_K4 A Bad b1 (l := n / 100) (by linarith)
  rw [← hh] at e6
  have e7 : ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[Bad p q r] * χ[ms p q r s] ≤ m :=
    Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ =>
      Finset.sum_le_sum fun s _ => mul_le_of_le_one_left (chi_nonneg _) (chi_le_one _)
  have e8 : m ≤ (n / 50) ^ 4 := (H z hz).trans' <|
    Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ =>
      Finset.sum_le_sum fun s _ => chi_mono fun h => (mem_nonEdges.1 h).2
  have hn0 : 0 < n := by linarith
  have e9 : h ≤ 3 / 10 ^ 7 * n ^ 3 := by
    have h1 : (629 / 1000 * n) * h ≤ (629 / 1000 * n) * (3 / 10 ^ 7 * n ^ 3) := by
      refine (e1.trans (e7.trans e8)).trans ?_
      have : 0 ≤ n ^ 4 := by positivity
      nlinarith
    exact le_of_mul_le_mul_left h1 (by positivity)
  have e10 : (h / (n / 100)) ^ 2 ≤ 3 / 1000 * n * h := by
    have h1 : (h / (n / 100)) ^ 2 = h * (10 ^ 4 * h / n ^ 2) := by field_simp; ring
    have h2 : 10 ^ 4 * h / n ^ 2 ≤ 3 / 1000 * n := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    rw [h1]
    nlinarith
  nlinarith

/-- Missing edges with three vertices in `B`, compared with the number of bad 4-sets with three vertices in `B`. -/
theorem missing_three {x y z : V} (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) :
    629 / 1000 * n * (∑ p ∈ A, χ[∃ w ∈ B, ({w, x, y, z, p} : Finset V) ∈ G.edges]) ≤
      ∑ p ∈ A, ∑ q ∈ A, χ[({x, y, z, p, q} : Finset V) ∈ nonEdges G] := by
  have hd := Finset.disjoint_left.1 hAB
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hb : ∃ w ∈ B, ({w, x, y, z, p} : Finset V) ∈ G.edges
  · rw [ite_eq_left hb, mul_one]
    obtain ⟨w, hw, he⟩ := hb
    have h5 := G.card_eq_five _ he
    have h4 : ({x, y, z, p} : Finset V).card = 4 := by
      have h6 := Finset.card_insert_le w ({x, y, z, p} : Finset V)
      have h7 : ({x, y, z, p} : Finset V).card ≤ 4 := Finset.card_le_four
      omega
    have h8 := few_nbrs hG h4.le he A (t := n / 50) (by linarith) (H w hw)
    have h9 : ((({x, y, z, p} : Finset V) ∩ A).card : ℝ) ≤ 1 := by
      have : ({x, y, z, p} : Finset V) ∩ A ⊆ {p} := by
        intro v hv
        simp only [mem_inter, mem_insert, mem_singleton] at hv ⊢
        rcases hv with ⟨rfl | rfl | rfl | h, hvA⟩
        · exact absurd hx (hd hvA)
        · exact absurd hy (hd hvA)
        · exact absurd hz (hd hvA)
        · exact h
      exact_mod_cast (Finset.card_le_card this).trans (Finset.card_singleton p).le
    have h10 := many_missing (A := A) h4 h8 h9
    have h11 : ∑ s ∈ A, χ[insert s ({x, y, z, p} : Finset V) ∈ nonEdges G] =
        ∑ q ∈ A, χ[({x, y, z, p, q} : Finset V) ∈ nonEdges G] := by
      refine Finset.sum_congr rfl fun s _ => ?_
      have : insert s ({x, y, z, p} : Finset V) = {x, y, z, p, s} := by
        ext v; simp only [mem_insert, mem_singleton]; tauto
      rw [this]
    rw [h11] at h10
    linarith
  · rw [ite_eq_right hb, mul_zero]
    exact Finset.sum_nonneg fun q _ => chi_nonneg _

end

/-- The edges of the odd 5-graph with the parts `A` and `B`, which need not cover the vertex set. -/
def oddIn (A B : Finset V) : Finset (Finset V) :=
  ((univ : Finset V).powersetCard 5).filter fun e =>
    ((e ∩ A).card = 4 ∧ (e ∩ B).card = 1) ∨ ((e ∩ A).card = 2 ∧ (e ∩ B).card = 3)

theorem mem_oddIn {A B e : Finset V} : e ∈ oddIn A B ↔ e.card = 5 ∧
    (((e ∩ A).card = 4 ∧ (e ∩ B).card = 1) ∨ ((e ∩ A).card = 2 ∧ (e ∩ B).card = 3)) := by
  simp [oddIn, mem_powersetCard]

/-- The edges outside of `O(A, B)` are fewer than the missing edges, if all links are close to the prescribed ones. -/
theorem close_case {G : FiveGraph V} (hG : G.IndepNbhds) {A B : Finset V} (hAB : Disjoint A B)
    (hsub : ∀ e ∈ G.edges, e ⊆ A ∪ B) {n : ℝ}
    (hn : 10000 ≤ n) (hA : 65 / 100 * n ≤ A.card) (hB : 3 / 10 * n ≤ B.card) (hB' : B.card ≤ 34 / 100 * n)
    (H₁ : ∀ v ∈ A, ∑ z ∈ B, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A,
      χ[({v, z, p, q, r} : Finset V) ∉ G.edges] ≤ (n / 50) ^ 4)
    (H₂ : ∀ v ∈ B, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A,
      χ[({v, p, q, r, s} : Finset V) ∉ G.edges] ≤ (n / 50) ^ 4) :
    10 * ((G.edges \ oddIn A B).card : ℝ) ≤ 9 * (oddIn A B \ G.edges).card := by
  have hn0 : 0 < n := by linarith
  have hd := Finset.disjoint_left.1 hAB
  -- the parts are independent
  have hA3 : (65 / 100 * n) ^ 3 ≤ (A.card : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hA 3
  have i1 : ∀ e ∈ G.edges, ¬ e ⊆ A := by
    intro e he hs
    refine no_edge hG (fun v hv => H₁ v (hs hv)) ?_ he
    have h1 : 3 / 10 * n * (65 / 100 * n) ^ 3 ≤ B.card * (A.card : ℝ) ^ 3 :=
      mul_le_mul hB hA3 (by positivity) (by positivity)
    have : 0 < n ^ 4 := by positivity
    calc 5 * (n / 50) ^ 4 < 3 / 10 * n * (65 / 100 * n) ^ 3 := by nlinarith
      _ ≤ _ := h1
      _ = _ := by ring
  have i2 : ∀ e ∈ G.edges, ¬ e ⊆ B := by
    intro e he hs
    refine no_edge hG (fun v hv => H₂ v (hs hv)) ?_ he
    have h1 : 65 / 100 * n * (65 / 100 * n) ^ 3 ≤ A.card * (A.card : ℝ) ^ 3 :=
      mul_le_mul hA hA3 (by positivity) (by positivity)
    have : 0 < n ^ 4 := by positivity
    calc 5 * (n / 50) ^ 4 < 65 / 100 * n * (65 / 100 * n) ^ 3 := by nlinarith
      _ ≤ _ := h1
      _ = _ := by ring
  have hG5 : ∀ e ∈ G.edges, e.card = 5 := G.card_eq_five
  have hN5 : ∀ e ∈ nonEdges G, e.card = 5 := fun e he => (mem_nonEdges.1 he).1
  -- one vertex in `B`
  set Z₁ := ∑ z ∈ B, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, χ[∃ w ∈ B, ({w, z, p, q, r} : Finset V) ∈ G.edges] with hZ₁
  have hZ₁0 : 0 ≤ Z₁ := Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
    Finset.sum_nonneg fun r _ => chi_nonneg _
  have w2 : 12 * ((typ A B G.edges 3 2).card : ℝ) ≤ B.card * Z₁ := by
    rw [← count32 hAB _ hG5, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun p _ =>
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ => chi_mono fun h => ⟨w, hw, h⟩
  have m1 : 8 / 10 * n * Z₁ ≤ 24 * (typ A B (nonEdges G) 4 1).card := by
    rw [← count41 hAB _ hN5, hZ₁, Finset.mul_sum]
    exact Finset.sum_le_sum fun z hz => missing_one hG hAB hn hA H₂ hz
  -- three vertices in `B`
  set Z₃ := ∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B, ∑ p ∈ A, χ[∃ w ∈ B, ({w, x, y, z, p} : Finset V) ∈ G.edges] with hZ₃
  have hZ₃0 : 0 ≤ Z₃ := Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
    Finset.sum_nonneg fun r _ => chi_nonneg _
  have w4 : 24 * ((typ A B G.edges 1 4).card : ℝ) ≤ B.card * Z₃ := by
    rw [← count14 hAB _ hG5, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun p _ =>
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ => chi_mono fun h => ⟨w, hw, h⟩
  have m3 : 629 / 1000 * n * Z₃ ≤ 12 * (typ A B (nonEdges G) 2 3).card := by
    rw [← count23 hAB _ hN5, hZ₃]
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z hz => by
      simpa only [Finset.mul_sum] using missing_three hG hAB hn hA H₂ hx hy hz
  -- comparison
  have c1 : (G.edges \ oddIn A B).card ≤ (typ A B G.edges 3 2).card + (typ A B G.edges 1 4).card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro e he
    obtain ⟨he, h1⟩ := mem_sdiff.1 he
    have h5 := G.card_eq_five e he
    have h6 : (e ∩ A).card + (e ∩ B).card = 5 := by
      rw [← h5, ← Finset.card_union_of_disjoint, ← Finset.inter_union_distrib_left,
        Finset.inter_eq_left.2 (hsub e he)]
      exact hAB.mono inter_subset_right inter_subset_right
    have h7 : (e ∩ A).card ≠ 5 := by
      intro h
      refine i1 e he (Finset.inter_eq_left.1 (Finset.eq_of_subset_of_card_le inter_subset_left ?_))
      omega
    have h8 : (e ∩ B).card ≠ 5 := by
      intro h
      refine i2 e he (Finset.inter_eq_left.1 (Finset.eq_of_subset_of_card_le inter_subset_left ?_))
      omega
    rw [mem_oddIn] at h1
    simp only [h5, true_and] at h1
    simp only [mem_union, mem_typ, he, true_and]
    omega
  have c2 : (typ A B (nonEdges G) 4 1).card + (typ A B (nonEdges G) 2 3).card ≤ (oddIn A B \ G.edges).card := by
    rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun e he => ?_
      simp only [mem_union, mem_typ, mem_nonEdges] at he
      simp only [mem_sdiff, mem_oddIn]
      tauto
    · rw [Finset.disjoint_left]
      intro e h1 h2
      have h1 := (mem_typ.1 h1).2
      have h2 := (mem_typ.1 h2).2
      omega
  have c1' : ((G.edges \ oddIn A B).card : ℝ) ≤ (typ A B G.edges 3 2).card + (typ A B G.edges 1 4).card := by
    exact_mod_cast c1
  have c2' : ((typ A B (nonEdges G) 4 1).card : ℝ) + (typ A B (nonEdges G) 2 3).card ≤
      (oddIn A B \ G.edges).card := by exact_mod_cast c2
  have d1 := mul_le_mul_of_nonneg_right hB' hZ₁0
  have d2 := mul_le_mul_of_nonneg_right hB' hZ₃0
  have d3 : 0 ≤ n * Z₁ := by positivity
  have d4 : 0 ≤ n * Z₃ := by positivity
  nlinarith

end Turan5.Local
