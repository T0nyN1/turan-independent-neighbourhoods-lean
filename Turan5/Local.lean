import Turan5.Stable
import Turan5.Local.Assemble

/-!
# Theorem 4.3: the local comparison for `p = 1`

`localComparison` with the constants `ε = 10 ^ (-57)`, `c = 1 / (96 * 10 ^ 7)`, `C = 240 * 10 ^ 7`, `n₀ = 10 ^ 60`.

* `Local/Count.lean`: numbers of sets by ordered tuples;
* `Local/Close.lean`: all links are close to the prescribed ones;
* `Local/Link.lean`: the degree of a vertex whose link is far from both prescribed links;
* `Local/Wrong.lean`: few vertices have a link that does not fit;
* `Local/Assemble.lean`: deletion of the exceptional vertices.
-/

namespace Turan5

open Finset Local

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The local comparison on an arbitrary vertex set. -/
theorem local_general {G : FiveGraph V} (hG : G.IndepNbhds) (A : Finset V) {n : ℝ}
    (hn : ((Fintype.card V : ℕ) : ℝ) = n) (hn1 : 10 ^ 60 ≤ n) (hA : |(A.card : ℝ) / n - 2 / 3| ≤ 1 / 10 ^ 57)
    (hD : (dist G (odd A) : ℝ) ≤ 1 / 10 ^ 57 * n ^ 5) :
    ∃ A' : Finset V, ((symmDiff A A').card : ℝ) ≤ 240 * 10 ^ 7 * (dist G (odd A) / n ^ 4) ∧
      1 / (96 * 10 ^ 7) * dist G (odd A') ≤ ((odd A').edges.card : ℝ) - G.edges.card := by
  classical
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn1
  have hn3 : 0 < n ^ 3 := by positivity
  have hn4 : 0 < n ^ 4 := by positivity
  have hn5 : 0 < n ^ 5 := by positivity
  -- the sizes of the parts
  have hAB : (A.card : ℝ) + Aᶜ.card = n := by
    rw [← hn]; exact_mod_cast Finset.card_add_card_compl A
  have hA1 : (2 / 3 - 1 / 10 ^ 57) * n ≤ A.card := by
    have := (abs_le.1 hA).1
    rw [← le_div_iff₀ hn0]; linarith
  have hA2 : (A.card : ℝ) ≤ (2 / 3 + 1 / 10 ^ 57) * n := by
    have := (abs_le.1 hA).2
    rw [← div_le_iff₀ hn0]; linarith
  -- the vertices whose link does not fit
  set t : ℝ := 1 / 10 ^ 7 * n ^ 4 with ht
  set Y := wrong G A t with hY
  have hYc : (Y.card : ℝ) ≤ 240 * 10 ^ 7 * (dist G (odd A) / n ^ 4) := by
    have := card_wrong (G := G) (A := A) (τ := 1 / 10 ^ 7) (by norm_num) (by norm_num)
      (by rw [hn]; linarith) (by rw [hn]; linarith) (by rw [hn]; linarith)
    rw [hn] at this
    refine this.trans (le_of_eq ?_)
    norm_num
  have hYn : (Y.card : ℝ) ≤ 1 / 10 ^ 10 * n := by
    refine hYc.trans ?_
    have h1 : (dist G (odd A) : ℝ) / n ^ 4 ≤ 1 / 10 ^ 57 * n := by
      rw [div_le_iff₀ hn4]; refine hD.trans (le_of_eq ?_); ring
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 240 * 10 ^ 7 by norm_num)
    linarith
  -- the new partition
  set A₂ : Finset V := univ.filter fun v => miss₁ G A v ≤ t with hA₂
  set B₂ : Finset V := univ.filter fun v => t < miss₁ G A v ∧ miss₀ G A v ≤ t with hB₂
  set X : Finset V := univ.filter fun v => t < miss₁ G A v ∧ t < miss₀ G A v with hX
  have mA : ∀ v, v ∈ A₂ ↔ miss₁ G A v ≤ t := fun v => by simp [hA₂]
  have mB : ∀ v, v ∈ B₂ ↔ t < miss₁ G A v ∧ miss₀ G A v ≤ t := fun v => by simp [hB₂]
  have mX : ∀ v, v ∈ X ↔ t < miss₁ G A v ∧ t < miss₀ G A v := fun v => by simp [hX]
  have mY : ∀ v, v ∈ Y ↔ (v ∈ A ∧ t < miss₁ G A v) ∨ (v ∉ A ∧ (t < miss₀ G A v ∨ miss₁ G A v ≤ t)) :=
    fun v => mem_wrong
  have h1 : Disjoint A₂ B₂ := Finset.disjoint_left.2 fun v h h' =>
    absurd ((mA v).1 h) (not_le.2 ((mB v).1 h').1)
  have h2 : Disjoint A₂ X := Finset.disjoint_left.2 fun v h h' =>
    absurd ((mA v).1 h) (not_le.2 ((mX v).1 h').1)
  have h3 : Disjoint B₂ X := Finset.disjoint_left.2 fun v h h' =>
    absurd ((mB v).1 h).2 (not_le.2 ((mX v).1 h').2)
  have hU : ∀ v, v ∈ A₂ ∨ v ∈ B₂ ∨ v ∈ X := by
    intro v
    rw [mA, mB, mX]
    rcases le_or_gt (miss₁ G A v) t with h | h
    · exact Or.inl h
    · rcases le_or_gt (miss₀ G A v) t with h' | h'
      · exact Or.inr (Or.inl ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h, h'⟩)
  have s1 : A₂ ⊆ A ∪ Y := by
    intro v hv
    rw [mA] at hv
    rw [mem_union, mY]
    by_cases h : v ∈ A
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h, Or.inr hv⟩)
  have s2 : B₂ ⊆ Aᶜ ∪ Y := by
    intro v hv
    rw [mB] at hv
    rw [mem_union, mY, mem_compl]
    by_cases h : v ∈ A
    · exact Or.inr (Or.inl ⟨h, hv.1⟩)
    · exact Or.inl h
  have s3 : A ⊆ A₂ ∪ Y := by
    intro v hv
    rw [mem_union, mY, mA]
    rcases le_or_gt (miss₁ G A v) t with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hv, h⟩)
  have s4 : Aᶜ ⊆ B₂ ∪ Y := by
    intro v hv
    rw [mem_compl] at hv
    rw [mem_union, mY, mB]
    rcases le_or_gt (miss₁ G A v) t with h | h
    · exact Or.inr (Or.inr ⟨hv, Or.inr h⟩)
    · rcases le_or_gt (miss₀ G A v) t with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr (Or.inr ⟨hv, Or.inl h'⟩)
  have s5 : symmDiff A B₂ᶜ ⊆ Y := by
    intro v hv
    rw [Finset.mem_symmDiff, mem_compl, not_not] at hv
    rcases hv with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact (mY v).2 (Or.inl ⟨h, ((mB v).1 h').1⟩)
    · rcases mem_union.1 (s4 (mem_compl.2 h')) with h4 | h4
      · exact absurd h4 h
      · exact h4
  have card_un : ∀ S T : Finset V, S ⊆ T ∪ Y → (S.card : ℝ) ≤ T.card + Y.card := by
    intro S T h
    exact_mod_cast (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  have c1 := card_un _ _ s1
  have c2 := card_un _ _ s2
  have c3 := card_un _ _ s3
  have c4 := card_un _ _ s4
  -- the 5-graph without the exceptional vertices
  have hdel : ∀ e : Finset V, (∀ v ∈ e, v ∈ A₂ ∨ v ∈ B₂) →
      (e ∉ (del G X).edges ↔ e ∉ G.edges) := by
    intro e he
    refine not_congr ⟨fun h => (mem_filter.1 h).1, fun h => mem_filter.2 ⟨h, ?_⟩⟩
    refine Finset.disjoint_left.2 fun v hv hvX => ?_
    rcases he v hv with h' | h'
    · exact Finset.disjoint_left.1 h2 h' hvX
    · exact Finset.disjoint_left.1 h3 h' hvX
  have hYt : t + 4 * Y.card * n ^ 3 ≤ (n / 50) ^ 4 := by
    have := mul_le_mul_of_nonneg_right hYn hn3.le
    have e1 : (n / 50) ^ 4 = 1 / 6250000 * n ^ 4 := by ring
    have e2 : 1 / 10 ^ 10 * n * n ^ 3 = 1 / 10 ^ 10 * n ^ 4 := by ring
    rw [e1, ht]; rw [e2] at this
    linarith
  have H₁ : ∀ v ∈ A₂, ∑ z ∈ B₂, ∑ p ∈ A₂, ∑ q ∈ A₂, ∑ r ∈ A₂,
      χ[({v, z, p, q, r} : Finset V) ∉ (del G X).edges] ≤ (n / 50) ^ 4 := by
    intro v hv
    have e1 := transfer s2 s1 s1 s1 (fun z p q r => χ[({v, z, p, q, r} : Finset V) ∉ G.edges])
      (fun _ _ _ _ => chi_nonneg _) fun _ _ _ _ => chi_le_one _
    rw [hn] at e1
    refine le_trans (le_of_eq ?_) (e1.trans ((add_le_add_left ((mA v).1 hv) _).trans hYt))
    refine Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq =>
      Finset.sum_congr rfl fun r hr => chi_congr (hdel _ fun w hw => ?_)
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> tauto
  have H₂ : ∀ v ∈ B₂, ∑ p ∈ A₂, ∑ q ∈ A₂, ∑ r ∈ A₂, ∑ s ∈ A₂,
      χ[({v, p, q, r, s} : Finset V) ∉ (del G X).edges] ≤ (n / 50) ^ 4 := by
    intro v hv
    have e1 := transfer s1 s1 s1 s1 (fun z p q r => χ[({v, z, p, q, r} : Finset V) ∉ G.edges])
      (fun _ _ _ _ => chi_nonneg _) fun _ _ _ _ => chi_le_one _
    rw [hn] at e1
    refine le_trans (le_of_eq ?_) (e1.trans ((add_le_add_left ((mB v).1 hv).2 _).trans hYt))
    refine Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq =>
      Finset.sum_congr rfl fun r hr => chi_congr (hdel _ fun w hw => ?_)
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> tauto
  have hclose := close_case (del_indep hG X) h1 (fun e he v hv => by
      have h4 := Finset.disjoint_left.1 (mem_filter.1 he).2 hv
      rcases hU v with h | h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ h
      · exact absurd h h4) (n := n) (by linarith) (by linarith) (by linarith) (by linarith) H₁ H₂
  -- the exceptional vertices
  have hbig : 24 * (dist G (odd A) : ℝ) + 10 * n ^ 4 < (1 / 10 ^ 11 * n) ^ 5 := by
    have e1 : (1 / 10 ^ 11 * n) ^ 5 = 1 / 10 ^ 55 * n ^ 5 := by ring
    have e2 : 10 ^ 60 * n ^ 4 ≤ n ^ 5 := by
      have := mul_le_mul_of_nonneg_right hn1 hn4.le
      calc _ ≤ n * n ^ 4 := this
        _ = _ := by ring
    rw [e1]
    linarith
  have hM₁ := lt_of_le_of_lt (total₁ (G := G) (A := A)) (by rw [hn]; exact hbig)
  have hM₃ := lt_of_le_of_lt (total₃ (G := G) (A := A)) (by rw [hn]; exact hbig)
  have hdeg : ∀ x ∈ X, (deg G x : ℝ) ≤ (40 / 81 + 1000 * (1 / 10 ^ 11) - 1 / 10 ^ 7) * n ^ 4 / 24 := by
    intro x hx
    have := link_bound hG (disjoint_compl_right (a := A)) (Finset.union_compl A) (n := n) (δ := 1 / 10 ^ 11)
      (μ := 1 / 10 ^ 7) hn0 (by norm_num) (by norm_num) hAB (hA.trans (by norm_num)) hM₁ hM₃ x
      ((mX x).1 hx).1.le ((mX x).1 hx).2.le
    linarith
  have a1 : (2 / 3 - 1 / 10 ^ 9) * n ≤ A₂.card := by linarith
  have b1 : (1 / 3 - 1 / 10 ^ 9) * n ≤ B₂.card := by linarith
  have hd : (40 / 81 + 1000 * (1 / 10 ^ 11) - 1 / 10 ^ 7) * n ^ 4 / 24 + 1 / (48 * 10 ^ 7) * n ^ 4 ≤
      (B₂.card * (A₂.card : ℝ) ^ 3 + (B₂.card : ℝ) ^ 3 * A₂.card - 20 * (Fintype.card V : ℝ) ^ 3) / 6 := by
    have p1 : (1 / 3 - 1 / 10 ^ 9) * n * ((2 / 3 - 1 / 10 ^ 9) * n) ^ 3 ≤ B₂.card * (A₂.card : ℝ) ^ 3 := by
      have h0 : 0 ≤ (2 / 3 - 1 / 10 ^ 9) * n := by positivity
      exact mul_le_mul b1 (pow_le_pow_left₀ h0 a1 3) (pow_nonneg h0 3) (Nat.cast_nonneg _)
    have p2 : ((1 / 3 - 1 / 10 ^ 9) * n) ^ 3 * ((2 / 3 - 1 / 10 ^ 9) * n) ≤ (B₂.card : ℝ) ^ 3 * A₂.card := by
      have h0 : 0 ≤ (2 / 3 - 1 / 10 ^ 9) * n := by positivity
      have h0' : 0 ≤ (1 / 3 - 1 / 10 ^ 9) * n := by positivity
      exact mul_le_mul (pow_le_pow_left₀ h0' b1 3) a1 h0 (pow_nonneg (Nat.cast_nonneg _) 3)
    have p3 : 10 ^ 60 * n ^ 3 ≤ n ^ 4 := by
      have := mul_le_mul_of_nonneg_right hn1 hn3.le
      calc _ ≤ n * n ^ 3 := this
        _ = _ := by ring
    have q1 : (1 / 3 - 1 / 10 ^ 9) * n * ((2 / 3 - 1 / 10 ^ 9) * n) ^ 3 =
        (1 / 3 - 1 / 10 ^ 9) * (2 / 3 - 1 / 10 ^ 9) ^ 3 * n ^ 4 := by ring
    have q2 : ((1 / 3 - 1 / 10 ^ 9) * n) ^ 3 * ((2 / 3 - 1 / 10 ^ 9) * n) =
        (1 / 3 - 1 / 10 ^ 9) ^ 3 * (2 / 3 - 1 / 10 ^ 9) * n ^ 4 := by ring
    have r1 : (8 / 81 - 1 / 10 ^ 9 : ℝ) ≤ (1 / 3 - 1 / 10 ^ 9) * (2 / 3 - 1 / 10 ^ 9) ^ 3 := by norm_num
    have r2 : (2 / 81 - 1 / 10 ^ 9 : ℝ) ≤ (1 / 3 - 1 / 10 ^ 9) ^ 3 * (2 / 3 - 1 / 10 ^ 9) := by norm_num
    have r1' := mul_le_mul_of_nonneg_right r1 hn4.le
    have r2' := mul_le_mul_of_nonneg_right r2 hn4.le
    rw [hn]
    rw [q1] at p1
    rw [q2] at p2
    linarith
  refine ⟨B₂ᶜ, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast Finset.card_le_card s5) hYc
  · refine final_count h1 h2 h3 hU G hclose hdeg hd (by norm_num) (by norm_num) (le_of_eq ?_)
    rw [hn]; ring

/-- Theorem 4.3 for `p = 1`. -/
theorem localComparison : LocalComparison := by
  refine ⟨1 / 10 ^ 57, by positivity, 1 / (96 * 10 ^ 7), by positivity, 240 * 10 ^ 7, 10 ^ 60, ?_⟩
  intro n hn G hG A hA hD
  exact local_general hG A (n := n) (by simp) (by exact_mod_cast hn) hA hD

end Turan5
