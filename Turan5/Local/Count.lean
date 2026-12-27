import Turan5.Uniform.Basic
import Turan5.Uniform.Odd

/-!
# Counting sets by ordered tuples

`A` and `B` are disjoint. `block_count`: the number of members of a family of `(i + j)`-sets with `i`
vertices in `A` and `j` vertices in `B` is `1 / (i! j!)` times the number of tuples in `B ^ j × A ^ i` whose
entries form a member of the family. The lemmas `count…` are the special cases with written out sums.
-/

namespace Turan5.Local

open Finset

/-- The indicator of a proposition. -/
scoped notation "χ[" P "]" => (if P then (1 : ℝ) else 0)

variable {V : Type} [DecidableEq V]

theorem chi_nonneg (P : Prop) [Decidable P] : 0 ≤ χ[P] := by split_ifs <;> norm_num

theorem chi_le_one (P : Prop) [Decidable P] : χ[P] ≤ 1 := by split_ifs <;> norm_num

theorem chi_mono {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) : χ[P] ≤ χ[Q] := by
  by_cases hP : P
  · rw [ite_eq_left hP, ite_eq_left (h hP)]
  · rw [ite_eq_right hP]; exact chi_nonneg Q

theorem chi_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : χ[P] = χ[Q] :=
  le_antisymm (chi_mono h.1) (chi_mono h.2)

omit [DecidableEq V] in
theorem sum_chi (s : Finset V) (P : V → Prop) [DecidablePred P] :
    ∑ x ∈ s, χ[P x] = ((s.filter P).card : ℝ) := by
  rw [Finset.sum_boole]

variable [Fintype V]

omit [DecidableEq V] [Fintype V] in
/-- Sums over the tuples with entries in `A`: split off the first entry. -/
theorem sum_pi_succ (A : Finset V) (k : ℕ) (F : (Fin (k + 1) → V) → ℝ) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin (k + 1) => A), F x =
      ∑ a ∈ A, ∑ t ∈ Fintype.piFinset (fun _ : Fin k => A), F (Fin.cons a t) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_bij' (fun (p : V × (Fin k → V)) _ => (Fin.cons p.1 p.2 : Fin (k + 1) → V))
    (fun x _ => (x 0, Fin.tail x)) ?_ ?_ ?_ ?_ ?_).symm
  · intro p hp
    rw [mem_product, Fintype.mem_piFinset] at hp
    rw [Fintype.mem_piFinset]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hp.1
    · simpa using hp.2 j
  · intro x hx
    rw [Fintype.mem_piFinset] at hx
    rw [mem_product, Fintype.mem_piFinset]
    exact ⟨hx 0, fun j => hx j.succ⟩
  · intro p _; simp
  · intro x _; simp
  · intro p _; rfl

omit [DecidableEq V] [Fintype V] in
theorem sum_pi_zero (A : Finset V) (F : (Fin 0 → V) → ℝ) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin 0 => A), F x = F Fin.elim0 := by
  have : Fintype.piFinset (fun _ : Fin 0 => A) = {Fin.elim0} := by
    ext x
    simp only [Fintype.mem_piFinset, mem_singleton]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ i => i.elim0⟩
  rw [this, sum_singleton]

/-- A set with `k` elements is the set of entries of exactly `k!` tuples. -/
theorem card_tuples (S : Finset V) {k : ℕ} (hS : S.card = k) :
    (univ.filter fun x : Fin k → V => univ.image x = S).card = k.factorial := by
  have h : (univ.filter fun x : Fin k → V => univ.image x = S) =
      (univ : Finset (Fin k ↪ S)).image fun f i => (f i : V) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hx
      have hinj : Function.Injective x := by
        have h5 : (univ.image x).card = (univ : Finset (Fin k)).card := by rw [hx, hS]; simp
        have := Finset.card_image_iff.1 h5
        rwa [Finset.coe_univ, Set.injOn_univ] at this
      exact ⟨⟨fun i => ⟨x i, hx ▸ mem_image_of_mem x (mem_univ i)⟩,
        fun i j hij => hinj (congrArg Subtype.val hij)⟩, rfl⟩
    · rintro ⟨f, rfl⟩
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro v hv
        obtain ⟨i, _, rfl⟩ := mem_image.1 hv
        exact (f i).2
      · have hf : Function.Injective fun i => (f i : V) := Subtype.val_injective.comp f.injective
        rw [Finset.card_image_of_injective _ hf, hS]
        simp
  rw [h, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_embedding_eq,
    Fintype.card_coe, hS, Fintype.card_fin, Nat.descFactorial_self]
  intro f g hfg
  ext i
  exact congrFun hfg i

/-- The members of `F` with `i` vertices in `A` and `j` in `B`. -/
def typ (A B : Finset V) (F : Finset (Finset V)) (i j : ℕ) : Finset (Finset V) :=
  F.filter fun e => (e ∩ A).card = i ∧ (e ∩ B).card = j

omit [Fintype V] in
theorem mem_typ {A B : Finset V} {F : Finset (Finset V)} {i j : ℕ} {e : Finset V} :
    e ∈ typ A B F i j ↔ e ∈ F ∧ (e ∩ A).card = i ∧ (e ∩ B).card = j := mem_filter

omit [Fintype V] in
theorem block_count_aux {A B : Finset V} (hAB : Disjoint A B) {i j : ℕ} {e : Finset V}
    (he : e.card = i + j) (y : Fin j → V) (x : Fin i → V) :
    (y ∈ Fintype.piFinset (fun _ : Fin j => B) ∧ x ∈ Fintype.piFinset (fun _ : Fin i => A) ∧
      univ.image y ∪ univ.image x = e) ↔
    ((e ∩ A).card = i ∧ (e ∩ B).card = j) ∧ univ.image y = e ∩ B ∧ univ.image x = e ∩ A := by
  rw [Fintype.mem_piFinset, Fintype.mem_piFinset]
  have hd := Finset.disjoint_left.1 hAB
  constructor
  · rintro ⟨hy, hx, h⟩
    have hyB : univ.image y ⊆ B := by
      intro v hv; obtain ⟨l, _, rfl⟩ := mem_image.1 hv; exact hy l
    have hxA : univ.image x ⊆ A := by
      intro v hv; obtain ⟨l, _, rfl⟩ := mem_image.1 hv; exact hx l
    have h1 : univ.image y = e ∩ B := by
      rw [← h]; ext v
      have := @hyB v; have := @hxA v; have := @hd v
      simp only [mem_inter, mem_union]; tauto
    have h2 : univ.image x = e ∩ A := by
      rw [← h]; ext v
      have := @hyB v; have := @hxA v; have := @hd v
      simp only [mem_inter, mem_union]; tauto
    have c1 : (univ.image y).card ≤ j := by simpa using Finset.card_image_le (s := univ) (f := y)
    have c2 : (univ.image x).card ≤ i := by simpa using Finset.card_image_le (s := univ) (f := x)
    have c3 := Finset.card_union_le (univ.image y) (univ.image x)
    rw [h, he] at c3
    refine ⟨⟨?_, ?_⟩, h1, h2⟩
    · rw [← h2]; omega
    · rw [← h1]; omega
  · rintro ⟨⟨h1, h2⟩, hy, hx⟩
    refine ⟨fun l => (mem_inter.1 (hy ▸ mem_image_of_mem y (mem_univ l))).2,
      fun l => (mem_inter.1 (hx ▸ mem_image_of_mem x (mem_univ l))).2, ?_⟩
    rw [hy, hx]
    refine Finset.eq_of_subset_of_card_le (union_subset inter_subset_left inter_subset_left) ?_
    rw [Finset.card_union_of_disjoint, h1, h2, he, add_comm]
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact hd (mem_inter.1 hv').2 (mem_inter.1 hv).2

/-- The number of sets of a given type in a family, by ordered tuples. -/
theorem block_count {A B : Finset V} (hAB : Disjoint A B) (i j : ℕ) (F : Finset (Finset V))
    (hF : ∀ e ∈ F, e.card = i + j) :
    ∑ y ∈ Fintype.piFinset (fun _ : Fin j => B), ∑ x ∈ Fintype.piFinset (fun _ : Fin i => A),
      χ[univ.image y ∪ univ.image x ∈ F] =
      (j.factorial * i.factorial : ℝ) * (typ A B F i j).card := by
  have h1 : ∀ (y : Fin j → V) (x : Fin i → V), χ[univ.image y ∪ univ.image x ∈ F] =
      ∑ e ∈ F, χ[univ.image y ∪ univ.image x = e] := by
    intro y x; rw [Finset.sum_ite_eq]
  have h2 : ∀ e ∈ F, ∑ y ∈ Fintype.piFinset (fun _ : Fin j => B),
      ∑ x ∈ Fintype.piFinset (fun _ : Fin i => A), χ[univ.image y ∪ univ.image x = e] =
      if (e ∩ A).card = i ∧ (e ∩ B).card = j then (j.factorial * i.factorial : ℝ) else 0 := by
    intro e he
    have h3 : ∑ y ∈ Fintype.piFinset (fun _ : Fin j => B),
        ∑ x ∈ Fintype.piFinset (fun _ : Fin i => A), χ[univ.image y ∪ univ.image x = e] =
        ∑ y : Fin j → V, ∑ x : Fin i → V, χ[((e ∩ A).card = i ∧ (e ∩ B).card = j) ∧
          univ.image y = e ∩ B ∧ univ.image x = e ∩ A] := by
      rw [← Finset.sum_filter_add_sum_filter_not univ
        (fun y : Fin j → V => y ∈ Fintype.piFinset (fun _ : Fin j => B))]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_eq_zero (s := univ.filter fun y => ¬ y ∈ Fintype.piFinset (fun _ : Fin j => B)),
        add_zero]
      · refine Finset.sum_congr rfl fun y hy => ?_
        rw [← Finset.sum_filter_add_sum_filter_not univ
          (fun x : Fin i → V => x ∈ Fintype.piFinset (fun _ : Fin i => A))]
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_eq_zero (s := univ.filter fun x => ¬ x ∈ Fintype.piFinset (fun _ : Fin i => A)),
          add_zero]
        · refine Finset.sum_congr rfl fun x hx => chi_congr ?_
          rw [← block_count_aux hAB (hF e he)]
          exact ⟨fun h => ⟨hy, hx, h⟩, fun h => h.2.2⟩
        · intro x hx
          rw [ite_eq_right]
          rw [← block_count_aux hAB (hF e he)]
          exact fun h => (mem_filter.1 hx).2 h.2.1
      · intro y hy
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [ite_eq_right]
        rw [← block_count_aux hAB (hF e he)]
        exact fun h => (mem_filter.1 hy).2 h.1
    rw [h3]
    split_ifs with ht
    · have h4 : ∀ (y : Fin j → V) (x : Fin i → V),
          χ[((e ∩ A).card = i ∧ (e ∩ B).card = j) ∧ univ.image y = e ∩ B ∧ univ.image x = e ∩ A] =
          χ[univ.image y = e ∩ B] * χ[univ.image x = e ∩ A] := by
        intro y x
        by_cases h5 : univ.image y = e ∩ B <;> by_cases h6 : univ.image x = e ∩ A <;>
          simp [h5, h6, ht]
      simp only [h4]
      rw [← Finset.sum_mul_sum, Finset.sum_boole, Finset.sum_boole, card_tuples _ ht.1,
        card_tuples _ ht.2]
    · refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun x _ => ?_
      rw [ite_eq_right]
      exact fun h => ht h.1
  simp only [h1]
  rw [Finset.sum_congr rfl fun y _ => Finset.sum_comm, Finset.sum_comm, Finset.sum_congr rfl h2,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

/-! ### Special cases -/

set_option linter.unusedSimpArgs false in
/-- Write the sums over tuples as iterated sums. -/
local macro "unroll_tuples" "at" h:ident : tactic =>
  `(tactic| simp only [sum_pi_succ, sum_pi_zero, image_cons, univ_eq_empty, image_empty,
    insert_empty_eq, insert_union, singleton_union, empty_union, union_empty] at $h:ident)

section
variable {A B : Finset V} (hAB : Disjoint A B) (F : Finset (Finset V))
include hAB

theorem count41 (hF : ∀ e ∈ F, e.card = 5) :
    ∑ z ∈ B, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[({z, p, q, r, s} : Finset V) ∈ F] =
      24 * (typ A B F 4 1).card := by
  have h := block_count hAB 4 1 F (by simpa using hF)
  unroll_tuples at h
  rw [h]; norm_num [Nat.factorial]

theorem count32 (hF : ∀ e ∈ F, e.card = 5) :
    ∑ y ∈ B, ∑ z ∈ B, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, χ[({y, z, p, q, r} : Finset V) ∈ F] =
      12 * (typ A B F 3 2).card := by
  have h := block_count hAB 3 2 F (by simpa using hF)
  unroll_tuples at h
  rw [h]; norm_num [Nat.factorial]

theorem count23 (hF : ∀ e ∈ F, e.card = 5) :
    ∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B, ∑ p ∈ A, ∑ q ∈ A, χ[({x, y, z, p, q} : Finset V) ∈ F] =
      12 * (typ A B F 2 3).card := by
  have h := block_count hAB 2 3 F (by simpa using hF)
  unroll_tuples at h
  rw [h]; norm_num [Nat.factorial]

theorem count14 (hF : ∀ e ∈ F, e.card = 5) :
    ∑ w ∈ B, ∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B, ∑ p ∈ A, χ[({w, x, y, z, p} : Finset V) ∈ F] =
      24 * (typ A B F 1 4).card := by
  have h := block_count hAB 1 4 F (by simpa using hF)
  unroll_tuples at h
  rw [h]; norm_num [Nat.factorial]

theorem count40 (hF : ∀ e ∈ F, e.card = 4) :
    ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, χ[({p, q, r, s} : Finset V) ∈ F] =
      24 * (typ A B F 4 0).card := by
  have h := block_count hAB 4 0 F (by simpa using hF)
  unroll_tuples at h
  rw [h]; norm_num [Nat.factorial]

theorem count31 (hF : ∀ e ∈ F, e.card = 4) :
    ∑ z ∈ B, ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ A, χ[({z, p, q, r} : Finset V) ∈ F] =
      6 * (typ A B F 3 1).card := by
  have h := block_count hAB 3 1 F (by simpa using hF)
  unroll_tuples at h
  rw [h]; norm_num [Nat.factorial]

theorem count22 (hF : ∀ e ∈ F, e.card = 4) :
    ∑ y ∈ B, ∑ z ∈ B, ∑ p ∈ A, ∑ q ∈ A, χ[({y, z, p, q} : Finset V) ∈ F] =
      4 * (typ A B F 2 2).card := by
  have h := block_count hAB 2 2 F (by simpa using hF)
  unroll_tuples at h
  rw [h]; norm_num [Nat.factorial]

theorem count13 (hF : ∀ e ∈ F, e.card = 4) :
    ∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B, ∑ p ∈ A, χ[({x, y, z, p} : Finset V) ∈ F] =
      6 * (typ A B F 1 3).card := by
  have h := block_count hAB 1 3 F (by simpa using hF)
  unroll_tuples at h
  rw [h]; norm_num [Nat.factorial]

theorem count04 (hF : ∀ e ∈ F, e.card = 4) :
    ∑ w ∈ B, ∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B, χ[({w, x, y, z} : Finset V) ∈ F] =
      24 * (typ A B F 0 4).card := by
  have h := block_count hAB 0 4 F (by simpa using hF)
  unroll_tuples at h
  rw [h]; norm_num [Nat.factorial]

end

/-! ### Tuples with repeated entries -/

omit [Fintype V] in
/-- At most `10 n ^ 3` quadruples have a repeated entry or the entry `v`. -/
theorem repeats (v : V) (S₁ S₂ S₃ S₄ : Finset V) {n : ℝ} (h₁ : (S₁.card : ℝ) ≤ n)
    (h₂ : (S₂.card : ℝ) ≤ n) (h₃ : (S₃.card : ℝ) ≤ n) (h₄ : (S₄.card : ℝ) ≤ n) :
    ∑ p ∈ S₁, ∑ q ∈ S₂, ∑ r ∈ S₃, ∑ s ∈ S₄, χ[({v, p, q, r, s} : Finset V).card ≠ 5] ≤
      10 * n ^ 3 := by
  have hn : 0 ≤ n := le_trans (Nat.cast_nonneg _) h₁
  have key : ∀ p q r s : V, χ[({v, p, q, r, s} : Finset V).card ≠ 5] ≤
      χ[p ∈ ({v} : Finset V)] + χ[q ∈ ({v, p} : Finset V)] + χ[r ∈ ({v, p, q} : Finset V)] +
        χ[s ∈ ({v, p, q, r} : Finset V)] := by
    intro p q r s
    have c1 := chi_nonneg (p ∈ ({v} : Finset V))
    have c2 := chi_nonneg (q ∈ ({v, p} : Finset V))
    have c3 := chi_nonneg (r ∈ ({v, p, q} : Finset V))
    have c4 := chi_nonneg (s ∈ ({v, p, q, r} : Finset V))
    by_cases h1 : p ∈ ({v} : Finset V)
    · have := chi_le_one (({v, p, q, r, s} : Finset V).card ≠ 5)
      rw [ite_eq_left h1] at *; linarith
    by_cases h2 : q ∈ ({v, p} : Finset V)
    · have := chi_le_one (({v, p, q, r, s} : Finset V).card ≠ 5)
      rw [ite_eq_left h2] at *; linarith
    by_cases h3 : r ∈ ({v, p, q} : Finset V)
    · have := chi_le_one (({v, p, q, r, s} : Finset V).card ≠ 5)
      rw [ite_eq_left h3] at *; linarith
    by_cases h4 : s ∈ ({v, p, q, r} : Finset V)
    · have := chi_le_one (({v, p, q, r, s} : Finset V).card ≠ 5)
      rw [ite_eq_left h4] at *; linarith
    have : ({v, p, q, r, s} : Finset V).card = 5 := by
      simp only [mem_insert, mem_singleton, not_or] at h1 h2 h3 h4
      have e : ({v, p, q, r, s} : Finset V) = {s, r, q, p, v} := by
        ext x; simp only [mem_insert, mem_singleton]; tauto
      rw [e, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
        card_insert_of_notMem, card_singleton] <;>
        simp only [mem_insert, mem_singleton, not_or] <;> tauto
    rw [ite_eq_right (not_not.2 this)]; linarith
  have mem_le : ∀ (S T : Finset V), ∑ x ∈ S, χ[x ∈ T] ≤ T.card := by
    intro S T
    rw [sum_chi]
    exact_mod_cast Finset.card_le_card fun x hx => (mem_filter.1 hx).2
  have k1 : (({v} : Finset V).card : ℝ) ≤ 1 := by simp
  have k2 : ∀ p : V, (({v, p} : Finset V).card : ℝ) ≤ 2 := fun p => by
    exact_mod_cast Finset.card_le_two
  have k3 : ∀ p q : V, (({v, p, q} : Finset V).card : ℝ) ≤ 3 := fun p q => by
    exact_mod_cast Finset.card_le_three
  have k4 : ∀ p q r : V, (({v, p, q, r} : Finset V).card : ℝ) ≤ 4 := fun p q r => by
    exact_mod_cast Finset.card_le_four
  have cst : ∀ (S : Finset V) (f : V → ℝ) (c : ℝ), (S.card : ℝ) ≤ n → 0 ≤ c → (∀ x, f x ≤ c) →
      ∑ x ∈ S, f x ≤ n * c := by
    intro S f c hS hc hf
    calc ∑ x ∈ S, f x ≤ ∑ _x ∈ S, c := Finset.sum_le_sum fun x _ => hf x
      _ = S.card * c := by simp
      _ ≤ n * c := mul_le_mul_of_nonneg_right hS hc
  calc ∑ p ∈ S₁, ∑ q ∈ S₂, ∑ r ∈ S₃, ∑ s ∈ S₄, χ[({v, p, q, r, s} : Finset V).card ≠ 5]
      ≤ ∑ p ∈ S₁, ∑ q ∈ S₂, ∑ r ∈ S₃, ∑ s ∈ S₄,
        (χ[p ∈ ({v} : Finset V)] + χ[q ∈ ({v, p} : Finset V)] + χ[r ∈ ({v, p, q} : Finset V)] +
          χ[s ∈ ({v, p, q, r} : Finset V)]) :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ =>
          Finset.sum_le_sum fun s _ => key p q r s
    _ ≤ ∑ p ∈ S₁, ∑ q ∈ S₂, ∑ r ∈ S₃, ((χ[p ∈ ({v} : Finset V)] + χ[q ∈ ({v, p} : Finset V)] +
          χ[r ∈ ({v, p, q} : Finset V)]) * n + 4) := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ => ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        have := mem_le S₄ {v, p, q, r}
        have := k4 p q r
        have c1 := chi_nonneg (p ∈ ({v} : Finset V))
        have c2 := chi_nonneg (q ∈ ({v, p} : Finset V))
        have c3 := chi_nonneg (r ∈ ({v, p, q} : Finset V))
        nlinarith
    _ ≤ ∑ p ∈ S₁, ∑ q ∈ S₂, ((χ[p ∈ ({v} : Finset V)] + χ[q ∈ ({v, p} : Finset V)]) * n ^ 2 +
          7 * n) := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
          Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        have := mem_le S₃ {v, p, q}
        have := k3 p q
        have c1 := chi_nonneg (p ∈ ({v} : Finset V))
        have c2 := chi_nonneg (q ∈ ({v, p} : Finset V))
        have h5 : (S₃.card : ℝ) * (χ[p ∈ ({v} : Finset V)] + χ[q ∈ ({v, p} : Finset V)]) ≤
          n * (χ[p ∈ ({v} : Finset V)] + χ[q ∈ ({v, p} : Finset V)]) :=
          mul_le_mul_of_nonneg_right h₃ (add_nonneg c1 c2)
        nlinarith
    _ ≤ ∑ p ∈ S₁, (χ[p ∈ ({v} : Finset V)] * n ^ 3 + 9 * n ^ 2) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
          Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        have := mem_le S₂ {v, p}
        have := k2 p
        have c1 := chi_nonneg (p ∈ ({v} : Finset V))
        have h5 : (S₂.card : ℝ) * χ[p ∈ ({v} : Finset V)] ≤ n * χ[p ∈ ({v} : Finset V)] :=
          mul_le_mul_of_nonneg_right h₂ c1
        have h6 : (S₂.card : ℝ) * (7 * n) ≤ n * (7 * n) :=
          mul_le_mul_of_nonneg_right h₂ (by positivity)
        have h7 := mul_le_mul_of_nonneg_right (add_le_add h5 (this.trans' ‹_›)) (sq_nonneg n)
        nlinarith
    _ ≤ 10 * n ^ 3 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
        have := mem_le S₁ {v}
        have h5 : (S₁.card : ℝ) * (9 * n ^ 2) ≤ n * (9 * n ^ 2) :=
          mul_le_mul_of_nonneg_right h₁ (by positivity)
        have h6 := mul_le_mul_of_nonneg_right (this.trans k1) (pow_nonneg hn 3)
        nlinarith

end Turan5.Local
