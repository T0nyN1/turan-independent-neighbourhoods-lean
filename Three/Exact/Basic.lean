import Three.Steps

/-! # Basic facts for the exact results: edges, links, the 3-graphs `odd A`, ordered triples -/

set_option linter.unusedSectionVars false

namespace Three.Exact

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `xyz` is an edge. -/
def Adj (G : ThreeGraph V) (x y z : V) : Prop := ({x, y, z} : Finset V) ∈ G.edges

instance (G : ThreeGraph V) (x y z : V) : Decidable (Adj G x y z) :=
  inferInstanceAs (Decidable (_ ∈ _))

/-- The link of `v`, as a set of ordered pairs. -/
def link (G : ThreeGraph V) (v : V) : Finset (V × V) := univ.filter fun p => Adj G v p.1 p.2

/-- Ordered pairs of distinct elements of `A`. -/
def KA (A : Finset V) : Finset (V × V) := univ.filter fun p => p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2

/-- Ordered pairs with exactly one element in `A`. -/
def KAB (A : Finset V) : Finset (V × V) :=
  univ.filter fun p => (p.1 ∈ A ∧ p.2 ∉ A) ∨ (p.1 ∉ A ∧ p.2 ∈ A)

/-- Ordered triples that are an edge in exactly one of the two `3`-graphs. -/
def diff (G H : ThreeGraph V) : Finset (V × V × V) :=
  univ.filter fun t => ¬ (Adj G t.1 t.2.1 t.2.2 ↔ Adj H t.1 t.2.1 t.2.2)

variable {G : ThreeGraph V}

theorem Adj.swap12 {x y z : V} (h : Adj G x y z) : Adj G y x z := by
  unfold Adj at *; rwa [Finset.insert_comm]

theorem Adj.swap23 {x y z : V} (h : Adj G x y z) : Adj G x z y := by
  unfold Adj at *; rwa [Finset.pair_comm z y]

variable (G)

theorem adj_swap12 {x y z : V} : Adj G x y z ↔ Adj G y x z := ⟨Adj.swap12, Adj.swap12⟩
theorem adj_swap23 {x y z : V} : Adj G x y z ↔ Adj G x z y := ⟨Adj.swap23, Adj.swap23⟩
theorem adj_rot {x y z : V} : Adj G x y z ↔ Adj G y z x := by rw [adj_swap12, adj_swap23]

theorem ne_of_card {x y z : V} (h : ({x, y, z} : Finset V).card = 3) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · have : ({x, x, z} : Finset V).card ≤ 2 := by simpa using Finset.card_le_two (a := x) (b := z)
    omega
  · have : ({x, y, x} : Finset V).card ≤ 2 := by
      rw [Finset.insert_comm]; simpa using Finset.card_le_two (a := y) (b := x)
    omega
  · have : ({x, y, y} : Finset V).card ≤ 2 := by simpa using Finset.card_le_two (a := x) (b := y)
    omega

variable {G}

theorem Adj.ne {x y z : V} (h : Adj G x y z) : x ≠ y ∧ x ≠ z ∧ y ≠ z :=
  ne_of_card (G.card_eq_three _ h)

variable (G)

@[simp] theorem mem_nbhd {x y z : V} : z ∈ G.nbhd x y ↔ Adj G x y z := by
  simp [ThreeGraph.nbhd, Adj]
@[simp] theorem mem_link {v : V} {p : V × V} : p ∈ link G v ↔ Adj G v p.1 p.2 := by simp [link]

theorem nbhd_comm (x y : V) : G.nbhd x y = G.nbhd y x := by ext z; simp [adj_swap12 G]
theorem codeg_comm (x y : V) : G.codeg x y = G.codeg y x := by
  unfold ThreeGraph.codeg; rw [nbhd_comm]
@[simp] theorem nbhd_self (x : V) : G.nbhd x x = ∅ := by
  ext z; simp only [mem_nbhd, notMem_empty, iff_false]; exact fun h => h.ne.1 rfl
@[simp] theorem codeg_self (x : V) : G.codeg x x = 0 := by simp [ThreeGraph.codeg]

theorem codeg_le_card (x y : V) : (G.codeg x y : ℝ) ≤ (Fintype.card V : ℝ) := by
  exact_mod_cast Finset.card_le_univ (G.nbhd x y)

variable {G}

/-- Neighbourhoods in a free `3`-graph are independent. -/
theorem indep (hG : G.Free) {x y a b c : V}
    (ha : Adj G x y a) (hb : Adj G x y b) (hc : Adj G x y c) : ¬ Adj G a b c := by
  intro h
  refine hG x y ha.ne.1 _ h fun z hz => ?_
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> simpa

/-- Being free only depends on independence of neighbourhoods. -/
theorem free_of_indep (h : ∀ x y a b c, Adj G x y a → Adj G x y b → Adj G x y c → ¬ Adj G a b c) :
    G.Free := by
  intro x y _ e he hsub
  obtain ⟨a, b, c, -, -, -, rfl⟩ := Finset.card_eq_three.1 (G.card_eq_three _ he)
  exact h x y a b c ((mem_nbhd G).1 (hsub (by simp))) ((mem_nbhd G).1 (hsub (by simp)))
    ((mem_nbhd G).1 (hsub (by simp))) he

/-- A `3`-graph is determined by its edge relation. -/
theorem ext_adj {G H : ThreeGraph V} (h : ∀ x y z, Adj G x y z ↔ Adj H x y z) : G = H := by
  ext e
  constructor
  · intro he
    obtain ⟨x, y, z, -, -, -, rfl⟩ := Finset.card_eq_three.1 (G.card_eq_three _ he)
    exact (h x y z).1 he
  · intro he
    obtain ⟨x, y, z, -, -, -, rfl⟩ := Finset.card_eq_three.1 (H.card_eq_three _ he)
    exact (h x y z).2 he

/-- The edges of `odd A`: three distinct vertices, exactly two of them in `A`. -/
theorem odd_adj (A : Finset V) (x y z : V) :
    Adj (odd A) x y z ↔ (x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧
      ((x ∈ A ∧ y ∈ A ∧ z ∉ A) ∨ (x ∈ A ∧ y ∉ A ∧ z ∈ A) ∨ (x ∉ A ∧ y ∈ A ∧ z ∈ A)) := by
  unfold Adj odd
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨h3, h2⟩
    refine ⟨ne_of_card h3, ?_⟩
    have hd := ne_of_card h3
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> by_cases hz : z ∈ A <;>
      simp_all [Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem,
        Finset.singleton_inter_of_mem, Finset.singleton_inter_of_notMem]
  · rintro ⟨⟨hxy, hxz, hyz⟩, h⟩
    refine ⟨Finset.card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩, ?_⟩
    rcases h with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ <;>
      simp [Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem,
        Finset.singleton_inter_of_mem, Finset.singleton_inter_of_notMem, hx, hy, hz, hxy, hxz, hyz]

theorem odd_free (A : Finset V) : (odd A).Free := by
  refine free_of_indep fun x y a b c ha hb hc h => ?_
  rw [odd_adj] at ha hb hc h
  tauto

theorem odd_in_in (A : Finset V) {x y : V} (hx : x ∈ A) (hy : y ∈ A) (h : x ≠ y) :
    (odd A).nbhd x y = Aᶜ := by
  ext z
  simp only [mem_nbhd, odd_adj, mem_compl]
  constructor
  · tauto
  · intro hz
    exact ⟨⟨h, fun e => hz (e ▸ hx), fun e => hz (e ▸ hy)⟩, Or.inl ⟨hx, hy, hz⟩⟩

theorem odd_in_out (A : Finset V) {x y : V} (hx : x ∈ A) (hy : y ∉ A) :
    (odd A).nbhd x y = A.erase x := by
  ext z
  simp only [mem_nbhd, odd_adj, mem_erase]
  constructor
  · rintro ⟨⟨-, h, -⟩, h'⟩
    exact ⟨h.symm, by tauto⟩
  · rintro ⟨hz, hzA⟩
    exact ⟨⟨fun e => hy (e ▸ hx), hz.symm, fun e => hy (e ▸ hzA)⟩, Or.inr (Or.inl ⟨hx, hy, hzA⟩)⟩

theorem odd_out_out (A : Finset V) {x y : V} (hx : x ∉ A) (hy : y ∉ A) :
    (odd A).nbhd x y = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro z
  simp only [mem_nbhd, odd_adj]
  tauto

theorem card_compl_real (A : Finset V) : ((Aᶜ).card : ℝ) = Fintype.card V - A.card := by
  rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ A)]

theorem card_erase_real {A : Finset V} {x : V} (hx : x ∈ A) :
    ((A.erase x).card : ℝ) = (A.card : ℝ) - 1 := by
  have h : ((A.erase x).card : ℝ) + 1 = A.card := by exact_mod_cast Finset.card_erase_add_one hx
  linarith

/-! ### The sum over pairs -/

/-- The sum for `φ` over ordered pairs. -/
theorem sum_eq (G : ThreeGraph V) {φ : ℝ → ℝ} (h0 : φ 0 = 0) :
    G.sum φ = 1 / 2 * ∑ i, ∑ j, φ ((G.codeg i j : ℝ) / Fintype.card V) := by
  unfold ThreeGraph.sum
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs with h
  · subst h; simp [h0]
  · rfl

theorem sum_odd_eq (A : Finset V) {φ : ℝ → ℝ} (h0 : φ 0 = 0) :
    (odd A).sum φ = f φ (Fintype.card V) A.card := by
  have hin : ∀ x ∈ A, ∑ y, φ (((odd A).codeg x y : ℝ) / Fintype.card V)
      = ((A.card : ℝ) - 1) * φ (((Fintype.card V : ℝ) - A.card) / Fintype.card V)
        + ((Fintype.card V : ℝ) - A.card) * φ (((A.card : ℝ) - 1) / Fintype.card V) := by
    intro x hx
    rw [← Finset.sum_add_sum_compl A]
    congr 1
    · rw [← Finset.add_sum_erase A _ hx, codeg_self]
      simp only [Nat.cast_zero, zero_div, h0, zero_add]
      rw [Finset.sum_congr rfl fun y hy => by
        rw [ThreeGraph.codeg, odd_in_in A hx (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm,
          card_compl_real]]
      rw [Finset.sum_const, nsmul_eq_mul, card_erase_real hx]
    · rw [Finset.sum_congr rfl fun y hy => by
        rw [ThreeGraph.codeg, odd_in_out A hx (mem_compl.1 hy), card_erase_real hx]]
      rw [Finset.sum_const, nsmul_eq_mul, card_compl_real]
  have hout : ∀ x ∈ Aᶜ, ∑ y, φ (((odd A).codeg x y : ℝ) / Fintype.card V)
      = (A.card : ℝ) * φ (((A.card : ℝ) - 1) / Fintype.card V) := by
    intro x hx
    have hx' := mem_compl.1 hx
    rw [← Finset.sum_add_sum_compl A,
      Finset.sum_congr rfl fun y hy => by
        rw [codeg_comm, ThreeGraph.codeg, odd_in_out A hy hx', card_erase_real hy],
      Finset.sum_congr (s₁ := Aᶜ) rfl fun y hy => by
        rw [ThreeGraph.codeg, odd_out_out A hx' (mem_compl.1 hy)]]
    simp [h0]
  rw [sum_eq _ h0, ← Finset.sum_add_sum_compl A, Finset.sum_congr rfl hin,
    Finset.sum_congr rfl hout]
  simp only [Finset.sum_const, nsmul_eq_mul, card_compl_real, f, Nat.cast_choose_two]
  ring

/-! ### Ordered triples -/

/-- The sum over ordered triples is six times the sum over the edges. -/
theorem sum_triples (K : ThreeGraph V) (x : V → ℝ) :
    ∑ i, ∑ j, ∑ k, (if ({i, j, k} : Finset V) ∈ K.edges then x i * x j * x k else 0)
      = 6 * ∑ e ∈ K.edges, ∏ i ∈ e, x i := by
  have h1 : ∑ i, ∑ j, ∑ k, (if ({i, j, k} : Finset V) ∈ K.edges then x i * x j * x k else 0)
      = ∑ t ∈ (univ : Finset (V × V × V)).filter (fun t => ({t.1, t.2.1, t.2.2} : Finset V) ∈ K.edges),
          x t.1 * x t.2.1 * x t.2.2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (t := K.edges)
    (g := fun t : V × V × V => ({t.1, t.2.1, t.2.2} : Finset V)) (fun t ht => (mem_filter.1 ht).2),
    Finset.mul_sum]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 (K.card_eq_three _ he)
  have h2 : (((univ : Finset (V × V × V)).filter
      (fun t => ({t.1, t.2.1, t.2.2} : Finset V) ∈ K.edges)).filter
      fun t => ({t.1, t.2.1, t.2.2} : Finset V) = {a, b, c})
      = {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} := by
    ext ⟨u, v, w⟩
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨-, h⟩
      have h3 := ne_of_card (h ▸ Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩ :
        ({u, v, w} : Finset V).card = 3)
      have hu : u ∈ ({a, b, c} : Finset V) := h ▸ by simp
      have hv : v ∈ ({a, b, c} : Finset V) := h ▸ by simp
      have hw : w ∈ ({a, b, c} : Finset V) := h ▸ by simp
      simp only [mem_insert, mem_singleton] at hu hv hw
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        rcases hw with rfl | rfl | rfl <;> simp_all
    · intro h
      have : ({u, v, w} : Finset V) = {a, b, c} := by
        rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> ext z <;> simp only [mem_insert, mem_singleton] <;> tauto
      exact ⟨this ▸ he, this⟩
  rw [h2]
  have hP : ∏ i ∈ ({a, b, c} : Finset V), x i = x a * x b * x c := by
    rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc]; ring
  rw [hP]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_insert, Finset.sum_singleton]
  · ring
  all_goals simp only [mem_insert, mem_singleton, Prod.mk.injEq]; tauto

end Three.Exact
