import Powers.Hinge.Poly

/-!
# The charging scheme for ordered triples

`N x y z` is the neighbourhood of `{x, y, z}` (empty if the three vertices are not distinct). All sums are over ordered triples, so there is no
error term from sets with fewer than three elements.
-/

namespace Powers.Hinges

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- What is used of the neighbourhoods; `A` is a largest neighbourhood. -/
structure Nb (N : V → V → V → Finset V) (A : Finset V) : Prop where
  s12 : ∀ x y z, N x y z = N y x z
  s23 : ∀ x y z, N x y z = N x z y
  sw : ∀ {w x y z}, w ∈ N x y z → x ∈ N w y z
  dj : ∀ {x y z p q r}, p ∈ N x y z → q ∈ N x y z → r ∈ N x y z → Disjoint (N p q r) (N x y z)
  top : ∀ x y z, (N x y z).card ≤ A.card
  inA : ∀ {x y z}, x ∈ A → y ∈ A → z ∈ A → Disjoint (N x y z) A

section Defs
variable (N : V → V → V → Finset V) (A : Finset V)

/-- `|B|` -/
def bb : ℝ := (Aᶜ.card : ℝ)

/-- `D` -/
def dd : ℝ := (A.card : ℝ)

/-- The excess of a triple. -/
noncomputable def ex (x y z : V) : ℝ := max 0 (((N x y z).card : ℝ) - bb A)

/-- The deficiency `δ` of a triple. -/
noncomputable def dl (x y z : V) : ℝ := dd A - max ((N x y z).card : ℝ) (bb A)

/-- `θ` -/
noncomputable def th (y u v : V) : ℝ := ex N A y u v / ((N y u v ∩ A).card : ℝ)

/-- `c(E)` for `E = {s, t, u, v}`, zero if this is not an edge. -/
noncomputable def cc (s t u v : V) : ℝ := if v ∈ N s t u then th N A s u v + th N A t u v else 0

/-- The load. -/
noncomputable def ld (s t v : V) : ℝ := (∑ u ∈ Aᶜ, cc N A s t u v) / 2

/-- `ϱ`, zero for triples that are not bad. -/
noncomputable def rh (s t v : V) : ℝ := if dl N A s t v < ld N A s t v then 1 - dl N A s t v / ld N A s t v else 0

/-- What a triple receives. -/
noncomputable def rc (s t v : V) : ℝ := (∑ u ∈ Aᶜ, rh N A s t u * cc N A s t u v) / 2

end Defs

variable {N : V → V → V → Finset V} {A : Finset V}

theorem ex_nonneg (x y z : V) : 0 ≤ ex N A x y z := le_max_left _ _

theorem ex_add_dl (x y z : V) : ex N A x y z + dl N A x y z = dd A - bb A := by
  unfold ex dl
  rcases le_total ((N x y z).card : ℝ) (bb A) with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; ring
  · rw [max_eq_right (by linarith), max_eq_left h]; ring

theorem dl_nonneg (h : Nb N A) (hD : bb A ≤ dd A) (x y z : V) : 0 ≤ dl N A x y z :=
  sub_nonneg.2 (max_le (Nat.cast_le.2 (h.top x y z)) hD)

theorem ex_le (h : Nb N A) (hD : bb A ≤ dd A) (x y z : V) : ex N A x y z ≤ dd A - bb A := by
  linarith [ex_add_dl (N := N) (A := A) x y z, dl_nonneg h hD x y z]

theorem card_split (s : Finset V) : (s.card : ℝ) = ((s ∩ A).card : ℝ) + ((s ∩ Aᶜ).card : ℝ) := by
  have := card_inter_add_card_sdiff s A
  rw [sdiff_eq_inter_compl] at this
  exact_mod_cast this.symm

theorem ex_le_dA (x y z : V) : ex N A x y z ≤ ((N x y z ∩ A).card : ℝ) := by
  refine max_le (Nat.cast_nonneg _) ?_
  have h1 := card_split (A := A) (N x y z)
  have h2 : ((N x y z ∩ Aᶜ).card : ℝ) ≤ bb A := Nat.cast_le.2 (card_le_card inter_subset_right)
  linarith

theorem th_nonneg (y u v : V) : 0 ≤ th N A y u v := div_nonneg (ex_nonneg _ _ _) (Nat.cast_nonneg _)

theorem th_le_one (y u v : V) : th N A y u v ≤ 1 := div_le_one_of_le₀ (ex_le_dA _ _ _) (Nat.cast_nonneg _)

theorem th_mul (y u v : V) : ((N y u v ∩ A).card : ℝ) * th N A y u v = ex N A y u v := by
  unfold th
  rcases eq_or_ne ((N y u v ∩ A).card : ℝ) 0 with h0 | h0
  · have h1 := ex_le_dA (N := N) (A := A) y u v
    have h2 := ex_nonneg (N := N) (A := A) y u v
    rw [h0] at h1 ⊢
    linarith
  · field_simp

theorem ex_s23 (h : Nb N A) (y u v : V) : ex N A y u v = ex N A y v u := by unfold ex; rw [h.s23]
theorem ex_s12 (h : Nb N A) (y u v : V) : ex N A y u v = ex N A u y v := by unfold ex; rw [h.s12]
theorem dl_s12 (h : Nb N A) (y u v : V) : dl N A y u v = dl N A u y v := by unfold dl; rw [h.s12]
theorem dl_s23 (h : Nb N A) (y u v : V) : dl N A y u v = dl N A y v u := by unfold dl; rw [h.s23]
theorem th_s23 (h : Nb N A) (y u v : V) : th N A y u v = th N A y v u := by unfold th; rw [ex_s23 h, h.s23]

omit [Fintype V] [DecidableEq V] in
/-- The last vertex of an edge can be exchanged with the third one. -/
theorem mem_34 (h : Nb N A) (s t u v : V) : v ∈ N s t u ↔ u ∈ N s t v := by
  have key : ∀ {s t u v}, v ∈ N s t u → u ∈ N s t v := fun {s t u v} hv => by
    rw [h.s23, h.s12] at hv
    have := h.sw hv
    rwa [h.s12, h.s23] at this
  exact ⟨key, key⟩

omit [Fintype V] [DecidableEq V] in
/-- The last vertex can be exchanged with the first one, and the first one put at the end. -/
theorem mem_14 (h : Nb N A) (s t u v : V) : v ∈ N s t u ↔ s ∈ N t u v := by
  constructor
  · intro hv
    have := h.sw hv
    rwa [h.s12, h.s23] at this
  · intro hs
    rw [h.s23, h.s12] at hs
    exact h.sw hs

theorem cc_nonneg (s t u v : V) : 0 ≤ cc N A s t u v := by
  unfold cc; split_ifs
  exacts [add_nonneg (th_nonneg _ _ _) (th_nonneg _ _ _), le_rfl]

theorem cc_34 (h : Nb N A) (s t u v : V) : cc N A s t u v = cc N A s t v u := by
  unfold cc
  rw [th_s23 h s, th_s23 h t]
  simp only [mem_34 h s t u v]

theorem ld_nonneg (s t v : V) : 0 ≤ ld N A s t v := div_nonneg (sum_nonneg fun _ _ => cc_nonneg _ _ _ _) zero_le_two

theorem ld_le (h : Nb N A) (s t v : V) : ld N A s t v ≤ ((N s t v ∩ Aᶜ).card : ℝ) := by
  have h1 : ∑ u ∈ Aᶜ, cc N A s t u v ≤ ∑ u ∈ Aᶜ, if u ∈ N s t v then (2 : ℝ) else 0 := by
    refine sum_le_sum fun u _ => ?_
    unfold cc
    simp only [mem_34 h s t u v]
    split_ifs
    · linarith [th_le_one (N := N) (A := A) s u v, th_le_one (N := N) (A := A) t u v]
    · exact le_rfl
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, inter_comm] at h1
  unfold ld
  linarith

theorem rh_mul_ld (h : Nb N A) (hD : bb A ≤ dd A) (s t v : V) :
    rh N A s t v * ld N A s t v = max 0 (ld N A s t v - dl N A s t v) := by
  unfold rh
  split_ifs with h1
  · have h2 := dl_nonneg h hD s t v
    have h3 : 0 < ld N A s t v := by linarith
    rw [max_eq_right (by linarith)]
    field_simp
  · rw [max_eq_left (by linarith), zero_mul]

/-- What the bad triples pass on is what is received. -/
theorem sum_rc (h : Nb N A) (hD : bb A ≤ dd A) (s t : V) :
    ∑ v ∈ Aᶜ, rc N A s t v = ∑ v ∈ Aᶜ, max 0 (ld N A s t v - dl N A s t v) := by
  unfold rc
  rw [← sum_div, sum_comm, sum_div]
  refine sum_congr rfl fun u _ => ?_
  rw [← rh_mul_ld h hD, ← mul_sum]
  unfold ld
  rw [sum_congr rfl fun v _ => cc_34 h s t u v]
  ring

/-- The loads of the triples with a given vertex `v`. -/
theorem sum_ld (h : Nb N A) (v : V) : ∑ s ∈ A, ∑ t ∈ A, ld N A s t v = ∑ t ∈ A, ∑ u ∈ Aᶜ, ex N A t u v := by
  have e1 : ∀ s t, ld N A s t v
      = (∑ u ∈ Aᶜ, if s ∈ N t u v then th N A t u v else 0) / 2 + (∑ u ∈ Aᶜ, if t ∈ N s u v then th N A s u v else 0) / 2 := by
    intro s t
    unfold ld cc
    rw [← add_div, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun u _ => ?_
    have h1 := mem_14 h s t u v
    have h2 : v ∈ N s t u ↔ t ∈ N s u v := by rw [h.s12]; exact mem_14 h t s u v
    simp only [← h1, ← h2]
    split_ifs
    · ring
    · ring
  have e2 : ∑ s ∈ A, ∑ t ∈ A, (∑ u ∈ Aᶜ, if s ∈ N t u v then th N A t u v else 0) = ∑ t ∈ A, ∑ u ∈ Aᶜ, ex N A t u v := by
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, inter_comm, th_mul]
  have e3 : ∑ s ∈ A, ∑ t ∈ A, (∑ u ∈ Aᶜ, if t ∈ N s u v then th N A s u v else 0) = ∑ t ∈ A, ∑ u ∈ Aᶜ, ex N A t u v := by
    rw [← e2, sum_comm]
  simp only [e1, sum_add_distrib, ← sum_div]
  rw [e2, e3]
  ring

end Powers.Hinges
