import Mathlib
import Three.Dens.Kernel

/-!
# Masks and edge indicators

Basic facts about the functions of `Kernel.lean`, and the passage from an edge indicator
`β : Fin 6 → Fin 6 → Fin 6 → ℕ` to a mask.
-/

namespace Three.Dens

theorem allFrom_spec {f : ℕ → Bool} {lo n : ℕ} (h : allFrom f lo n = true) :
    ∀ i, lo ≤ i → i < lo + n → f i = true := by
  induction n with
  | zero => intro i h1 h2; omega
  | succ n ih =>
    simp only [allFrom, Bool.and_eq_true] at h
    intro i h1 h2
    by_cases hi : i = lo + n
    · subst hi; exact h.1
    · exact ih h.2 i h1 (by omega)

theorem nbeq {a b : ℕ} : (Nat.beq a b = false) = (a ≠ b) := by
  rw [← Bool.not_eq_true, Nat.beq_eq]

/-- An edge indicator of a free `3`-graph: values `0, 1`, symmetric, zero on repeated vertices,
and no three neighbours of a pair form an edge. -/
structure Good {ι : Type*} (β : ι → ι → ι → ℕ) : Prop where
  le_one : ∀ i j k, β i j k ≤ 1
  s12 : ∀ i j k, β i j k = β j i k
  s23 : ∀ i j k, β i j k = β i k j
  irr : ∀ i k, β i i k = 0
  free : ∀ x y a b c, β x y a = 1 → β x y b = 1 → β x y c = 1 → β a b c = 0

theorem Good.comp {ι κ : Type*} {β : ι → ι → ι → ℕ} (h : Good β) (f : κ → ι) :
    Good fun a b c => β (f a) (f b) (f c) :=
  ⟨fun _ _ _ => h.le_one _ _ _, fun _ _ _ => h.s12 _ _ _, fun _ _ _ => h.s23 _ _ _,
    fun _ _ => h.irr _ _, fun _ _ _ _ _ => h.free _ _ _ _ _⟩

/-- A property of triples that is invariant under transpositions holds everywhere if it holds
for increasing triples and for triples whose first two entries agree. -/
theorem sym3 {P : ℕ → ℕ → ℕ → Prop} (h12 : ∀ i j k, P i j k → P j i k)
    (h23 : ∀ i j k, P i j k → P i k j) (hs : ∀ i j k, i < j → j < k → P i j k)
    (hd : ∀ i k, P i i k) (i j k : ℕ) : P i j k := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rcases lt_trichotomy j k with hjk | rfl | hjk
    · exact hs i j k hij hjk
    · exact h12 _ _ _ (h23 _ _ _ (hd j i))
    · rcases lt_trichotomy i k with hik | rfl | hik
      · exact h23 _ _ _ (hs i k j hik hjk)
      · exact h23 _ _ _ (hd i j)
      · exact h23 _ _ _ (h12 _ _ _ (hs k i j hik hij))
  · exact hd i k
  · rcases lt_trichotomy i k with hik | rfl | hik
    · exact h12 _ _ _ (hs j i k hij hik)
    · exact h23 _ _ _ (hd i j)
    · rcases lt_trichotomy j k with hjk | rfl | hjk
      · exact h12 _ _ _ (h23 _ _ _ (hs j k i hjk hik))
      · exact h12 _ _ _ (h23 _ _ _ (hd j i))
      · exact h12 _ _ _ (h23 _ _ _ (h12 _ _ _ (hs k j i hjk hij)))

/-! ### The index table -/

/-- The increasing triples in the order of their bits. -/
def triL : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3), (0, 1, 4), (0, 2, 4), (1, 2, 4), (0, 3, 4),
   (1, 3, 4), (2, 3, 4), (0, 1, 5), (0, 2, 5), (1, 2, 5), (0, 3, 5), (1, 3, 5), (2, 3, 5),
   (0, 4, 5), (1, 4, 5), (2, 4, 5), (3, 4, 5)]

/-- The increasing triple with bit `t`. -/
def tri (t : ℕ) : ℕ × ℕ × ℕ := triL.getD t (0, 0, 0)

theorem idx_facts : ∀ i < 6, ∀ j < 6, ∀ k < 6,
    idx i j k = idx j i k ∧ idx i j k = idx i k j ∧ (i = j → idx i j k = 31) := by
  decide +kernel

set_option synthInstance.maxSize 1000 in
theorem idx_sorted : ∀ i < 6, ∀ j < 6, ∀ k < 6, i < j → j < k →
    idx i j k < 20 ∧ tri (idx i j k) = (i, j, k) := by
  decide +kernel

set_option synthInstance.maxSize 1000 in
theorem tri_facts : ∀ t < 20, (tri t).1 < (tri t).2.1 ∧ (tri t).2.1 < (tri t).2.2 ∧
    (tri t).2.2 < 6 ∧ idx (tri t).1 (tri t).2.1 (tri t).2.2 = t ∧ (t < 10 → (tri t).2.2 < 5) := by
  decide +kernel

theorem bit_eq_testBit (m i j k : ℕ) : bit m i j k = (m.testBit (idx i j k)).toNat := by
  rw [Nat.toNat_testBit, ← Nat.shiftRight_eq_div_pow]; rfl

theorem bit_le_one (m i j k : ℕ) : bit m i j k ≤ 1 := by
  have : bit m i j k = (m >>> idx i j k) % 2 := rfl
  omega

theorem bit_s12 (m : ℕ) {i j k : ℕ} (hi : i < 6) (hj : j < 6) (hk : k < 6) :
    bit m i j k = bit m j i k := by
  unfold bit; rw [(idx_facts i hi j hj k hk).1]

theorem bit_s23 (m : ℕ) {i j k : ℕ} (hi : i < 6) (hj : j < 6) (hk : k < 6) :
    bit m i j k = bit m i k j := by
  unfold bit; rw [(idx_facts i hi j hj k hk).2.1]

theorem bit_irr {m : ℕ} (hm : m < 2 ^ 31) {i k : ℕ} (hi : i < 6) (hk : k < 6) :
    bit m i i k = 0 := by
  rw [bit_eq_testBit, (idx_facts i hi i hi k hk).2.2 rfl, Nat.testBit_lt_two_pow hm]; rfl

/-- The masks of edge indicators restricted to `{0, …, 5}`: the indicator of a mask is good
on `{0, …, 5}` up to freeness. -/
theorem bit_eq_one_iff (m i j k : ℕ) : bit m i j k = 1 ↔ m.testBit (idx i j k) = true := by
  rw [bit_eq_testBit]; cases m.testBit (idx i j k) <;> simp

/-- The element of `Fin 6` with value `i % 6`. -/
def toF (i : ℕ) : Fin 6 := ⟨i % 6, Nat.mod_lt _ (by norm_num)⟩

@[simp] theorem toF_val (i : Fin 6) : toF i = i := Fin.ext (Nat.mod_eq_of_lt i.2)

theorem val_toF {i : ℕ} (h : i < 6) : (toF i : ℕ) = i := Nat.mod_eq_of_lt h

/-- Every good edge indicator is, on `{0, …, 5}`, the indicator of a mask. -/
theorem exists_mask {β : ℕ → ℕ → ℕ → ℕ} (hβ : Good β) :
    ∃ m < 2 ^ 20, ∀ i j k : ℕ, i < 6 → j < 6 → k < 6 → bit m i j k = β i j k := by
  let f : Fin 20 → Bool := fun t => decide (β (tri t).1 (tri t).2.1 (tri t).2.2 = 1)
  have hm : Nat.ofBits f < 2 ^ 20 := Nat.ofBits_lt_two_pow f
  refine ⟨Nat.ofBits f, hm, fun i j k => ?_⟩
  refine sym3 (P := fun i j k => i < 6 → j < 6 → k < 6 → bit (Nat.ofBits f) i j k = β i j k)
    ?_ ?_ ?_ ?_ i j k
  · intro i j k h hj hi hk
    rw [bit_s12 _ hj hi hk, ← hβ.s12]; exact h hi hj hk
  · intro i j k h hi hk hj
    rw [bit_s23 _ hi hk hj, ← hβ.s23]; exact h hi hj hk
  · intro i j k hij hjk hi hj hk
    obtain ⟨hlt, htri⟩ := idx_sorted i hi j hj k hk hij hjk
    rw [bit_eq_testBit, Nat.testBit_ofBits_lt f _ hlt]
    simp only [f, htri]
    have := hβ.le_one i j k
    by_cases h1 : β i j k = 1
    · simp [h1]
    · have : β i j k = 0 := by omega
      simp [this]
  · intro i k hi _ hk
    rw [bit_irr (lt_trans hm (by norm_num)) hi hk, hβ.irr]

end Three.Dens
