import Powers.Adm.Basic

/-!
# The checker for part (ii) of Theorem 3.3, and its soundness

All numbers are naturals over the common denominator `S`. The exponent is `T / D`; the comparison `(X / Y) ^ (T / D) ≤ Z / S` is
`X ^ T * S ^ D ≤ Z ^ D * Y ^ T`.
-/

namespace Powers.AdmPart

open Finset

/-- The box `[previous a, a]`, with `ξ`, `κ` and upper bounds for the four powers. If `κ = 1` (condition (A)), then `ξ` is not used. -/
structure Row where
  a : ℕ
  ξ : ℕ
  κ : ℕ
  α : ℕ
  β : ℕ
  γ : ℕ
  δ : ℕ

/-- `(X / Y) ^ (T / D) ≤ Z / S` -/
def pw (D T S X Y Z : ℕ) : Bool := Nat.ble (X ^ T * S ^ D) (Z ^ D * Y ^ T)

/-- `(C / Q) θ ≤ 1` for `a = A / S` and `ξ = X / S` -/
def thOK (k D T S A X C Q G E : ℕ) : Bool :=
  Nat.blt S (A + X) && Nat.blt (X + S) (2 * A) && Nat.blt A S && Nat.ble G S && Nat.ble E S &&
  pw D T S (S - X) A G && pw D T S (X + (S - A)) A E &&
  Nat.ble (C * (S ^ (k - 2) - (2 * A - S) ^ (k - 2)) * S) (2 * X ^ (k - 2) * (S - G) * Q) &&
  Nat.ble (C * ((k - 2) * (S - A)) * S) (2 * (2 * A - S) * (S - E) * Q) &&
  (Nat.beq (k % 2) 0 || Nat.ble (C * (k * (S - A) ^ (k - 1))) (Q * A ^ (k - 1)))

/-- The weight, times `2 S ^ k`. -/
def wt (k S A K : ℕ) : ℕ := (S - K) * (S ^ (k - 1) + (2 * A - S) ^ (k - 1)) + 2 * K * A ^ (k - 1)

/-- One box. -/
def boxOK (k D T S A₀ M A : ℕ) (r : Row) : Bool :=
  Nat.ble S (2 * A) && Nat.ble A r.a && Nat.ble r.a A₀ && Nat.ble r.κ S &&
  pw D T S r.a A₀ r.α && pw D T S (S - A) A₀ r.β &&
  Nat.ble (2 * S ^ k * r.α + wt k S A r.κ * r.β) (2 * S ^ k * M + wt k S A r.κ * r.α) &&
  (Nat.beq r.κ S || thOK k D T S A r.ξ (S - r.κ) S r.γ r.δ)

/-- The boxes from `A` to `E`. -/
def chain (k D T S A₀ M : ℕ) : ℕ → List Row → ℕ → Bool
  | A, [], E => Nat.beq A E
  | A, r :: l, E => boxOK k D T S A₀ M A r && chain k D T S A₀ M r.a l E

theorem chain_append {k D T S A₀ M E E' : ℕ} {l l' : List Row} : ∀ {A : ℕ}, chain k D T S A₀ M A l E = true →
    chain k D T S A₀ M E l' E' = true → chain k D T S A₀ M A (l ++ l') E' = true := by
  induction l with
  | nil => intro A h h'; rw [chain, Nat.beq_eq] at h; subst h; exact h'
  | cons r l ih =>
    intro A h h'
    rw [chain, Bool.and_eq_true] at h
    rw [List.cons_append, chain, Bool.and_eq_true]
    exact ⟨h.1, ih h.2 h'⟩

/-- Condition (B) with margin `1/1000` at `E`. -/
def endOK (k D T S E X G H : ℕ) : Bool :=
  Nat.ble (1000 * (S - E) + S) (1000 * X) && Nat.ble (1000 * (X + S) + S) (2000 * E) && thOK k D T S E X 1000 999 G H

/-- `M / S` is at most `999/1000` times the lower bound for `λ / a₀ ^ p`; `R / S` is a lower bound for `((1 - a₀) / a₀) ^ (T' / D')`. -/
def headOK (k D T S A₀ M D' T' R : ℕ) : Bool :=
  Nat.blt S (2 * A₀) && Nat.blt A₀ S && pw D T S S (2 * A₀) M &&
  Nat.ble (2000 * S ^ k * M) (999 * ((S ^ (k - 1) - (2 * A₀ - S) ^ (k - 1)) * S + (S ^ (k - 1) + (2 * A₀ - S) ^ (k - 1)) * R) * S) &&
  (Nat.beq R 0 || (Nat.beq (k % 2) 0 && Nat.blt 0 D' && Nat.ble (R ^ D' * A₀ ^ T') ((S - A₀) ^ T' * S ^ D')))

/-! ## Soundness -/

variable {k D T S : ℕ}

theorem pw_sound {X Y Z : ℕ} (hD : 0 < D) (hS : 0 < S) (hY : 0 < Y) (h : pw D T S X Y Z = true) :
    ((X : ℝ) / Y) ^ ((T : ℝ) / D) ≤ (Z : ℝ) / S := by
  have h1 : X ^ T * S ^ D ≤ Z ^ D * Y ^ T := Nat.le_of_ble_eq_true h
  have h2 : (X : ℝ) ^ T * (S : ℝ) ^ D ≤ (Z : ℝ) ^ D * (Y : ℝ) ^ T := by exact_mod_cast h1
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hx : (0 : ℝ) ≤ (X : ℝ) / Y := by positivity
  have hz : (0 : ℝ) ≤ (Z : ℝ) / S := by positivity
  have h3 : ((X : ℝ) / Y) ^ T ≤ ((Z : ℝ) / S) ^ D := by
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; exact h2
  calc ((X : ℝ) / Y) ^ ((T : ℝ) / D) = (((X : ℝ) / Y) ^ T) ^ ((D : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx, ← div_eq_mul_inv (T : ℝ)]
    _ ≤ (((Z : ℝ) / S) ^ D) ^ ((D : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h3 (by positivity)
    _ = (Z : ℝ) / S := Real.pow_rpow_inv_natCast hz hD.ne'

theorem pw_sound_low {X Y Z : ℕ} (hD : 0 < D) (hS : 0 < S) (hY : 0 < Y) (h : Z ^ D * Y ^ T ≤ X ^ T * S ^ D) :
    (Z : ℝ) / S ≤ ((X : ℝ) / Y) ^ ((T : ℝ) / D) := by
  have h2 : (Z : ℝ) ^ D * (Y : ℝ) ^ T ≤ (X : ℝ) ^ T * (S : ℝ) ^ D := by exact_mod_cast h
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hx : (0 : ℝ) ≤ (X : ℝ) / Y := by positivity
  have hz : (0 : ℝ) ≤ (Z : ℝ) / S := by positivity
  have h3 : ((Z : ℝ) / S) ^ D ≤ ((X : ℝ) / Y) ^ T := by
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; exact h2
  calc (Z : ℝ) / S = (((Z : ℝ) / S) ^ D) ^ ((D : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hz hD.ne').symm
    _ ≤ (((X : ℝ) / Y) ^ T) ^ ((D : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h3 (by positivity)
    _ = ((X : ℝ) / Y) ^ ((T : ℝ) / D) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx, ← div_eq_mul_inv (T : ℝ)]

theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := by rw [Nat.ble_eq]
theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := by rw [Nat.blt, Nat.ble_eq, Nat.succ_le_iff]
theorem beq_iff' {a b : ℕ} : Nat.beq a b = true ↔ a = b := by rw [Nat.beq_eq]

theorem thOK_sound (hk : 3 ≤ k) (hD : 0 < D) (hT : 0 < T) (hS : 0 < S) {A X C Q G E : ℕ} (hQ : 0 < Q) (h : thOK k D T S A X C Q G E = true)
    {p a : ℝ} (hp : (T : ℝ) / D ≤ p) (ha : (A : ℝ) / S ≤ a) (ha1 : a < 1) :
    1 - (A : ℝ) / S < (X : ℝ) / S ∧ (X : ℝ) / S < 2 * ((A : ℝ) / S) - 1 ∧ (C : ℝ) / Q * θ k p a ((X : ℝ) / S) ≤ 1 := by
  simp only [thOK, Bool.and_eq_true, Bool.or_eq_true, ble_iff, blt_iff, beq_iff'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  have hA : 0 < A := by omega
  have hX : X ≤ S := by omega
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hq : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have g1 := pw_sound hD hS hA h6
  have g2 := pw_sound hD hS hA h7
  have e1 : (((S - X : ℕ) : ℝ) / A) = (1 - (X : ℝ) / S) / ((A : ℝ) / S) := by rw [Nat.cast_sub hX]; field_simp
  have e2 : (((X + (S - A) : ℕ) : ℝ) / A) = ((X : ℝ) / S + (1 - (A : ℝ) / S)) / ((A : ℝ) / S) := by
    rw [Nat.cast_add, Nat.cast_sub h3.le]; field_simp
  rw [e1] at g1
  rw [e2] at g2
  have i1 : 1 - (A : ℝ) / S < (X : ℝ) / S := by
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hs]; have : (S : ℝ) < A + X := by exact_mod_cast h1
    linarith
  have i2 : (X : ℝ) / S < 2 * ((A : ℝ) / S) - 1 := by
    rw [lt_sub_iff_add_lt, ← mul_div_assoc, div_add_one hs.ne', div_lt_div_iff_of_pos_right hs]; exact_mod_cast h2
  have hAS : 2 * ((A : ℝ) / S) - 1 = ((2 * A - S : ℕ) : ℝ) / S := by
    rw [Nat.cast_sub (by omega)]; push_cast; field_simp
  have hAS' : 1 - (A : ℝ) / S = ((S - A : ℕ) : ℝ) / S := by rw [Nat.cast_sub h3.le]; field_simp
  have hk2 : ((k : ℝ) - 2) = ((k - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
  refine ⟨i1, i2, theta_le hk (P := (T : ℝ) / D) ha ha1 i1 i2 (by positivity) hp g1 g2 (by positivity) ?_ ?_ ?_⟩
  · have hpw : (2 * A - S) ^ (k - 2) ≤ S ^ (k - 2) := Nat.pow_le_pow_left (by omega) _
    have h8' : (C : ℝ) * ((S : ℝ) ^ (k - 2) - ((2 * A - S : ℕ) : ℝ) ^ (k - 2)) * S ≤ 2 * (X : ℝ) ^ (k - 2) * ((S : ℝ) - G) * Q := by
      have := (Nat.cast_le (α := ℝ)).2 h8
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hpw, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h4] at this
      push_cast at this ⊢
      exact this
    rw [hAS, div_pow, div_pow]
    have hsp : (0 : ℝ) < (S : ℝ) ^ (k - 2) := by positivity
    have l : (C : ℝ) / Q * (1 - ((2 * A - S : ℕ) : ℝ) ^ (k - 2) / (S : ℝ) ^ (k - 2)) =
        (C : ℝ) * ((S : ℝ) ^ (k - 2) - ((2 * A - S : ℕ) : ℝ) ^ (k - 2)) * S / (Q * S ^ (k - 2) * S) := by field_simp
    have r : 2 * ((X : ℝ) ^ (k - 2) / (S : ℝ) ^ (k - 2)) * (1 - (G : ℝ) / S) = 2 * (X : ℝ) ^ (k - 2) * ((S : ℝ) - G) * Q / (Q * S ^ (k - 2) * S) := by
      field_simp
    rw [l, r]
    exact div_le_div_of_nonneg_right h8' (by positivity)
  · have h9' : (C : ℝ) * (((k - 2 : ℕ) : ℝ) * ((S - A : ℕ) : ℝ)) * S ≤ 2 * ((2 * A - S : ℕ) : ℝ) * ((S : ℝ) - E) * Q := by
      have := (Nat.cast_le (α := ℝ)).2 h9
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h5] at this
      exact_mod_cast this
    rw [hAS, hAS', hk2]
    have l : (C : ℝ) / Q * (((k - 2 : ℕ) : ℝ) * (((S - A : ℕ) : ℝ) / S)) = (C : ℝ) * (((k - 2 : ℕ) : ℝ) * ((S - A : ℕ) : ℝ)) * S / (Q * S * S) := by
      field_simp
    have r : 2 * (((2 * A - S : ℕ) : ℝ) / S) * (1 - (E : ℝ) / S) = 2 * ((2 * A - S : ℕ) : ℝ) * ((S : ℝ) - E) * Q / (Q * S * S) := by field_simp
    rw [l, r]
    exact div_le_div_of_nonneg_right h9' (by positivity)
  · intro ho
    rcases h10 with h10 | h10
    · rcases ho with ⟨m, rfl⟩; omega
    · have h10' : (C : ℝ) * (k * ((S - A : ℕ) : ℝ) ^ (k - 1)) ≤ Q * (A : ℝ) ^ (k - 1) := by exact_mod_cast h10
      rw [hAS', div_pow, div_pow]
      have l : (C : ℝ) / Q * (k * (((S - A : ℕ) : ℝ) ^ (k - 1) / (S : ℝ) ^ (k - 1))) = (C : ℝ) * (k * ((S - A : ℕ) : ℝ) ^ (k - 1)) / (Q * S ^ (k - 1)) := by
        field_simp
      have r : (A : ℝ) ^ (k - 1) / (S : ℝ) ^ (k - 1) = Q * (A : ℝ) ^ (k - 1) / (Q * S ^ (k - 1)) := by field_simp
      rw [l, r]
      exact div_le_div_of_nonneg_right h10' (by positivity)

/-- The data of a segment: `M / S` is a lower bound for `(1 - η) λ / a₀ ^ p`. -/
def LamBound (k : ℕ) (p : ℝ) (S A₀ M : ℕ) : Prop :=
  (M : ℝ) / S * ((A₀ : ℝ) / S) ^ p ≤ (1 - 1 / 1000) * (((k - 1).factorial : ℝ) * lam k p)

theorem boxOK_sound (hk : 3 ≤ k) (hD : 0 < D) (hT : 0 < T) (hS : 0 < S) {A₀ M A : ℕ} {r : Row} (hA₀ : A₀ < S)
    (h : boxOK k D T S A₀ M A r = true) {p a : ℝ} (hp : (T : ℝ) / D ≤ p) (hl : LamBound k p S A₀ M) (ha : (A : ℝ) / S ≤ a) (ha' : a ≤ (r.a : ℝ) / S) :
    CondA k p (1 / 1000) a ∨ CondC k p (1 / 1000) a := by
  simp only [boxOK, Bool.and_eq_true, Bool.or_eq_true, ble_iff, beq_iff'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have hA₀0 : 0 < A₀ := by omega
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hA0' : (0 : ℝ) < A₀ := by exact_mod_cast hA₀0
  have hP : 0 < (T : ℝ) / D := by positivity
  have hp0 : 0 < p := hP.trans_le hp
  have ha₁ : (1 : ℝ) / 2 ≤ (A : ℝ) / S := by
    rw [div_le_div_iff₀ (by norm_num) hs]; have : (S : ℝ) ≤ 2 * A := by exact_mod_cast h1
    linarith
  have hr : (r.a : ℝ) / S ≤ (A₀ : ℝ) / S := div_le_div_of_nonneg_right (by exact_mod_cast h3) hs.le
  have ha₀ : (A₀ : ℝ) / S < 1 := (div_lt_one hs).2 (by exact_mod_cast hA₀)
  have g1 := pw_sound hD hS hA₀0 h5
  have g2 := pw_sound hD hS hA₀0 h6
  have e1 : (r.a : ℝ) / A₀ = ((r.a : ℝ) / S) / ((A₀ : ℝ) / S) := by field_simp
  have e2 : ((S - A : ℕ) : ℝ) / A₀ = (1 - (A : ℝ) / S) / ((A₀ : ℝ) / S) := by rw [Nat.cast_sub (by omega)]; field_simp
  rw [e1] at g1
  rw [e2] at g2
  have hκ : (r.κ : ℝ) / S ≤ 1 := (div_le_one hs).2 (by exact_mod_cast h4)
  have hAS : 2 * ((A : ℝ) / S) - 1 = ((2 * A - S : ℕ) : ℝ) / S := by
    rw [Nat.cast_sub (by omega)]; push_cast; field_simp
  have hsk : (S : ℝ) ^ k = (S : ℝ) ^ (k - 1) * S := by rw [← pow_succ]; congr 1; omega
  have hw : (1 - (r.κ : ℝ) / S) * sP k ((A : ℝ) / S) + (r.κ : ℝ) / S * ((A : ℝ) / S) ^ (k - 1) = (wt k S A r.κ : ℝ) / (2 * S ^ k) := by
    rw [sP, hAS, div_pow, div_pow, wt, hsk]
    push_cast [Nat.cast_sub h4]
    field_simp
  have hmain : (1 - (wt k S A r.κ : ℝ) / (2 * S ^ k)) * ((r.α : ℝ) / S) + (wt k S A r.κ : ℝ) / (2 * S ^ k) * ((r.β : ℝ) / S) ≤ (M : ℝ) / S := by
    have h7' : 2 * (S : ℝ) ^ k * r.α + (wt k S A r.κ : ℝ) * r.β ≤ 2 * S ^ k * M + (wt k S A r.κ : ℝ) * r.α := by exact_mod_cast h7
    have l : (1 - (wt k S A r.κ : ℝ) / (2 * S ^ k)) * ((r.α : ℝ) / S) + (wt k S A r.κ : ℝ) / (2 * S ^ k) * ((r.β : ℝ) / S) =
        (2 * (S : ℝ) ^ k * r.α + (wt k S A r.κ : ℝ) * r.β - (wt k S A r.κ : ℝ) * r.α) / (2 * S ^ k * S) := by field_simp; ring
    have r' : (M : ℝ) / S = 2 * S ^ k * M / (2 * S ^ k * S) := by field_simp
    rw [l, r']
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have core := fun (κ₀ : ℝ) (h0 : 0 ≤ κ₀) (h1 : κ₀ ≤ (r.κ : ℝ) / S) =>
    box_core hk (κ₀ := κ₀) ha₁ ha ha' hr ha₀ hP hp g1 g2 h0 h1 hκ hl (by rw [hw]; exact hmain)
  rcases h8 with h8 | h8
  · left
    have := core 1 zero_le_one (by rw [h8, div_self hs.ne'])
    rw [CondA]; linarith
  · right
    have ha1 : a < 1 := by linarith
    obtain ⟨i1, i2, i3⟩ := thOK_sound hk hD hT hS hS h8 hp ha ha1
    refine ⟨by linarith, (r.ξ : ℝ) / S, by linarith, by linarith, core _ (le_max_left _ _) ?_⟩
    refine kappa_le hk hp0 ha1 (by linarith) (by linarith) (by positivity) ?_
    have : 1 - (r.κ : ℝ) / S = ((S - r.κ : ℕ) : ℝ) / S := by rw [Nat.cast_sub h4]; field_simp
    rw [this]; exact i3

theorem chain_sound (hk : 3 ≤ k) (hD : 0 < D) (hT : 0 < T) (hS : 0 < S) {A₀ M : ℕ} (hA₀ : A₀ < S) {p : ℝ} (hp : (T : ℝ) / D ≤ p)
    (hl : LamBound k p S A₀ M) {a : ℝ} (l : List Row) : ∀ {A E : ℕ}, chain k D T S A₀ M A l E = true → (A : ℝ) / S ≤ a → a < (E : ℝ) / S →
      CondA k p (1 / 1000) a ∨ CondC k p (1 / 1000) a := by
  induction l with
  | nil =>
    intro A E h h1 h2
    rw [chain, beq_iff'] at h
    subst h; exact absurd h2 (not_lt.2 h1)
  | cons r l ih =>
    intro A E h h1 h2
    rw [chain, Bool.and_eq_true] at h
    rcases le_or_gt a ((r.a : ℝ) / S) with h3 | h3
    · exact boxOK_sound hk hD hT hS hA₀ h.1 hp hl h1 h3
    · exact ih h.2 h3.le h2

theorem endOK_sound (hk : 3 ≤ k) (hD : 0 < D) (hT : 0 < T) (hS : 0 < S) {E X G H : ℕ} (h : endOK k D T S E X G H = true)
    {p a : ℝ} (hp : (T : ℝ) / D ≤ p) (ha : (E : ℝ) / S ≤ a) (ha1 : a < 1) : CondB k p (1 / 1000) a := by
  simp only [endOK, Bool.and_eq_true, ble_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hE : E < S := by
    simp only [thOK, Bool.and_eq_true, blt_iff] at h3; tauto
  obtain ⟨i1, i2, i3⟩ := thOK_sound hk hD hT hS (by norm_num) h3 hp ha ha1
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have j1 : 1 - (E : ℝ) / S + 1 / 1000 ≤ (X : ℝ) / S := by
    have : (1000 * ((S : ℝ) - E) + S) ≤ 1000 * X := by
      have := (Nat.cast_le (α := ℝ)).2 h1
      push_cast [Nat.cast_sub hE.le] at this; exact this
    have e : 1 - (E : ℝ) / S + 1 / 1000 = (1000 * ((S : ℝ) - E) + S) / (1000 * S) := by field_simp
    have e' : (X : ℝ) / S = 1000 * X / (1000 * S) := by field_simp
    rw [e, e']; exact div_le_div_of_nonneg_right this (by positivity)
  have j2 : (X : ℝ) / S ≤ 2 * ((E : ℝ) / S) - 1 - 1 / 1000 := by
    have : 1000 * ((X : ℝ) + S) + S ≤ 2000 * E := by exact_mod_cast h2
    have e : 2 * ((E : ℝ) / S) - 1 - 1 / 1000 = (2000 * E - 1000 * S - S) / (1000 * S) := by field_simp; ring
    have e' : (X : ℝ) / S = 1000 * X / (1000 * S) := by field_simp
    rw [e, e']; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine ⟨by linarith, (X : ℝ) / S, by linarith, by linarith, by linarith, by linarith, ?_⟩
  push_cast at i3
  linarith

theorem headOK_sound (hk : 3 ≤ k) (hD : 0 < D) (hT : 0 < T) (hS : 0 < S) {A₀ M D' T' R : ℕ} (h : headOK k D T S A₀ M D' T' R = true)
    {p : ℝ} (hp : (T : ℝ) / D ≤ p) (hp' : R = 0 ∨ p ≤ (T' : ℝ) / D') :
    A₀ < S ∧ LamBound k p S A₀ M ∧ ∀ a : ℝ, 0 < a → a ≤ 1 / 2 → CondA k p (1 / 1000) a := by
  simp only [headOK, Bool.and_eq_true, Bool.or_eq_true, ble_iff, blt_iff, beq_iff'] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hP : 0 < (T : ℝ) / D := by positivity
  have hp0 : 0 < p := hP.trans_le hp
  have hA0 : 0 < A₀ := by omega
  have hA0' : (0 : ℝ) < A₀ := by exact_mod_cast hA0
  have ha₀ : 1 / 2 < (A₀ : ℝ) / S := by
    rw [div_lt_div_iff₀ (by norm_num) hs]; have : (S : ℝ) < 2 * A₀ := by exact_mod_cast h1
    linarith
  have ha₀1 : (A₀ : ℝ) / S < 1 := (div_lt_one hs).2 (by exact_mod_cast h2)
  have hsub : 1 - (A₀ : ℝ) / S = ((S - A₀ : ℕ) : ℝ) / S := by rw [Nat.cast_sub h2.le]; field_simp
  have hAS : 2 * ((A₀ : ℝ) / S) - 1 = ((2 * A₀ - S : ℕ) : ℝ) / S := by
    rw [Nat.cast_sub (by omega)]; push_cast; field_simp
  have hsk : (S : ℝ) ^ k = (S : ℝ) ^ (k - 1) * S := by rw [← pow_succ]; congr 1; omega
  set u := ((2 * A₀ - S : ℕ) : ℝ) ^ (k - 1) with hu
  -- the bound on the second power
  have hR : (R : ℝ) / S * ((1 + (2 * ((A₀ : ℝ) / S) - 1) ^ (k - 1)) / 2) * ((A₀ : ℝ) / S) ^ p ≤ Pe k ((A₀ : ℝ) / S) * (1 - (A₀ : ℝ) / S) ^ p := by
    have hPe : 0 ≤ Pe k ((A₀ : ℝ) / S) := by
      have q1 := pow_le_sP (k := k) ha₀.le
      have q2 := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - (A₀ : ℝ) / S) (by linarith : 1 - (A₀ : ℝ) / S ≤ (A₀ : ℝ) / S) (k - 1)
      rw [sP] at q1
      rw [Pe]; split_ifs <;> linarith [pow_nonneg (by linarith : 0 ≤ (A₀ : ℝ) / S) (k - 1)]
    rcases h5 with h5 | ⟨⟨h5, h6⟩, h7⟩
    · rw [h5]; simpa using mul_nonneg hPe (Real.rpow_nonneg (by linarith) p)
    · rcases Nat.eq_zero_or_pos R with hR0 | hR0
      · rw [hR0]; simpa using mul_nonneg hPe (Real.rpow_nonneg (by linarith) p)
      · have hp'' := hp'.resolve_left hR0.ne'
        have q := pw_sound_low h6 hS hA0 h7
        have hd : (0 : ℝ) < ((S - A₀ : ℕ) : ℝ) / A₀ := by
          have : 0 < S - A₀ := by omega
          have : (0 : ℝ) < ((S - A₀ : ℕ) : ℝ) := by exact_mod_cast this
          positivity
        have hd1 : ((S - A₀ : ℕ) : ℝ) / A₀ ≤ 1 := (div_le_one hA0').2 (by exact_mod_cast (by omega : S - A₀ ≤ A₀))
        have q' := q.trans (Real.rpow_le_rpow_of_exponent_ge hd hd1 hp'')
        have e : (1 - (A₀ : ℝ) / S) ^ p = (((S - A₀ : ℕ) : ℝ) / A₀) ^ p * ((A₀ : ℝ) / S) ^ p := by
          rw [← Real.mul_rpow hd.le (by positivity), hsub]; congr 1; field_simp
        have hodd : ¬ Odd k := by rw [Nat.odd_iff]; omega
        have q0 : 0 ≤ (1 + (2 * ((A₀ : ℝ) / S) - 1) ^ (k - 1)) / 2 := by
          have := pow_nonneg (by linarith : 0 ≤ 2 * ((A₀ : ℝ) / S) - 1) (k - 1)
          linarith
        rw [Pe, ite_eq_right hodd, sub_zero, e, ← mul_assoc, mul_comm ((R : ℝ) / S)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q' q0) (by positivity)
  have hl : LamBound k p S A₀ M := by
    have hlam := lam_ge_at (k := k) (by omega) hp0 (by linarith : 0 ≤ (A₀ : ℝ) / S) ha₀1.le
    have hM : (M : ℝ) / S ≤ (1 - 1 / 1000) * (Po k ((A₀ : ℝ) / S) + (R : ℝ) / S * ((1 + (2 * ((A₀ : ℝ) / S) - 1) ^ (k - 1)) / 2)) := by
      have hpw : (2 * A₀ - S) ^ (k - 1) ≤ S ^ (k - 1) := Nat.pow_le_pow_left (by omega) _
      have h4' : 2000 * (S : ℝ) ^ k * M ≤ 999 * (((S : ℝ) ^ (k - 1) - u) * S + ((S : ℝ) ^ (k - 1) + u) * R) * S := by
        have := (Nat.cast_le (α := ℝ)).2 h4
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hpw] at this
        rw [hu]
        exact_mod_cast this
      rw [Po, hAS, div_pow, ← hu]
      have l : (M : ℝ) / S = 2000 * (S : ℝ) ^ k * M / (2000 * S ^ k * S) := by field_simp
      have r : (1 - 1 / 1000) * ((1 - u / (S : ℝ) ^ (k - 1)) / 2 + (R : ℝ) / S * ((1 + u / (S : ℝ) ^ (k - 1)) / 2)) =
          999 * (((S : ℝ) ^ (k - 1) - u) * S + ((S : ℝ) ^ (k - 1) + u) * R) * S / (2000 * S ^ k * S) := by
        rw [hsk]; field_simp; ring
      rw [l, r]
      exact div_le_div_of_nonneg_right h4' (by positivity)
    have hc : 0 ≤ ((A₀ : ℝ) / S) ^ p := by positivity
    rw [LamBound]
    calc (M : ℝ) / S * ((A₀ : ℝ) / S) ^ p
        ≤ (1 - 1 / 1000) * (Po k ((A₀ : ℝ) / S) + (R : ℝ) / S * ((1 + (2 * ((A₀ : ℝ) / S) - 1) ^ (k - 1)) / 2)) * ((A₀ : ℝ) / S) ^ p :=
          mul_le_mul_of_nonneg_right hM hc
      _ ≤ _ := by nlinarith
  refine ⟨h2, hl, fun a ha ha2 => condA_half ha₀ hP hp ha ha2 hl ?_⟩
  have q := pw_sound hD hS (by omega) h3
  have e : (S : ℝ) / ((2 * A₀ : ℕ) : ℝ) = 1 / 2 / ((A₀ : ℝ) / S) := by push_cast; field_simp
  rwa [e] at q

/-- The certificate of one segment proves admissibility for all `p` from `T / D` to `T' / D'`, or for all `p ≥ T / D` if `R = 0`. -/
theorem segment (hk : 3 ≤ k) {A₀ M D' T' R B E X G H : ℕ} {l : List Row} (hD : 0 < D) (hT : 0 < T) (hS : 0 < S) (hB : 2 * B = S)
    (h1 : headOK k D T S A₀ M D' T' R = true) (h2 : chain k D T S A₀ M B l E = true) (h3 : endOK k D T S E X G H = true)
    {p : ℝ} (hp : (T : ℝ) / D ≤ p) (hp' : R = 0 ∨ p ≤ (T' : ℝ) / D') : Adm k p (1 / 1000) := by
  obtain ⟨g1, g2, g3⟩ := headOK_sound hk hD hT hS h1 hp hp'
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hB' : (B : ℝ) / S = 1 / 2 := by
    rw [← hB]; have : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
    push_cast; field_simp
  intro a ha ha1
  rcases le_or_gt a (1 / 2) with h | h
  · exact Or.inl (g3 a ha h)
  · rcases lt_or_ge a ((E : ℝ) / S) with h' | h'
    · rcases chain_sound hk hD hT hS g1 hp g2 l h2 (by rw [hB']; exact h.le) h' with q | q
      · exact Or.inl q
      · exact Or.inr (Or.inr q)
    · exact Or.inr (Or.inl (endOK_sound hk hD hT hS h3 hp h' ha1))

end Powers.AdmPart
