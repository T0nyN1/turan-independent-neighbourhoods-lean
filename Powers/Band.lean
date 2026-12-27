import Powers.Band.Cert1
import Powers.Band.Cert2
import Powers.High.Main

/-!
# The scalar inequalities for `8/5 ≤ p ≤ 49/20`, `1/2 ≤ a ≤ 361/500`

`goodOn` is the hypothesis of `High.rangeOn_of_good`, with the margins `η = 1/1000` and `θ = 1/100`; `band` is the resulting bound.
The certificate has 24 cells in the `(p, a)`-plane (`Powers/Band/Cert1.lean`, `Cert2.lean`), the checker is in `Powers/Band/Check.lean`.
-/

namespace Powers.Band

theorem chain_sound {r0 r1 E : ℕ} {r a : ℝ} (hr0 : (r0 : ℝ) / 100 ≤ r) (hr1 : r ≤ (r1 : ℝ) / 100) (ha1 : a ≤ (E : ℝ) / 10 ^ 6) :
    ∀ (l : List Cell) (A : ℕ), chain r0 r1 A l E = true → (A : ℝ) / 10 ^ 6 ≤ a → ((A : ℝ) / 10 ^ 6 < a ∨ l ≠ []) →
      ∃ B δ Λ y₀ y₁ m l₁ l₂ : ℝ, B * a ^ r = (1 - a) ^ r ∧ δ * (4 + r) ≤ 1 - B ∧ Λ * a ^ r ≤ 6 * lam 4 (1 + r) ∧ 0 ≤ l₁ ∧
        3 * l₁ ≤ (1 - 1 / 100) * B ∧ m ≤ 10 ∧ 0 ≤ l₂ ∧ l₂ ≤ 10 ∧ High.Good a B δ Λ y₀ y₁ m l₁ l₂ (1 / 1000)
  | [], A, h, _, h1 => by
    have h2 : A = E := AdmPart.beq_iff'.1 h
    subst h2
    rcases h1 with h1 | h1
    · exact absurd ha1 (not_le.2 h1)
    · exact absurd rfl h1
  | c :: l, A, h, h0, _ => by
    simp only [chain, and4, AdmPart.beq_iff'] at h
    obtain ⟨⟨⟨⟨e0, e1⟩, e2⟩, hc⟩, hl⟩ := h
    rcases le_or_gt a ((c.a1 : ℝ) / 10 ^ 6) with h2 | h2
    · exact cell_sound hc (by rw [e0]; exact hr0) (by rw [e1]; exact hr1) (by rw [e2]; exact h0) h2
    · exact chain_sound hr0 hr1 ha1 l _ hl h2.le (Or.inl h2)

theorem row_sound {r0 r1 : ℕ} {l : List Cell} (h : rowOK r0 r1 l = true) {r a : ℝ} (hr0 : (r0 : ℝ) / 100 ≤ r) (hr1 : r ≤ (r1 : ℝ) / 100)
    (ha0 : 1 / 2 ≤ a) (ha1 : a ≤ 722 / 1000) :
    ∃ B δ Λ y₀ y₁ m l₁ l₂ : ℝ, B * a ^ r = (1 - a) ^ r ∧ δ * (4 + r) ≤ 1 - B ∧ Λ * a ^ r ≤ 6 * lam 4 (1 + r) ∧ 0 ≤ l₁ ∧
      3 * l₁ ≤ (1 - 1 / 100) * B ∧ m ≤ 10 ∧ 0 ≤ l₂ ∧ l₂ ≤ 10 ∧ High.Good a B δ Λ y₀ y₁ m l₁ l₂ (1 / 1000) := by
  refine chain_sound (E := 722000) hr0 hr1 (by norm_num; linarith) l 500000 h (by norm_num; linarith) (Or.inr ?_)
  rintro rfl
  exact absurd (show Nat.beq 500000 722000 = true from h) (by decide)

/-- The scalar inequalities on the whole region, with uniform margins. -/
theorem goodOn : High.GoodOn {q | 8 / 5 ≤ q.1 ∧ q.1 ≤ 49 / 20 ∧ 1 / 2 ≤ q.2 ∧ q.2 ≤ 722 / 1000} (1 / 1000) (1 / 100) := by
  rintro ⟨p, a⟩ ⟨h0, h1, h2, h3⟩
  simp only at h0 h1 h2 h3
  have key : ∃ B δ Λ y₀ y₁ m l₁ l₂ : ℝ, B * a ^ (p - 1) = (1 - a) ^ (p - 1) ∧ δ * (4 + (p - 1)) ≤ 1 - B ∧
      Λ * a ^ (p - 1) ≤ 6 * lam 4 (1 + (p - 1)) ∧ 0 ≤ l₁ ∧ 3 * l₁ ≤ (1 - 1 / 100) * B ∧ m ≤ 10 ∧ 0 ≤ l₂ ∧ l₂ ≤ 10 ∧
      High.Good a B δ Λ y₀ y₁ m l₁ l₂ (1 / 1000) := by
    rcases le_total (p - 1) (77 / 100) with h4 | h4
    · exact row_sound row0_ok (by push_cast; linarith) (by push_cast; linarith) h2 h3
    rcases le_total (p - 1) (94 / 100) with h5 | h5
    · exact row_sound row1_ok (by push_cast; linarith) (by push_cast; linarith) h2 h3
    rcases le_total (p - 1) (111 / 100) with h6 | h6
    · exact row_sound row2_ok (by push_cast; linarith) (by push_cast; linarith) h2 h3
    rcases le_total (p - 1) (128 / 100) with h7 | h7
    · exact row_sound row3_ok (by push_cast; linarith) (by push_cast; linarith) h2 h3
    · exact row_sound row4_ok (by push_cast; linarith) (by push_cast; linarith) h2 h3
  rw [show 4 + (p - 1) = 3 + p by ring, show 1 + (p - 1) = p by ring] at key
  exact key

/-- The bound for 4-graphs for `8/5 ≤ p ≤ 49/20` and `1/2 ≤ a ≤ 361/500`; the set is `HighSet` of `Powers/Assemble.lean`. -/
theorem band : RangeOn {q | 8 / 5 ≤ q.1 ∧ q.1 ≤ 49 / 20 ∧ 1 / 2 ≤ q.2 ∧ q.2 ≤ 722 / 1000} :=
  High.rangeOn_of_good (by norm_num) (by norm_num) (fun _ hq => ⟨by linarith [hq.1], by linarith [hq.2.1], hq.2.2.1, hq.2.2.2⟩) goodOn

end Powers.Band
