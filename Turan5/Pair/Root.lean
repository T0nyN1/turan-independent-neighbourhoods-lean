import Turan5.Pair.Exists

/-!
# Section 3.4: the parameters of a supporting pair lie in the root boxes

`c = (1 - κ) r`, `ζ = b - κ a - c` for a low intercept, `e = a - (b - c) / κ` for a high intercept.
-/

set_option linter.unusedSectionVars false

namespace Turan5

open Finset

namespace Pair

/-- A point of a segment as a convex combination of the ends. -/
theorem exists_affine {t s d : ℝ} (hts : t < s) (h1 : t ≤ d) (h2 : d ≤ s) :
    ∃ f, 0 ≤ f ∧ f ≤ 1 ∧ d = (1 - f) * t + f * s := by
  have h0 : 0 < s - t := by linarith
  refine ⟨(d - t) / (s - t), div_nonneg (by linarith) h0.le, (div_le_one h0).2 (by linarith), ?_⟩
  field_simp
  ring

end Pair

open Pair in
/-- The two cases of Section 3.4. -/
theorem intoRoot : IntoRoot := by
  intro hP hHS hLS hHC hLC V _ _ G μ A η hc hη hA ha' ha
  obtain ⟨κ, r, I₀, I₁, hS⟩ := hP V G μ A η hc hη hA
  have hpos := hc.weight.pos
  set a := wt μ A with hadef
  have hκ := hS.κ_pos
  have hκ1 := hS.κ_le
  have hr := hS.r_nonneg
  have hrt : r ≤ (1 - a) / 4 := hS.r_le.trans hS.left
  have hc0 : 0 ≤ (1 - κ) * r := mul_nonneg (by linarith) hr
  have hct : (1 - κ) * r ≤ (1 - κ) * ((1 - a) / 4) := mul_le_mul_of_nonneg_left hrt (by linarith)
  have hd₁ := dOf_le hpos A I₁
  have hy₁ := yOf_le hc.weight A I₁
  have hon := hS.on₁
  have hr' : r ≤ 12 / 100 := by linarith
  rcases le_total (κ * a + (1 - κ) * r) (1 - a) with h | h
  · -- low intercept
    have hm : (1 - a) * (40 / 81 - 2 / 10 ^ 12) ≤ κ * a + (1 - κ) * r := mean_le hc hη A fun I hI => by
      have h1 := hS.line I hI
      have h2 := mul_le_mul_of_nonneg_left (dOf_le hpos A I) hκ.le
      linarith
    obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = 1 - a - κ * a - (1 - κ) * r := ⟨_, rfl⟩
    obtain ⟨f, hf0, hf1, hf⟩ := exists_affine (t := (1 - a) / 4) (s := a) (by linarith) hS.right hd₁
    obtain ⟨b, d, hb, hbz, hin, hl, hd⟩ := hLC a ζ r f ha ha' (by linarith) (by linarith) hr hr' hf0 hf1
    exact hLS V G μ A I₀ I₁ κ r ζ f η b d hc hη hA hS (by linarith) (by rw [← hadef]; linarith) hf hf0 hf1 hb hbz hin hl hd
  · -- high intercept
    obtain ⟨e, he⟩ : ∃ e, e = a - ((1 - a) - (1 - κ) * r) / κ := ⟨_, rfl⟩
    have heq : κ * (a - e) = (1 - a) - (1 - κ) * r := by rw [he]; field_simp; ring
    have he0 : 0 ≤ e := by
      by_contra hneg
      have := mul_pos hκ (neg_pos.2 (not_le.1 hneg))
      linarith
    have hae : 1 - a ≤ a - e := by
      refine le_of_mul_le_mul_left ?_ hκ
      rw [heq]
      have := mul_nonneg (show 0 ≤ 1 - κ by linarith) (show 0 ≤ 1 - a by linarith)
      linarith
    have hde : dOf μ A I₁ ≤ a - e := by
      refine le_of_mul_le_mul_left ?_ hκ
      linarith
    obtain ⟨f, hf0, hf1, hf⟩ := exists_affine (t := (1 - a) / 4) (s := a - e) (by linarith) hS.right hde
    obtain ⟨st, b, d, hb, hin, hst, hl, hd⟩ := hHC a e r f ha ha' he0 (by linarith) hr hr' hf0 hf1
    exact hHS V G μ A I₀ I₁ κ r e f η st b d hc hη hA hS he0 (by rw [← hadef]; linarith) hf hf0 hf1 hb hin hst hl hd

end Turan5
