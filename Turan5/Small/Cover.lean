import Turan5.Small.Data
import Turan5.Small.Sound

/-!
# The simplices of the certificate cover all vectors `(a' - x', x', 1 - a' - y', y')`

The vectors with `g₀ ≤ a' ≤ g₁` form a polytope with eight vertices, and six simplices cover it
(`cover6`; the parameters `h₁, h₂, h₃` are those of the paper, and the six cases are the orders of these three numbers).
Three edges are halved.
-/

namespace Turan5.Small

open Finset

-- Otherwise `whnf` tries to evaluate the sum over all patterns.
attribute [local irreducible] formVal

/-- `u` is a convex combination of `a, b, c, d`. -/
def InS (a b c d u : Fin 4 → ℝ) : Prop :=
  ∃ p q r s : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ 0 ≤ s ∧ p + q + r + s = 1 ∧
    ∀ i, u i = p * a i + q * b i + r * c i + s * d i

/-- Halving the edge between the vertices `1` and `3`. -/
theorem InS.split13 {a b c d u : Fin 4 → ℝ} (h : InS a b c d u) :
    InS a (fun i => (b i + d i) / 2) c d u ∨ InS a b c (fun i => (b i + d i) / 2) u := by
  obtain ⟨p, q, r, s, hp, hq, hr, hs, h1, hu⟩ := h
  rcases le_total q s with h | h
  · exact .inl ⟨p, 2 * q, r, s - q, hp, by linarith, hr, by linarith, by linarith,
      fun i => by rw [hu]; ring⟩
  · exact .inr ⟨p, q - s, r, 2 * s, hp, by linarith, hr, by linarith, by linarith,
      fun i => by rw [hu]; ring⟩

/-- Halving the edge between the vertices `0` and `3`. -/
theorem InS.split03 {a b c d u : Fin 4 → ℝ} (h : InS a b c d u) :
    InS (fun i => (a i + d i) / 2) b c d u ∨ InS a b c (fun i => (a i + d i) / 2) u := by
  obtain ⟨p, q, r, s, hp, hq, hr, hs, h1, hu⟩ := h
  rcases le_total p s with h | h
  · exact .inl ⟨2 * p, q, r, s - p, by linarith, hq, hr, by linarith, by linarith,
      fun i => by rw [hu]; ring⟩
  · exact .inr ⟨p - s, q, r, 2 * s, by linarith, hq, hr, by linarith, by linarith,
      fun i => by rw [hu]; ring⟩

/-- The eight vertices, for `g = g₀, g₁`. -/
def A00 (g : ℝ) : Fin 4 → ℝ := ![g, 0, 1 - g, 0]
def A10 (g : ℝ) : Fin 4 → ℝ := ![0, g, 1 - g, 0]
def A01 (g : ℝ) : Fin 4 → ℝ := ![g, 0, 0, 1 - g]
def A11 (g : ℝ) : Fin 4 → ℝ := ![0, g, 0, 1 - g]

/-- The number `h₂` of the paper (and `h₃`, with other constants): for `v + w = c₀ + (c₁ - c₀) h₁`, `v, w ≥ 0`. -/
theorem exists_param {c0 c1 h v w : ℝ} (h0 : 0 < c0) (h1 : 0 < c1) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (hs : v + w = c0 + (c1 - c0) * h) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ ((t ≤ h ∧ w = c1 * t ∧ v = c0 + (c1 - c0) * h - c1 * t) ∨
      (h ≤ t ∧ v = c0 * (1 - t) ∧ w = (c1 - c0) * h + c0 * t)) := by
  rcases le_total w (c1 * h) with hc | hc
  · have : w / c1 ≤ h := (div_le_iff₀ h1).2 (by linarith)
    have e : c1 * (w / c1) = w := mul_div_cancel₀ _ h1.ne'
    exact ⟨w / c1, by positivity, this.trans hh1, .inl ⟨this, e.symm, by rw [e]; linarith⟩⟩
  · have hv' : v ≤ c0 * (1 - h) := by linarith
    have : v / c0 ≤ 1 - h := (div_le_iff₀ h0).2 (by linarith)
    have hp : 0 ≤ v / c0 := by positivity
    have e : c0 * (v / c0) = v := mul_div_cancel₀ _ h0.ne'
    exact ⟨1 - v / c0, by linarith, by linarith, .inr ⟨by linarith, by linarith, by linarith⟩⟩

/-- Six simplices cover the polytope. -/
theorem cover6 {g0 g1 : ℝ} (h0 : 0 < g0) (h01 : g0 < g1) (h1 : g1 < 1) {u : Fin 4 → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hs : ∑ i, u i = 1) (hl : g0 ≤ u 0 + u 1) (hr : u 0 + u 1 ≤ g1) :
    InS (A00 g0) (A00 g1) (A10 g1) (A11 g1) u ∨ InS (A00 g0) (A00 g1) (A01 g1) (A11 g1) u ∨
    InS (A00 g0) (A10 g0) (A10 g1) (A11 g1) u ∨ InS (A00 g0) (A10 g0) (A11 g0) (A11 g1) u ∨
    InS (A00 g0) (A01 g0) (A01 g1) (A11 g1) u ∨ InS (A00 g0) (A01 g0) (A11 g0) (A11 g1) u := by
  rw [Fin.sum_univ_four] at hs
  have hd : 0 < g1 - g0 := by linarith
  obtain ⟨h, hh⟩ : ∃ h, h = (u 0 + u 1 - g0) / (g1 - g0) := ⟨_, rfl⟩
  have he : u 0 + u 1 = g0 + (g1 - g0) * h := by rw [hh, mul_div_cancel₀ _ hd.ne']; ring
  have hh0 : 0 ≤ h := by rw [hh]; exact div_nonneg (by linarith) hd.le
  have hh1 : h ≤ 1 := by rw [hh]; exact (div_le_one hd).2 (by linarith)
  obtain ⟨s, hs0, hs1, hsc⟩ := exists_param h0 (h0.trans h01) hh0 hh1 (hu 0) (hu 1) he
  obtain ⟨t, ht0, ht1, htc⟩ := exists_param (c0 := 1 - g0) (c1 := 1 - g1) (h := h) (v := u 2) (w := u 3)
    (by linarith) (by linarith) hh0 hh1 (hu 2) (hu 3) (by linarith)
  rcases hsc with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rcases htc with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
    rcases le_total s t with c1 | c1
  -- s ≤ t ≤ h
  · refine .inr (.inl ⟨1 - h, h - t, t - s, s, by linarith, by linarith, by linarith, by linarith, by ring, fun i => ?_⟩)
    fin_cases i <;> simp [A00, A01, A11] <;> linarith
  -- t ≤ s ≤ h
  · refine .inl ⟨1 - h, h - s, s - t, t, by linarith, by linarith, by linarith, by linarith, by ring, fun i => ?_⟩
    fin_cases i <;> simp [A00, A10, A11] <;> linarith
  -- s ≤ h ≤ t
  · refine .inr (.inr (.inr (.inr (.inl ⟨1 - t, t - h, h - s, s, by linarith, by linarith, by linarith, by linarith,
      by ring, fun i => ?_⟩))))
    fin_cases i <;> simp [A00, A01, A11] <;> linarith
  · refine .inr (.inr (.inr (.inr (.inl ⟨1 - t, t - h, h - s, s, by linarith, by linarith, by linarith, by linarith,
      by ring, fun i => ?_⟩))))
    fin_cases i <;> simp [A00, A01, A11] <;> linarith
  -- t ≤ h ≤ s
  · refine .inr (.inr (.inl ⟨1 - s, s - h, h - t, t, by linarith, by linarith, by linarith, by linarith,
      by ring, fun i => ?_⟩))
    fin_cases i <;> simp [A00, A10, A11] <;> linarith
  · refine .inr (.inr (.inl ⟨1 - s, s - h, h - t, t, by linarith, by linarith, by linarith, by linarith,
      by ring, fun i => ?_⟩))
    fin_cases i <;> simp [A00, A10, A11] <;> linarith
  -- h ≤ s ≤ t
  · refine .inr (.inr (.inr (.inr (.inr ⟨1 - t, t - s, s - h, h, by linarith, by linarith, by linarith, by linarith,
      by ring, fun i => ?_⟩))))
    fin_cases i <;> simp [A00, A01, A11] <;> linarith
  -- h ≤ t ≤ s
  · refine .inr (.inr (.inr (.inl ⟨1 - s, s - t, t - h, h, by linarith, by linarith, by linarith, by linarith,
      by ring, fun i => ?_⟩)))
    fin_cases i <;> simp [A00, A10, A11] <;> linarith

/-- A convex combination of vertices lies in the convex hull. -/
theorem InS.mem_hull {S : Set (Fin 4 → ℝ)} {a b c d u : Fin 4 → ℝ} (h : InS a b c d u) (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hd : d ∈ S) : u ∈ convexHull ℝ S := by
  obtain ⟨p, q, r, s, hp, hq, hr, hs, h1, hu⟩ := h
  have hsum := (convex_convexHull ℝ S).sum_mem (t := (univ : Finset (Fin 4))) (w := ![p, q, r, s])
    (z := ![a, b, c, d]) (fun i _ => by fin_cases i <;> simp [hp, hq, hr, hs])
    (by simp [Fin.sum_univ_four]; linarith)
    (fun i _ => by fin_cases i <;> simp <;> apply subset_convexHull ℝ S <;> assumption)
  convert hsum using 1
  funext i
  simp [Fin.sum_univ_four, hu i]

/-- The bound that a leaf gives at the vector `u`. -/
structure Leaf.Kills (L : Leaf) (u : Fin 4 → ℝ) : Prop where
  om_le : ∀ i, |L.om i| ≤ 10
  form_le : formVal L.coef u ≤ 40 / 81 - 1 / 2000

/-- The simplex of a leaf with four given vertices. -/
theorem InS.kills {L : Leaf} {a b c d u : Fin 4 → ℝ} (h : InS a b c d u) (hL : L.check = true) {v0 v1 v2 v3 : V4}
    (hv : L.vs = [v0, v1, v2, v3]) (ha : a = fun i => (v0.get i : ℝ) / L.s) (hb : b = fun i => (v1.get i : ℝ) / L.s)
    (hc : c = fun i => (v2.get i : ℝ) / L.s) (hd : d = fun i => (v3.get i : ℝ) / L.s) :
    L.Kills u :=
  ⟨L.om_le hL, L.form_le hL
    (h.mem_hull ⟨v0, by simp [hv], ha⟩ ⟨v1, by simp [hv], hb⟩ ⟨v2, by simp [hv], hc⟩ ⟨v3, by simp [hv], hd⟩)⟩

/-- Closes the equations between the vertices. -/
macro "vert" : tactic =>
  `(tactic| (funext i; fin_cases i <;>
    simp [A00, A01, A10, A11, V4.get, L0_0, L0_1, L0_2, L0_3, L0_4, L0_5, L1_0, L1_1, L1_2, L1_3, L1_4, L1_5, L1_6,
      L1_7, L1_8] <;> norm_num))

/-- The range `0.49 ≤ a' ≤ 0.51`: for some leaf the form is at most `40 / 81 - 1 / 2000`. -/
theorem cover_low {u : Fin 4 → ℝ} (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 1) (hl : 49 / 100 ≤ u 0 + u 1)
    (hr : u 0 + u 1 ≤ 51 / 100) : ∃ L : Leaf, L.k = 650 ∧ L.Kills u := by
  rcases cover6 (by norm_num) (by norm_num) (by norm_num) hu hs hl hr with h | h | h | h | h | h
  · exact ⟨L0_0, rfl, h.kills L0_0_ok rfl (by vert) (by vert) (by vert) (by vert)⟩
  · exact ⟨L0_1, rfl, h.kills L0_1_ok rfl (by vert) (by vert) (by vert) (by vert)⟩
  · exact ⟨L0_2, rfl, h.kills L0_2_ok rfl (by vert) (by vert) (by vert) (by vert)⟩
  · exact ⟨L0_3, rfl, h.kills L0_3_ok rfl (by vert) (by vert) (by vert) (by vert)⟩
  · exact ⟨L0_4, rfl, h.kills L0_4_ok rfl (by vert) (by vert) (by vert) (by vert)⟩
  · exact ⟨L0_5, rfl, h.kills L0_5_ok rfl (by vert) (by vert) (by vert) (by vert)⟩

/-- The range `0.51 ≤ a' ≤ 0.52`. -/
theorem cover_high {u : Fin 4 → ℝ} (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 1) (hl : 51 / 100 ≤ u 0 + u 1)
    (hr : u 0 + u 1 ≤ 52 / 100) : ∃ L : Leaf, L.k = 860 ∧ L.Kills u := by
  rcases cover6 (by norm_num) (by norm_num) (by norm_num) hu hs hl hr with h | h | h | h | h | h
  · exact ⟨L1_0, rfl, h.kills L1_0_ok rfl (by vert) (by vert) (by vert) (by vert)⟩
  · rcases h.split13 with h | h
    · rcases h.split03 with h | h
      · exact ⟨L1_1, rfl, h.kills L1_1_ok rfl (by vert) (by vert) (by vert) (by vert)⟩
      · exact ⟨L1_2, rfl, h.kills L1_2_ok rfl (by vert) (by vert) (by vert) (by vert)⟩
    · exact ⟨L1_3, rfl, h.kills L1_3_ok rfl (by vert) (by vert) (by vert) (by vert)⟩
  · exact ⟨L1_4, rfl, h.kills L1_4_ok rfl (by vert) (by vert) (by vert) (by vert)⟩
  · exact ⟨L1_5, rfl, h.kills L1_5_ok rfl (by vert) (by vert) (by vert) (by vert)⟩
  · rcases h.split03 with h | h
    · exact ⟨L1_6, rfl, h.kills L1_6_ok rfl (by vert) (by vert) (by vert) (by vert)⟩
    · exact ⟨L1_7, rfl, h.kills L1_7_ok rfl (by vert) (by vert) (by vert) (by vert)⟩
  · exact ⟨L1_8, rfl, h.kills L1_8_ok rfl (by vert) (by vert) (by vert) (by vert)⟩

end Turan5.Small
