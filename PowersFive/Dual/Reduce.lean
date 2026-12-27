import PowersFive.Dual.Defs
import PowersFive.Glue.Core

/-!
# Reductions of the certificate conditions: majorants of the powers, chords, multipliers for the maxima, targets
-/

namespace PowersFive.Dual

open Finset Powers

/-! ## Targets -/

theorem unitOk : UnitOk := by
  intro p a hp hp6 ha
  have h1 : (1 / 2 : ℝ) ^ (5 : ℝ) = 1 / 32 := by rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  rw [← h1]
  exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)).trans (Real.rpow_le_rpow (by norm_num) ha (by linarith))

theorem targetS : TargetS := by
  intro p a t hp h0 h1 h
  have h2 := F_le_lam (k := 5) (by linarith : 0 < p) (show a ∈ Set.Icc (0 : ℝ) 1 from ⟨h0, h1⟩)
  have h3 := F_five hp a
  linarith

theorem targetE : TargetE := by
  intro p a r hp h0 h1 h
  refine targetS p a _ hp h0.le h1 ?_
  have hb : 0 ≤ 1 - a := by linarith
  rw [rpow_eq_mul hp h0.le, rpow_eq_mul hp hb]
  have h2 : 0 ≤ (a ^ 4 + 6 * a ^ 2 * (1 - a) ^ 2) * (1 - a) := by positivity
  have h3 := mul_le_mul_of_nonneg_left h h2
  unfold Ftar
  linarith

/-! ## A majorant -/

theorem coef_nonneg {N : ℕ} {D : Mult N} (h : 0 ≤ D.wJ) (h' : ∀ i, 0 ≤ D.mu i) (τ : Fin 4 → ℕ) : 0 ≤ D.coef τ :=
  add_nonneg h (sum_nonneg fun i _ => mul_nonneg (h' i) (Nat.cast_nonneg _))

theorem validOfMajorant : ValidOfMajorant := by
  intro N D p a kap X Z γ H φ hp ha hφ hwJ hmu hnu hom hedge hmax
  refine ⟨hnu, hom, hedge, fun τ hτ c hc => le_trans ?_ (hmax τ hτ c hc)⟩
  have hg : 0 < a ^ (p - 1) := Real.rpow_pos_of_pos ha _
  have hs0 : 0 ≤ ∑ i, c i := sum_nonneg fun i _ => hc.nonneg i
  have h1 : (∑ i, c i) ^ p / a ^ (p - 1) ≤ φ (∑ i, c i) := by rw [div_le_iff₀ hg, mul_comm]; exact hφ _ hs0 hc.sum
  have h2 : (∑ i, c i) ^ (p - 1) / a ^ (p - 1) ≤ 1 := by
    rw [div_le_one hg]; exact Real.rpow_le_rpow hs0 hc.sum (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h1 (coef_nonneg hwJ hmu τ)
  have hm : 0 ≤ ∑ i, D.mu i * c i := sum_nonneg fun i _ => mul_nonneg (hmu i) (hc.nonneg i)
  have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ p * ∑ i, D.mu i * c i from mul_nonneg (by linarith) hm)
  unfold Mult.val Mult.valφ
  have h5 : (D.coef τ * (∑ i, c i) ^ p + p * (∑ i, c i) ^ (p - 1) * ∑ i, D.mu i * c i) / a ^ (p - 1) =
      D.coef τ * ((∑ i, c i) ^ p / a ^ (p - 1)) + (∑ i, c i) ^ (p - 1) / a ^ (p - 1) * (p * ∑ i, D.mu i * c i) := by ring
  rw [h5]
  linarith

/-! ## Lines above the powers -/

/-- A line that lies above `s ^ p / g` at the end points of an interval lies above it on the interval. -/
theorem line_ok {g p lo hi al be s : ℝ} (hp : 1 ≤ p) (h0 : 0 ≤ lo) (h1 : lo ^ p ≤ g * (al * lo + be)) (h2 : hi ^ p ≤ g * (al * hi + be))
    (hs1 : lo ≤ s) (hs2 : s ≤ hi) : s ^ p ≤ g * (al * s + be) := by
  rcases (hs1.trans hs2).eq_or_lt with h | h
  · have : s = lo := le_antisymm (by rw [h]; exact hs2) hs1
    rw [this]; exact h1
  have hd : 0 < hi - lo := by linarith
  have hc := (convexOn_rpow hp).2 (Set.mem_Ici.2 h0) (Set.mem_Ici.2 (h0.trans h.le)) (show 0 ≤ (hi - s) / (hi - lo) from div_nonneg (by linarith) hd.le)
    (show 0 ≤ (s - lo) / (hi - lo) from div_nonneg (by linarith) hd.le) (by rw [← add_div, div_eq_one_iff_eq hd.ne']; ring)
  simp only [smul_eq_mul] at hc
  have e : (hi - s) / (hi - lo) * lo + (s - lo) / (hi - lo) * hi = s := by field_simp; ring
  rw [e] at hc
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (hi - s) / (hi - lo) from div_nonneg (by linarith) hd.le)
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (s - lo) / (hi - lo) from div_nonneg (by linarith) hd.le)
  refine hc.trans ((add_le_add h3 h4).trans (le_of_eq ?_))
  field_simp
  ring

/-- The bound for `s ^ (p - 1)` on an interval from its right end point. -/
theorem rh_ok {g p hi rh s : ℝ} (hp : 1 ≤ p) (h : hi ^ (p - 1) ≤ g * rh) (hs0 : 0 ≤ s) (hs : s ≤ hi) : s ^ (p - 1) ≤ g * rh :=
  (Real.rpow_le_rpow hs0 hs (by linarith)).trans h

/-- The conditions for a piece at its end points. -/
structure PieceOk (g p : ℝ) (l : Piece) : Prop where
  lo_nonneg : 0 ≤ l.lo
  le : l.lo ≤ l.hi
  left : l.lo ^ p ≤ g * (l.al * l.lo + l.be)
  right : l.hi ^ p ≤ g * (l.al * l.hi + l.be)
  slope : l.hi ^ (p - 1) ≤ g * l.rh

/-- Pieces that follow one another (gaps are not allowed, overlaps are) from `0` to `a` or beyond `a`, with the conditions at the end points. -/
theorem covers_of_pieces {g p a : ℝ} (hp : 1 ≤ p) {l : Piece} {L : List Piece} (h0 : l.lo ≤ 0) (hch : List.IsChain (fun l l' => l'.lo ≤ l.hi) (l :: L))
    (hlast : a ≤ ((l :: L).getLast (List.cons_ne_nil l L)).hi) (hok : ∀ l' ∈ l :: L, PieceOk g p l') : Covers g p a (l :: L) := by
  intro s hs0 hsa
  have hl : l.lo ≤ s := h0.trans hs0
  clear h0
  induction L generalizing l with
  | nil =>
    have h := hok l List.mem_cons_self
    have hs : s ≤ l.hi := hsa.trans hlast
    exact ⟨l, List.mem_cons_self, hl, hs, line_ok hp h.lo_nonneg h.left h.right hl hs, rh_ok hp h.slope hs0 hs⟩
  | cons l' L ih =>
    rw [List.isChain_cons_cons] at hch
    rcases le_total s l.hi with hs | hs
    · have h := hok l List.mem_cons_self
      exact ⟨l, List.mem_cons_self, hl, hs, line_ok hp h.lo_nonneg h.left h.right hl hs, rh_ok hp h.slope hs0 hs⟩
    · obtain ⟨q, hq, h⟩ := ih hch.2 (by rwa [List.getLast_cons_cons] at hlast) (fun q hq => hok q (List.mem_cons_of_mem _ hq)) (hch.1.trans hs)
      exact ⟨q, List.mem_cons_of_mem _ hq, h⟩

/-! ## Chords -/

theorem chord_ok {g p x v y w s : ℝ} (hg : 0 < g) (hp : 1 ≤ p) (hx : 0 ≤ x) (hxy : x < y) (hv : x ^ p ≤ g * (x * v)) (hw : y ^ (p - 1) ≤ g * w)
    (h1 : x ≤ s) (h2 : s ≤ y) : s ^ p ≤ g * ((chord x v y w).al * s + (chord x v y w).be) ∧ s ^ (p - 1) ≤ g * (chord x v y w).rh := by
  have hy : 0 ≤ y := by linarith
  have hd : 0 < y - x := by linarith
  refine ⟨?_, (Real.rpow_le_rpow (by linarith) h2 (by linarith)).trans hw⟩
  have hw' : y ^ p ≤ g * (y * w) := by
    rw [rpow_eq_mul hp hy]
    refine (mul_le_mul_of_nonneg_right hw hy).trans (le_of_eq ?_); ring
  refine line_ok hp hx (hv.trans (le_of_eq ?_)) (hw'.trans (le_of_eq ?_)) h1 h2
  · unfold chord; ring
  · unfold chord; field_simp; ring

theorem chords_cover {g p a v : ℝ} (hg : 0 < g) (hp : 1 ≤ p) : ∀ (L : List (ℝ × ℝ)) (q : ℝ × ℝ), 0 ≤ q.1 → q.1 ^ p ≤ g * (q.1 * q.2) →
    L.getLast? = some (a, v) → List.IsChain (fun q r => q.1 < r.1) (q :: L) → (∀ r ∈ L, r.1 ^ (p - 1) ≤ g * r.2) → ∀ s : ℝ, q.1 ≤ s → s ≤ a →
      ∃ l ∈ chords (q :: L), l.lo ≤ s ∧ s ≤ l.hi ∧ s ^ p ≤ g * (l.al * s + l.be) ∧ s ^ (p - 1) ≤ g * l.rh := by
  intro L
  induction L with
  | nil => intro q _ _ h; simp at h
  | cons r L ih =>
    intro q hq0 hq hlast hch hr s hs1 hs2
    rw [List.isChain_cons_cons] at hch
    obtain ⟨hqr, hch'⟩ := hch
    have hrr := hr r List.mem_cons_self
    rcases le_total s r.1 with hsr | hsr
    · exact ⟨_, List.mem_cons_self, hs1, hsr, chord_ok hg hp hq0 hqr hq hrr hs1 hsr⟩
    · cases L with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        have : s = r.1 := le_antisymm (by rw [hlast]; exact hs2) hsr
        exact ⟨_, List.mem_cons_self, hs1, this.le, chord_ok hg hp hq0 hqr hq hrr hs1 this.le⟩
      | cons r' L =>
        have hr0 : 0 ≤ r.1 := by linarith
        obtain ⟨l, hl, h⟩ := ih r hr0 (by
          rw [rpow_eq_mul hp hr0]
          refine (mul_le_mul_of_nonneg_right hrr hr0).trans (le_of_eq ?_); ring) (by rw [← hlast, List.getLast?_cons_cons]) hch'
          (fun q hq => hr q (List.mem_cons_of_mem _ hq)) s hsr hs2
        exact ⟨l, List.mem_cons_of_mem _ hl, h⟩

theorem chordsCover : ChordsCover := by
  intro g p a v L hg hp _ hlast hch hL s hs0 hsa
  exact chords_cover hg hp L (0, 0) le_rfl (by simp [Real.zero_rpow (show p ≠ 0 by linarith)]) hlast hch hL s hs0 hsa

/-! ## Multipliers for the maxima -/

theorem half_planes (w : ℝ × ℝ → ℝ) (c : Fin 4 → ℝ) : ∀ H : List (ℝ × ℝ), (∀ h ∈ H, 0 ≤ w h) → (∀ h ∈ H, h.1 * (c 0 + c 1) + c 2 + c 3 ≤ h.2) →
    ∑ i, (H.map fun h => w h * side h.1 i).sum * c i ≤ (H.map fun h => w h * h.2).sum := by
  intro H
  induction H with
  | nil => intro _ _; simp
  | cons q H ih =>
    intro h1 h2
    have h3 := ih (fun h hh => h1 h (List.mem_cons_of_mem _ hh)) fun h hh => h2 h (List.mem_cons_of_mem _ hh)
    have h4 := mul_le_mul_of_nonneg_left (h2 q List.mem_cons_self) (h1 q List.mem_cons_self)
    have h5 : ∑ i, w q * side q.1 i * c i = w q * (q.1 * (c 0 + c 1) + c 2 + c 3) := by
      rw [Fin.sum_univ_four]
      simp [side]
      ring
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib]
    rw [h5]
    linarith

theorem validOfDom : ValidOfDom := by
  intro N D g p a kap X Z γ H L hg hp hcov hwJ hmu hnu hom hedge hdom
  refine ⟨hnu, hom, hedge, fun τ hτ c hc => ?_⟩
  have hs0 : 0 ≤ ∑ i, c i := sum_nonneg fun i _ => hc.nonneg i
  obtain ⟨l, hl, hlo, hhi, h1, h2⟩ := hcov _ hs0 hc.sum
  obtain ⟨x, x', y, w, z, hx, hx', hy, hw, hz, hslope, hM⟩ := hdom τ hτ l hl
  refine le_trans ?_ hM
  -- the powers
  have hm : 0 ≤ ∑ i, D.mu i * c i := sum_nonneg fun i _ => mul_nonneg (hmu i) (hc.nonneg i)
  have h3 : (D.coef τ * (∑ i, c i) ^ p + p * (∑ i, c i) ^ (p - 1) * ∑ i, D.mu i * c i) / g ≤
      D.coef τ * (l.al * (∑ i, c i) + l.be) + p * l.rh * ∑ i, D.mu i * c i := by
    rw [div_le_iff₀ hg]
    have h4 := mul_le_mul_of_nonneg_left h1 (coef_nonneg hwJ hmu τ)
    have h5 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ p * ∑ i, D.mu i * c i from mul_nonneg (by linarith) hm)
    linarith
  -- one coordinate
  have h6 : ∀ i, slope D p γ l τ i * c i ≤ (x - x' + y * side kap i + (H.map fun h => w h * side h.1 i).sum + z i) * c i := by
    intro i
    by_cases hf : free τ i
    · exact mul_le_mul_of_nonneg_right (hslope i hf) (hc.nonneg i)
    · have h0 : c i = 0 := by
        unfold free at hf
        rw [not_and_or, not_not, not_not] at hf
        rcases hf with ⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩
        · exact (hc.inA h).1
        · exact (hc.inA h).2
        · exact (hc.inN h).1
        · exact (hc.inN h).2
      rw [h0]; simp
  have h7 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 4))) => h6 i
  have h8 : ∑ i, slope D p γ l τ i * c i = D.coef τ * (l.al * ∑ i, c i) + p * l.rh * (∑ i, D.mu i * c i) + ∑ i, D.lin τ i * c i -
      (if inA τ then γ * (c 2 + c 3) else 0) := by
    unfold slope
    simp only [Fin.sum_univ_four]
    by_cases hA : inA τ
    · simp [hA]; ring
    · simp [hA]; ring
  have h9 : ∑ i, (x - x' + y * side kap i + (H.map fun h => w h * side h.1 i).sum + z i) * c i =
      (x - x') * (∑ i, c i) + y * (kap * (c 0 + c 1) + c 2 + c 3) + ∑ i, (H.map fun h => w h * side h.1 i).sum * c i + ∑ i, z i * c i := by
    have h10 : ∑ i, y * side kap i * c i = y * (kap * (c 0 + c 1) + c 2 + c 3) := by
      rw [Fin.sum_univ_four]; simp [side]; ring
    rw [← h10, mul_sum]
    simp only [add_mul, sum_add_distrib]
  rw [h8, h9] at h7
  have h11 := half_planes w c H hw hc.extra
  have h12 := mul_le_mul_of_nonneg_left hc.sel hy
  have h13 := mul_le_mul_of_nonneg_left hhi hx
  have h14 := mul_le_mul_of_nonneg_left hlo hx'
  have h15 : ∑ i, z i * c i ≤ ∑ i, z i * atoms a X Z i := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc.le i) (hz i)
  have h16 : gain γ a τ c = (if inA τ then γ * (1 - a) else 0) - (if inA τ then γ * (c 2 + c 3) else 0) := by
    unfold gain
    split_ifs <;> ring
  unfold Mult.val
  rw [h16]
  linarith

end PowersFive.Dual
