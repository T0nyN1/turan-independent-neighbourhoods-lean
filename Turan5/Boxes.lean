import Turan5.Boxes.Graph
import Turan5.Boxes.Spec

/-!
# Final boxes: Lemmas 3.13 and 3.15 of the paper for one box

`highSound` and `lowSound`: a supporting pair whose parameters lie in a final box contradicts the passed test.
-/

namespace Turan5

open Finset Checker Boxes

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V] {G : FiveGraph V} {μ : V → ℝ} {A I₀ I₁ : Finset V} {κ r : ℝ}

/-- The left witness lies in the convex hull of the list `leftV` for both ends. -/
theorem Boxes.left_mem {al ah km kp rl rh : ℕ} (hs : SuppPair G μ A κ r I₀ I₁) (h : Slopes km kp rl rh κ r)
    (hal : EndOK al) (hah : EndOK ah) (ha : (al : ℝ) / S ≤ wt μ A) (ha' : wt μ A ≤ (ah : ℝ) / S)
    (hrl : rl ≤ S - al) (hrl' : rl ≤ S - ah) (hrh : rh ≤ S - al) (hrh' : rh ≤ S - ah) :
    pt (wt μ A) (dOf μ A I₀) (yOf μ A I₀) ∈ convexHull ℝ (vecs KK
      (leftV al (lowY km rl (S - al)) (highY kp rh ah (S - al)) rl rh
        (leftV ah (lowY km rl (S - ah)) (highY kp rh ah (S - ah)) rl rh L.nil))) := by
  rw [hs.on₀]
  have hsub := fun l => (subset_leftV (a := al) (y0 := lowY km rl (S - al)) (y1 := highY kp rh ah (S - al))
    (rl := rl) (rh := rh) l)
  refine left_hull (convex_convexHull ℝ _) ha ha' h.r_ge h.r_le
    (between_heights h hal.le hah.le (hs.r_le.trans hs.left) hs.κ_le) hs.r_le hs.left
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> apply subset_convexHull
  · exact mem_leftV_r _ hal hrl
  · exact mem_leftV_r' _ hal hrh
  · exact mem_leftV_y _ hal (lowY_nat h.km_le hrl)
  · exact mem_leftV_y' _ hal (highY_nat ah h.kp_le hrh)
  · exact hsub _ (mem_leftV_r _ hah hrl')
  · exact hsub _ (mem_leftV_r' _ hah hrh')
  · exact hsub _ (mem_leftV_y _ hah (lowY_nat h.km_le hrl'))
  · exact hsub _ (mem_leftV_y' _ hah (highY_nat ah h.kp_le hrh'))

/-- Case (b): the left witness lies in the convex hull of the list `leftB` for both ends. -/
theorem Boxes.left_mem_b {al ah km kp rl rh : ℕ} (hs : SuppPair G μ A κ r I₀ I₁) (h : Slopes km kp rl rh κ r)
    (hal : EndOK al) (hah : EndOK ah) (ha : (al : ℝ) / S ≤ wt μ A) (ha' : wt μ A ≤ (ah : ℝ) / S)
    (hrl : rl ≤ S - al) (hrl' : rl ≤ S - ah) (hrh : rh ≤ S - al) (hrh' : rh ≤ S - ah)
    (h3 : 192 * al ≤ 6400 * (S - al)) (h3' : 192 * ah ≤ 6400 * (S - ah))
    (hr : r ≤ 3 / 100 * wt μ A) (hd : 3 / 100 * wt μ A ≤ dOf μ A I₀) :
    pt (wt μ A) (dOf μ A I₀) (yOf μ A I₀) ∈ convexHull ℝ (vecs KK
      (leftB al km kp rl rh (leftB ah km kp rl rh L.nil))) := by
  rw [hs.on₀]
  have hsub := fun l => subset_leftB (a := al) (km := km) (kp := kp) (rl := rl) (rh := rh) l
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := mem_leftB (leftB ah km kp rl rh L.nil) hal h.km_le h.kp_le hrl hrh h3
  obtain ⟨⟨q1, q2⟩, q3, q4⟩ := mem_leftB L.nil hah h.km_le h.kp_le hrl' hrh' h3'
  have b1 := between_dist (al := al) (ah := ah) (d₀ := Nat.mul 192 al) (d₁ := Nat.mul 192 ah) (a := wt μ A) h hr
    fun s hs => by rw [three_real, three_real, hs]; ring
  have b2 := between_dist (al := al) (ah := ah) (d₀ := Nat.mul 1600 (Nat.sub S al))
    (d₁ := Nat.mul 1600 (Nat.sub S ah)) (a := wt μ A) h (hs.r_le.trans hs.left)
    fun s hs => by rw [quarter_real hal.le, quarter_real hah.le, hs]; ring
  exact left_hull_b (convex_convexHull ℝ _) ha ha' b1 b2 hd hs.left
    (subset_convexHull ℝ _ p1) (subset_convexHull ℝ _ p2) (subset_convexHull ℝ _ p3) (subset_convexHull ℝ _ p4)
    (subset_convexHull ℝ _ (hsub _ q1)) (subset_convexHull ℝ _ (hsub _ q2)) (subset_convexHull ℝ _ (hsub _ q3))
    (subset_convexHull ℝ _ (hsub _ q4))

/-- Case (a): `I₀ = A`. -/
theorem Boxes.left_mem_a {al ah : ℕ} (hal : EndOK al) (hah : EndOK ah) (ha : (al : ℝ) / S ≤ wt μ A)
    (ha' : wt μ A ≤ (ah : ℝ) / S) :
    pt (wt μ A) (dOf μ A A) (yOf μ A A) ∈ convexHull ℝ (vecs KK (vec (up al) 0 0 (vec (up ah) 0 0 L.nil))) := by
  have e1 : dOf μ A A = 0 := by rw [dOf, Finset.sdiff_self]; exact Finset.sum_empty
  have e2 : yOf μ A A = 0 := by rw [yOf, Finset.sdiff_self]; exact Finset.sum_empty
  obtain ⟨s, h0, h1, e⟩ := exists_mix ha ha'
  have p := mem_vec (d := 0) (y := 0) (vec (up ah) 0 0 L.nil) hal.le (Nat.zero_le _) (Nat.zero_le _)
  have q := subset_vec (up al) 0 0 _ (mem_vec (d := 0) (y := 0) L.nil hah.le (Nat.zero_le _) (Nat.zero_le _))
  exact ends (convex_convexHull ℝ _) (subset_convexHull ℝ _ p) (subset_convexHull ℝ _ q) h0 h1 e
    (by rw [e1, Nat.cast_zero]; ring) (by rw [e2, Nat.cast_zero]; ring)

/-- `x ≤ m / S` for natural numbers. -/
theorem Boxes.nat_le_of_real {m n : ℕ} {x : ℝ} (h : (m : ℝ) / S ≤ x) (h' : x ≤ (n : ℝ) / S) : m ≤ n := by
  have := h.trans h'
  rw [div_le_div_iff_of_pos_right S_pos] at this
  exact_mod_cast this

/-- Lemma 3.15 for one final box. -/
theorem highSound (h1 : TwoProjections) (h2 : TestSound) (h3 : LeftWitness) : HighSound := by
  intro V _ _ G μ A I₀ I₁ κ r e f η st b d hc hη hA hs he hκ hd₁ hf0 hf1 hb hin hst hleaf hd
  obtain ⟨⟨ha0, ha1⟩, ⟨he0, he1⟩, ⟨hr0, hr1⟩, hfl, hfh⟩ := hin
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hb
  have hμ : ∀ v, 0 ≤ μ v := fun v => (hc.weight.pos v).le
  have hS := S_pos
  have hSr := S_real
  have hSn := S_eq
  have hr4 : r ≤ (1 - wt μ A) / 4 := hs.r_le.trans hs.left
  have h1κ : 0 ≤ 1 - κ := sub_nonneg.2 hs.κ_le
  have hr00 := hs.r_nonneg
  -- `a - e ≥ b`
  have hae : 1 - wt μ A ≤ wt μ A - e := by
    refine le_of_mul_le_mul_left ?_ hs.κ_pos
    linarith [mul_le_mul_of_nonneg_left (hr4.trans (by linarith : (1 - wt μ A) / 4 ≤ 1 - wt μ A)) h1κ]
  have a1 : wt μ A * S ≤ b.ah := (le_div_iff₀ hS).1 ha1
  have a0 : (b.al : ℝ) ≤ wt μ A * S := (div_le_iff₀ hS).1 ha0
  have e0 : (b.zl : ℝ) ≤ e * S := (div_le_iff₀ hS).1 he0
  have r0 : (b.rl : ℝ) ≤ r * S := (div_le_iff₀ hS).1 hr0
  have q1 := mul_le_mul_of_nonneg_right hae hS.le
  have q2 := mul_le_mul_of_nonneg_right hr4 hS.le
  have hah : EndOK b.ah := ⟨by omega, by omega⟩
  rcases leafH_spec hleaf with (h | h) | h
  · have : (2 * b.ah : ℝ) < S + b.zl := by exact_mod_cast h
    linarith
  · have : S < 4 * b.rl + b.al := by omega
    have : (S : ℝ) < 4 * b.rl + b.al := by exact_mod_cast this
    linarith
  obtain ⟨al, eh, rh, km, kp, h₂, h₃, l₀, eal, eeh, erh, ekm, ekp, eh2, eh3, hl, ht⟩ := h
  -- the improved ends
  have hal' : (al : ℝ) ≤ wt μ A * S := by
    rw [eal, Nat.cast_max]
    refine max_le a0 ((Nat.cast_div_le (α := ℝ)).trans ?_)
    push_cast
    linarith
  have hal : (al : ℝ) / S ≤ wt μ A := (div_le_iff₀ hS).2 hal'
  have halh : al ≤ b.ah := nat_le_of_real hal ha1
  have hal2 : b.al ≤ al := by rw [eal]; exact le_max_left _ _
  have hale : EndOK al := ⟨by omega, by omega⟩
  have hzl : b.zl + S ≤ 2 * b.ah := by
    have : (b.zl + S : ℝ) ≤ 2 * b.ah := by linarith
    exact_mod_cast this
  have hehn : eh + S ≤ 2 * b.ah := by rw [eeh]; have := min_le_right b.zh (2 * b.ah - S); omega
  have hrhn : rh ≤ b.rh := by rw [erh]; exact min_le_left _ _
  have heh : e ≤ (eh : ℝ) / S := by
    rw [eeh]
    refine le_min_real he1 ?_
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have hrh : r ≤ (rh : ℝ) / S := by
    rw [erh]
    refine le_min_real hr1 (le_trans ?_ (le_cdiv _ (by norm_num)))
    rw [Nat.cast_sub hale.le]; push_cast; linarith
  -- the slope
  have hrln : 4 * b.rl + al ≤ S := by
    have : (4 * b.rl + al : ℝ) ≤ S := by linarith
    exact_mod_cast this
  have hκ' : κ * (wt μ A - e - r) = 1 - wt μ A - 0 - r := by linarith
  have hsl : Slopes km kp b.rl rh κ r := slopes_high hs.κ_pos.le hs.κ_le hκ' hal ha1 he0 heh hr0 hrh hah.le
    (by omega) hzl hale.le (by omega) ekm ekp
  have hkmn := hsl.km_le
  have hkpn := hsl.kp_le
  have hkm := hsl.ge
  have hkp := hsl.le
  have hkm0 : (0 : ℝ) ≤ (km : ℝ) / KK := div_nonneg (Nat.cast_nonneg _) KK_pos.le
  have ph := prod_high km eh
  rw [← eh3] at ph
  have p2 := h2_high rh hkpn
  rw [← eh2] at p2
  have hb0 : 0 ≤ 1 - wt μ A := by rw [← wt_compl hc.weight.sum_one]; exact Boxes.wt_nonneg hμ _
  have hz : (((h₃ : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) / KK = (h₃ : ℝ) / KK := by rw [Nat.cast_zero, sub_zero]
  refine rows_contra h1 h2 hc hη hA hs.indep₀ hs.indep₁ ht hd ?_ ?_ ?_ ?_ ?_
  · intro I hI
    have := row_two hkp hsl.kp_real hrh (yOf_le_dOf hA hI) (hs.line I hI)
    exact this.trans (by linarith)
  · intro I hI
    have := row_three_high hkm0 hkm heh (yOf_le hμ hc.weight.sum_one A I) (hs.line I hI) hκ
    refine this.trans ?_
    change _ ≤ 1 - wt μ A + ((h₃ : ℝ) - ((0 : ℕ) : ℝ)) / KK
    rw [hz]; linarith
  · change 0 ≤ 1 - wt μ A + ((h₃ : ℝ) - ((0 : ℕ) : ℝ)) / KK
    rw [hz]
    exact add_nonneg hb0 (div_nonneg (Nat.cast_nonneg _) KK_pos.le)
  · -- the left witness
    rcases hl with hl | ⟨⟨c1, c2, c3, c4⟩, hst', hl⟩ | ⟨hrh0, hl⟩ <;> rw [hl]
    · exact left_mem hs hsl hale hah hal ha1 (by omega) (by omega) (by omega) (by omega)
    · have hrpos : 0 < r := by
        rcases hst' with h | h
        · exact hst h
        · exact lt_of_lt_of_le (div_pos (by exact_mod_cast h) hS) hr0
      have k1 : (64 : ℝ) / 100 ≤ wt μ A := by
        have : (10485760 : ℝ) ≤ al := by exact_mod_cast c1
        rw [hSr] at hal'; linarith
      have k2 : wt μ A ≤ 655 / 1000 := by
        have : (b.ah : ℝ) ≤ 10731520 := by exact_mod_cast c2
        rw [hSr] at a1; linarith
      have k3 : e ≤ 4 / 100 := by
        have : (eh : ℝ) ≤ 655360 := by exact_mod_cast c3
        rw [hSr, le_div_iff₀ (by norm_num)] at heh; linarith
      have k4 : r ≤ 5 / 1000 := by
        have : (rh : ℝ) ≤ 81920 := by exact_mod_cast c4
        rw [hSr, le_div_iff₀ (by norm_num)] at hrh; linarith
      have hd0 := h3 V G μ A I₀ I₁ κ r e η hc hη hA hs k1 k2 he k3 hκ hrpos k4
      exact left_mem_b hs hsl hale hah hal ha1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by linarith) hd0.le
    · have hr' : r = 0 := by
        rw [hrh0, Nat.cast_zero, zero_div] at hrh
        exact le_antisymm hrh hr00
      rw [hs.zero hr']
      exact left_mem_a hale hah hal ha1
  · -- the right witness
    have hpt : pt (wt μ A) (dOf μ A I₁) (yOf μ A I₁) =
        ptH (wt μ A) e f (κ * ((1 - wt μ A) / 4) + (1 - κ) * r) := by
      unfold ptH
      rw [hs.on₁, hd₁]
      congr 1
      linear_combination f * hκ
    rw [hpt]
    have hsub := fun l => subset_rightH (a := al) (y0 := lowY km b.rl (S - al)) (y1 := highY kp rh b.ah (S - al))
      (el := b.zl) (eh := eh) (fl := b.fl) (fh := b.fh) l
    refine right_hull_high (convex_convexHull ℝ _) hal ha1 he0 heh hfl hfh hf1
      (between_heights hsl hale.le hah.le hr4 hs.κ_le) ?_ ?_
    · intro y hy e he f hf
      exact subset_convexHull ℝ _ (mem_rightH _ hale (by omega) (by omega) (lowY_nat hkmn (by omega))
        (highY_nat _ hkpn (by omega)) (by omega) b8 y hy e he f hf)
    · intro y hy e he f hf
      exact subset_convexHull ℝ _ (hsub _ (mem_rightH _ hah (by omega) (by omega) (lowY_nat hkmn (by omega))
        (highY_nat _ hkpn (by omega)) (by omega) b8 y hy e he f hf))

/-- Lemma 3.13 for one final box. -/
theorem lowSound (h1 : TwoProjections) (h2 : TestSound) : LowSound := by
  intro V _ _ G μ A I₀ I₁ κ r ζ f η b d hc hη hA hs hζ hκ hd₁ hf0 hf1 hb hb' hin hleaf hd
  obtain ⟨⟨ha0, ha1⟩, ⟨hz0, hz1⟩, ⟨hr0, hr1⟩, hfl, hfh⟩ := hin
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hb
  have hμ : ∀ v, 0 ≤ μ v := fun v => (hc.weight.pos v).le
  have hS := S_pos
  have hSr := S_real
  have hSn := S_eq
  have hr4 : r ≤ (1 - wt μ A) / 4 := hs.r_le.trans hs.left
  have hζ1 := zeta_le hc hη hs hκ
  have hb0 : 0 ≤ 1 - wt μ A := by rw [← wt_compl hc.weight.sum_one]; exact Boxes.wt_nonneg hμ _
  have a0 : (b.al : ℝ) ≤ wt μ A * S := (div_le_iff₀ hS).1 ha0
  have z0 : (b.zl : ℝ) ≤ ζ * S := (div_le_iff₀ hS).1 hz0
  have r0 : (b.rl : ℝ) ≤ r * S := (div_le_iff₀ hS).1 hr0
  -- the error is smaller than one unit
  have q1 : ζ * S ≤ 41 / 81 * (S - wt μ A * S) + 1 := by
    have := mul_le_mul_of_nonneg_right hζ1 hS.le
    have e1 : (1 : ℝ) / 10 ^ 11 * S ≤ 1 := by rw [hSr]; norm_num
    linarith
  have q2 := mul_le_mul_of_nonneg_right hr4 hS.le
  have hah : EndOK b.ah := ⟨by omega, by omega⟩
  have hal : EndOK b.al := ⟨by omega, by omega⟩
  rcases leafL_spec hleaf with (h | h) | h
  · have : 41 * S + 81 < 81 * b.zl + 41 * b.al := by omega
    have : (41 * S + 81 : ℝ) < 81 * b.zl + 41 * b.al := by exact_mod_cast this
    linarith
  · have : S < 4 * b.rl + b.al := by omega
    have : (S : ℝ) < 4 * b.rl + b.al := by exact_mod_cast this
    linarith
  obtain ⟨rh, zh, km, kp, h₂, erh, ezh, ekm, ekp, eh2, ht⟩ := h
  -- the improved ends
  have hrhn : rh ≤ b.rh := by rw [erh]; exact min_le_left _ _
  have hzhn : zh ≤ b.zh := by rw [ezh]; exact min_le_left _ _
  have hrh : r ≤ (rh : ℝ) / S := by
    rw [erh]
    refine le_min_real hr1 (le_trans ?_ (le_cdiv _ (by norm_num)))
    rw [Nat.cast_sub hal.le]; push_cast; linarith
  have hzh : ζ ≤ (zh : ℝ) / S := by
    rw [ezh]
    refine le_min_real hz1 ?_
    have := le_cdiv (41 * (S - b.al)) (y := 81) (by norm_num)
    push_cast [Nat.cast_sub hal.le] at this ⊢; linarith
  -- the slope
  have hzr : 81 * b.zl + 41 * b.al ≤ 41 * S + 81 := by
    have : (81 * b.zl + 41 * b.al : ℝ) ≤ 41 * S + 81 := by linarith
    exact_mod_cast this
  have hrln : 4 * b.rl + b.al ≤ S := by
    have : (4 * b.rl + b.al : ℝ) ≤ S := by linarith
    exact_mod_cast this
  have hκ' : κ * (wt μ A - 0 - r) = 1 - wt μ A - ζ - r := by linarith
  have hsl : Slopes km kp b.rl rh κ r := slopes_low hs.κ_pos.le hs.κ_le hκ' ha0 ha1 hz0 hzh hr0 hrh hah.le (by omega)
    hah.half hal.le (by omega) (by omega) (by omega) ekm ekp
  have hkmn := hsl.km_le
  have hkpn := hsl.kp_le
  have hkm := hsl.ge
  have hkp := hsl.le
  have p2 := h2_high rh hkpn
  rw [← eh2] at p2
  have hz : (((0 : ℕ) : ℝ) - (up b.zl : ℝ)) / KK = -((b.zl : ℝ) / S) := by rw [Nat.cast_zero, zero_sub, neg_div, up_div]
  refine rows_contra h1 h2 hc hη hA hs.indep₀ hs.indep₁ ht hd ?_ ?_ ?_ ?_ ?_
  · intro I hI
    have := row_two hkp hsl.kp_real hrh (yOf_le_dOf hA hI) (hs.line I hI)
    exact this.trans (by linarith)
  · intro I hI
    have := row_three_low hkm hz0 (dOf_le hμ A I) (hs.line I hI) hκ
    refine this.trans ?_
    change _ ≤ 1 - wt μ A + (((0 : ℕ) : ℝ) - (up b.zl : ℝ)) / KK
    rw [hz]; linarith
  · change 0 ≤ 1 - wt μ A + (((0 : ℕ) : ℝ) - (up b.zl : ℝ)) / KK
    rw [hz]
    linarith [mul_nonneg hs.κ_pos.le (Boxes.wt_nonneg hμ A), mul_nonneg (sub_nonneg.2 hs.κ_le) hs.r_nonneg]
  · exact left_mem hs hsl hal hah ha0 ha1 (by omega) (by omega) (by omega) (by omega)
  · have hpt : pt (wt μ A) (dOf μ A I₁) (yOf μ A I₁) =
        ptL (wt μ A) ζ f (κ * ((1 - wt μ A) / 4) + (1 - κ) * r) := by
      unfold ptL
      rw [hs.on₁, hd₁]
      congr 1
      linear_combination f * hκ
    rw [hpt]
    have hsub := fun l => subset_rightL (a := b.al) (y0 := lowY km b.rl (S - b.al)) (y1 := highY kp rh b.ah (S - b.al))
      (zl := b.zl) (zh := zh) (fl := b.fl) (fh := b.fh) l
    have p := mem_rightL (a := b.al) (y0 := lowY km b.rl (S - b.al)) (y1 := highY kp rh b.ah (S - b.al)) (zl := b.zl)
      (zh := zh) (fl := b.fl) (fh := b.fh)
      (rightL b.ah (lowY km b.rl (S - b.ah)) (highY kp rh b.ah (S - b.ah)) b.zl zh b.fl b.fh L.nil)
      hal (by omega) (by omega) (lowY_nat hkmn (by omega)) (highY_nat _ hkpn (by omega)) (by omega) b8
    have q := mem_rightL (a := b.ah) (y0 := lowY km b.rl (S - b.ah)) (y1 := highY kp rh b.ah (S - b.ah)) (zl := b.zl)
      (zh := zh) (fl := b.fl) (fh := b.fh) L.nil
      hah (by omega) (by omega) (lowY_nat hkmn (by omega)) (highY_nat _ hkpn (by omega)) (by omega) b8
    exact right_hull_low (convex_convexHull ℝ _) ha0 ha1 hz0 hzh hfl hfh hf0 hf1
      (between_heights hsl hal.le hah.le hr4 hs.κ_le)
      (fun f hf => subset_convexHull ℝ _ (p f hf).1) (fun f hf => subset_convexHull ℝ _ (p f hf).2)
      (fun f hf => subset_convexHull ℝ _ (hsub _ (q f hf).1)) (fun f hf => subset_convexHull ℝ _ (hsub _ (q f hf).2))

end Turan5
