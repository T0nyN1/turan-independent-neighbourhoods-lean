import Three.Conv.Basic

/-!
# Lemma 2.4 and the estimate (2.2): two functions suffice

A convex nondecreasing function with `φ(0) = 0` agrees on a finite set with a nonnegative combination of the functions
`t ↦ max (t - c) 0`, `c ≥ 0` (`exists_cone`).  So only these functions have to be treated.
-/

namespace Three.Conv

open Finset

/-- Nonnegative combinations of the functions `t ↦ max (t - c) 0` with `c ≥ 0`. -/
inductive Cone : (ℝ → ℝ) → Prop
  | zero : Cone fun _ => 0
  | add (g : ℝ → ℝ) (c κ : ℝ) : Cone g → 0 ≤ c → 0 ≤ κ → Cone fun t => 1 * g t + κ * max (t - c) 0

theorem exists_cone {φ : ℝ → ℝ} (hφ : Admissible φ) (T : Finset ℝ) : (∀ t ∈ T, 0 < t ∧ t ≤ 1) →
    ∃ g, Cone g ∧ g 0 = 0 ∧ (∀ t ∈ T, g t = φ t) ∧ ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ (p = 0 ∨ p ∈ T) ∧ (∀ t ∈ T, t ≤ p) ∧ g p = φ p ∧
      (∃ α β : ℝ, ∀ t, p ≤ t → g t = α + β * t) ∧ ∀ t, p ≤ t → t ≤ 1 → g t ≤ φ t := by
  induction T using Finset.induction_on_max with
  | empty =>
    intro _
    refine ⟨_, Cone.zero, rfl, by simp, 0, le_rfl, zero_le_one, Or.inl rfl, by simp, hφ.zero.symm, ⟨0, 0, by simp⟩, ?_⟩
    exact fun t h0 h1 => adm_nonneg hφ h0 h1
  | insert m s hm ih =>
    intro hT
    obtain ⟨g, hg, g0, hgs, p, hp0, hp1, hp, hps, hgp, ⟨α, β, hl⟩, hle⟩ := ih fun t ht => hT t (mem_insert_of_mem ht)
    obtain ⟨hm0, hm1⟩ := hT m (mem_insert_self _ _)
    have hpm : p < m := by
      rcases hp with rfl | hp
      · exact hm0
      · exact hm p hp
    have hd : 0 < m - p := sub_pos.2 hpm
    have hgm := hle m hpm.le hm1
    set κ := (φ m - g m) / (m - p) with hκ
    have hκ0 : 0 ≤ κ := div_nonneg (by linarith) hd.le
    have hκm : κ * (m - p) = φ m - g m := div_mul_cancel₀ _ hd.ne'
    have hval : ∀ t, p ≤ t → 1 * g t + κ * max (t - p) 0 = (α - κ * p) + (β + κ) * t := fun t ht => by
      rw [max_eq_left (by linarith), hl t ht]; ring
    have hvs : ∀ t, t ≤ p → 1 * g t + κ * max (t - p) 0 = g t := fun t ht => by
      rw [max_eq_right (by linarith)]; ring
    have hvm : 1 * g m + κ * max (m - p) 0 = φ m := by
      rw [max_eq_left hd.le]; linarith
    refine ⟨_, Cone.add g p κ hg hp0 hκ0, (hvs 0 hp0).trans g0, ?_, m, hm0.le, hm1, Or.inr (mem_insert_self _ _), ?_, hvm,
      ⟨_, _, fun t ht => hval t (hpm.le.trans ht)⟩, ?_⟩
    · intro t ht
      rcases mem_insert.1 ht with rfl | ht
      · exact hvm
      · exact (hvs t (hps t ht)).trans (hgs t ht)
    · intro t ht
      rcases mem_insert.1 ht with rfl | ht
      · exact le_rfl
      · exact (hm t ht).le
    · intro t ht ht1
      rcases ht.eq_or_lt with rfl | ht
      · exact hvm.le
      · have h1 := hφ.convex.slope_mono_adjacent (⟨hp0, hp1⟩ : p ∈ Set.Icc (0 : ℝ) 1) ⟨hm0.le.trans ht.le, ht1⟩ hpm ht
        rw [div_le_div_iff₀ hd (sub_pos.2 ht)] at h1
        have h2 := hval t (hpm.le.trans ht.le)
        have h3 := hval m hpm.le
        have h4 := hval p le_rfl
        rw [hvm] at h3
        rw [hvs p le_rfl, hgp] at h4
        change 1 * g t + κ * max (t - p) 0 ≤ φ t
        rw [h2]
        refine le_of_mul_le_mul_right ?_ hd
        nlinarith

/-- The estimate for one function `t ↦ max (t - c) 0`. -/
theorem hinge_bound {V : Type} [Fintype V] [DecidableEq V] {G : ThreeGraph V} {x : V → ℝ} {a : ℝ} (hx : IsWeight x)
    (ha : 1 / 2 ≤ a) (ha1 : a < 1) (hw : ∀ i j, i ≠ j → G.w x i j ≤ a)
    (hb : G.hinge x (1 - a) ≤ 2 * a * (1 - a) * (a - (1 - a))) {c : ℝ} (hc : 0 ≤ c) :
    max (1 - a - c) 0 / (1 - a) * (3 * a ^ 2 * (1 - a) - G.hinge x 0) ≤ F (fun t => max (t - c) 0) a - G.hinge x c := by
  have hb0 : 0 < 1 - a := by linarith
  unfold F
  beta_reduce
  rcases le_total c (1 - a) with hcb | hcb
  · have h1 : G.hinge x c ≤ (1 - c / (1 - a)) * G.hinge x 0 + c / (1 - a) * G.hinge x (1 - a) := by
      unfold ThreeGraph.hinge
      rw [← S_comb]
      refine S_le hx.nonneg fun i j _ => ?_
      have ht := w_nonneg (G := G) hx.nonneg i j
      set t := G.w x i j
      have hq : 0 ≤ c / (1 - a) := div_nonneg hc hb0.le
      have hq1 : c / (1 - a) ≤ 1 := (div_le_one hb0).2 hcb
      have hqc : c / (1 - a) * (1 - a) = c := div_mul_cancel₀ _ hb0.ne'
      set q := c / (1 - a)
      rw [sub_zero, max_eq_left ht]
      refine max_le ?_ (add_nonneg (mul_nonneg (by linarith) ht) (mul_nonneg hq (le_max_right _ _)))
      have := mul_le_mul_of_nonneg_left (le_max_left (t - (1 - a)) 0) hq
      nlinarith
    have hq : 0 ≤ c / (1 - a) := div_nonneg hc hb0.le
    have h2 : (1 - a - c) / (1 - a) = 1 - c / (1 - a) := by field_simp
    have hqc : c / (1 - a) * (1 - a) = c := div_mul_cancel₀ _ hb0.ne'
    rw [max_eq_left (by linarith), max_eq_left (by linarith), h2]
    have h3 := mul_le_mul_of_nonneg_left hb hq
    have h4 : a ^ 2 * (1 - a - c) + 2 * a * (1 - a) * (a - c)
        = (1 - c / (1 - a)) * (3 * a ^ 2 * (1 - a)) + c / (1 - a) * (2 * a * (1 - a) * (a - (1 - a))) := by
      field_simp; ring
    rw [h4]
    linarith
  · rw [max_eq_right (by linarith), zero_div, zero_mul, mul_zero, zero_add, sub_nonneg]
    rcases le_or_gt a c with hac | hac
    · rw [max_eq_right (by linarith), mul_zero]
      refine le_of_le_of_eq (S_le (ψ := fun _ => 0) hx.nonneg fun i j hij => ?_) S_zero
      exact max_le (by linarith [hw i j hij]) le_rfl
    · have hd : 0 < a - (1 - a) := by linarith
      have h1 : G.hinge x c ≤ (a - c) / (a - (1 - a)) * G.hinge x (1 - a) + 0 * G.hinge x 0 := by
        unfold ThreeGraph.hinge
        rw [← S_comb]
        refine S_le hx.nonneg fun i j hij => ?_
        have ht := hw i j hij
        set t := G.w x i j
        have hq : 0 ≤ (a - c) / (a - (1 - a)) := div_nonneg (by linarith) hd.le
        have hqc : (a - c) / (a - (1 - a)) * (a - (1 - a)) = a - c := div_mul_cancel₀ _ hd.ne'
        have hq1 : (a - c) / (a - (1 - a)) ≤ 1 := (div_le_one hd).2 (by linarith)
        set q := (a - c) / (a - (1 - a))
        rw [zero_mul, add_zero]
        refine max_le ?_ (mul_nonneg hq (le_max_right _ _))
        have := mul_le_mul_of_nonneg_left (le_max_left (t - (1 - a)) 0) hq
        nlinarith [mul_nonneg (sub_nonneg.2 hq1) (sub_nonneg.2 ht)]
      have hq : 0 ≤ (a - c) / (a - (1 - a)) := div_nonneg (by linarith) hd.le
      have h2 := mul_le_mul_of_nonneg_left hb hq
      have h3 : (a - c) / (a - (1 - a)) * (2 * a * (1 - a) * (a - (1 - a))) = 2 * a * (1 - a) * (a - c) := by
        have := hd.ne'; field_simp
      rw [max_eq_left (by linarith)]
      linarith

/-- The estimate (2.2) for the combinations. -/
theorem cone_bound {V : Type} [Fintype V] [DecidableEq V] {G : ThreeGraph V} {x : V → ℝ} {a : ℝ} (hx : IsWeight x)
    (ha : 1 / 2 ≤ a) (ha1 : a < 1) (hw : ∀ i j, i ≠ j → G.w x i j ≤ a)
    (hb : G.hinge x (1 - a) ≤ 2 * a * (1 - a) * (a - (1 - a))) {g : ℝ → ℝ} (hg : Cone g) :
    g (1 - a) / (1 - a) * (3 * a ^ 2 * (1 - a) - G.hinge x 0) ≤ F g a - G.S x g := by
  induction hg with
  | zero => simp [F, S_zero]
  | add g c κ _ hc hκ ih =>
    have h1 := mul_le_mul_of_nonneg_left (hinge_bound hx ha ha1 hw hb hc) hκ
    rw [S_comb]
    have h2 : F (fun t => 1 * g t + κ * max (t - c) 0) a = F g a + κ * F (fun t => max (t - c) 0) a := by unfold F; ring
    rw [h2]
    change (1 * g (1 - a) + κ * max (1 - a - c) 0) / (1 - a) * _ ≤ _ - (1 * G.S x g + κ * G.hinge x c)
    have h3 : (1 * g (1 - a) + κ * max (1 - a - c) 0) / (1 - a) = g (1 - a) / (1 - a) + κ * (max (1 - a - c) 0 / (1 - a)) := by ring
    rw [h3]
    linarith

/-- Lemma 2.4 with the estimate (2.2). -/
theorem nodes : Nodes := by
  intro V _ _ G x a hx ha ha1 hw h0 hb φ hφ
  have hb0 : 0 < 1 - a := by linarith
  have key : φ (1 - a) / (1 - a) * (3 * a ^ 2 * (1 - a) - G.hinge x 0) ≤ F φ a - G.S x φ := by
    let T : Finset ℝ := (insert a (insert (1 - a) (univ.image fun p : V × V => G.w x p.1 p.2))).filter fun t => 0 < t
    have hT : ∀ t ∈ T, 0 < t ∧ t ≤ 1 := by
      intro t ht
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      refine ⟨h2, ?_⟩
      simp only [mem_insert, mem_image, mem_univ, true_and] at h1
      rcases h1 with rfl | rfl | ⟨p, rfl⟩
      · exact ha1.le
      · linarith
      · exact w_le_one hx _ _
    obtain ⟨g, hg, g0, hgT, -⟩ := exists_cone hφ T hT
    have h1 : g a = φ a := hgT a (mem_filter.2 ⟨by simp, by linarith⟩)
    have h2 : g (1 - a) = φ (1 - a) := hgT _ (mem_filter.2 ⟨by simp, hb0⟩)
    have h3 : G.S x g = G.S x φ := by
      refine S_congr fun i j _ => ?_
      rcases (w_nonneg (G := G) hx.nonneg i j).eq_or_lt with h | h
      · rw [← h, g0, hφ.zero]
      · exact hgT _ (mem_filter.2 ⟨mem_insert_of_mem (mem_insert_of_mem (mem_image.2 ⟨(i, j), mem_univ _, rfl⟩)), h⟩)
    have h4 := cone_bound hx ha ha1 hw hb hg
    have h5 : F g a = F φ a := by unfold F; rw [h1, h2]
    rwa [h2, h3, h5] at h4
  refine ⟨?_, key⟩
  have := mul_nonneg (div_nonneg (adm_nonneg hφ hb0.le (by linarith)) hb0.le) (sub_nonneg.2 h0)
  linarith

end Three.Conv
