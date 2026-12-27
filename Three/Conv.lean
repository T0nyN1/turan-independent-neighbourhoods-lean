import Three.Conv.Nodes
import Three.Conv.Large
import Three.Conv.Hinge
import Three.Conv.Sharp

/-! # Theorem 2.1 and Theorems 1.1 and 1.2 from the step statements -/

namespace Three.Conv

open Finset

/-! ## Theorem 2.1 -/

/-- `φ(t) / t` is nondecreasing. -/
theorem adm_slope {φ : ℝ → ℝ} (h : Admissible φ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (h0 : 0 < t) (h1 : t ≤ 1) :
    φ s ≤ φ t / t * s := by
  have hq : s / t ≤ 1 := (div_le_one h0).2 hst
  have := h.convex.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1) (⟨h0.le, h1⟩ : t ∈ Set.Icc (0 : ℝ) 1)
    (sub_nonneg.2 hq) (div_nonneg hs h0.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, h.zero, div_mul_cancel₀ _ h0.ne'] at this
  exact this.trans (le_of_eq (by ring))

/-- `S_φ ≤ φ(t) / t * S_(0)` if no codegree weight exceeds `t`. -/
theorem S_le_hinge {V : Type} [Fintype V] [DecidableEq V] {G : ThreeGraph V} {x : V → ℝ} {φ : ℝ → ℝ} (h : Admissible φ)
    (hx : IsWeight x) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) (hw : ∀ i j, i ≠ j → G.w x i j ≤ t) : G.S x φ ≤ φ t / t * G.hinge x 0 := by
  have := S_comb (G := G) (x := x) (φ t / t) 0 (fun t => max (t - 0) 0) fun _ => 0
  simp only [zero_mul, add_zero] at this
  unfold ThreeGraph.hinge
  rw [← this]
  refine S_le hx.nonneg fun i j hij => ?_
  have hn := w_nonneg (G := G) hx.nonneg i j
  rw [sub_zero, max_eq_left hn]
  exact adm_slope h hn (hw i j hij) h0 h1

theorem distW_nonneg {V : Type} [Fintype V] [DecidableEq V] {G H : ThreeGraph V} {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ distW G H x := sum_nonneg fun _ _ => prod_nonneg fun i _ => hx i

/-- Theorem 2.1. -/
theorem weighted_of (hD : Density) (hT : Tight) (hS : Strict) : Weighted := by
  intro V _ _ G x φ a hG hx h hm
  obtain ⟨hw, u, v, huv, hA⟩ := id hm
  refine ⟨fun ha => ?_, fun ha ha' => ?_, fun ha => ?_⟩
  · -- part (a)
    have h1 := S_le_hinge h hx (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) fun i j hij => (hw i j hij).trans ha
    have h2 := h.convex.2 (⟨by norm_num, by norm_num⟩ : (1 / 3 : ℝ) ∈ Set.Icc 0 1) (⟨by norm_num, by norm_num⟩ : (2 / 3 : ℝ) ∈ Set.Icc 0 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num [smul_eq_mul] at h2
    have h3 : 0 ≤ φ (1 / 2) / (1 / 2) := div_nonneg (adm_nonneg h (by norm_num) (by norm_num)) (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left (hD V G x hG hx) h3
    unfold F
    norm_num at h1 h4 ⊢
    linarith
  · -- part (b)
    obtain ⟨h1, h2⟩ := hS V G x a hG hx hm ha ha'
    have e : (1 : ℝ) - 16 / 25 = 9 / 25 := by norm_num
    refine (nodes V G x (16 / 25) hx (by norm_num) (by norm_num) (fun i j hij => (hw i j hij).trans (by linarith)) ?_ ?_ φ h).1
    · rw [e]; linarith
    · rw [e]; exact h2.le
  · -- part (c)
    have ha1 : a ≤ 1 := hA ▸ w_le_one hx u v
    rcases le_total a (6883 / 10000) with h2 | h2
    · obtain ⟨h3, h4⟩ := hT V G x a hG hx hm ha h2
      have h5 := h4 u v huv hA
      have h6 := distW_nonneg (G := G) (H := odd (G.nbhd u v)) hx.nonneg
      exact (nodes V G x a hx (by linarith) (by linarith) hw (by linarith) h3 φ h).1
    · have hA' : ∑ i ∈ G.nbhd u v, x i = a := hA
      obtain ⟨h3, -⟩ := largeFirst_of hD V G x (G.nbhd u v) hG hx (hG u v huv) (by rw [hA']; linarith)
      rw [hA'] at h3
      rcases ha1.eq_or_lt with rfl | ha1
      · have h4 := S_le_hinge h hx zero_lt_one le_rfl hw
        have h5 : F φ 1 = 0 := by simp [F, h.zero]
        have h6 := mul_le_mul_of_nonneg_left h3 (adm_nonneg h zero_le_one le_rfl)
        rw [h5]
        norm_num at h4 h6
        linarith
      · have h4 : (13 + 2 * Real.sqrt 2) / 23 ≤ a := by
          have : Real.sqrt 2 ≤ 1.4154 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
          linarith
        exact (nodes V G x a hx (by linarith) ha1 hw h3 (hinge V G x a hG hx hm h4) φ h).1

/-! ## Uniform weights -/

section Uniform
variable {n : ℕ} (G : ThreeGraph (Fin n)) (φ : ℝ → ℝ)

theorem unif_isWeight (hn : 2 ≤ n) : IsWeight fun _ : Fin n => (1 : ℝ) / n := by
  refine ⟨fun _ => by positivity, ?_⟩
  have : (n : ℝ) ≠ 0 := by positivity
  simp [this]

theorem unif_w (i j : Fin n) : G.w (fun _ => (1 : ℝ) / n) i j = (G.codeg i j : ℝ) / n := by
  simp [ThreeGraph.w, ThreeGraph.codeg, div_eq_mul_inv]

theorem unif_sum (hn : 2 ≤ n) : G.sum φ = (n : ℝ) ^ 2 / 2 * G.S (fun _ => (1 : ℝ) / n) φ := by
  have h0 : (n : ℝ) ≠ 0 := by positivity
  unfold ThreeGraph.sum ThreeGraph.S
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs
  · ring
  · rw [unif_w, Fintype.card_fin]; field_simp

theorem exists_maxWeight (hn : 2 ≤ n) (x : Fin n → ℝ) : ∃ a, G.MaxWeight x a := by
  have hne : (univ : Finset (Fin n)).offDiag.Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [mem_offDiag]⟩
  obtain ⟨p, hp, h⟩ := exists_max_image _ (fun p : Fin n × Fin n => G.w x p.1 p.2) hne
  exact ⟨_, fun i j hij => h (i, j) (by simp [mem_offDiag, hij]), p.1, p.2, (mem_offDiag.1 hp).2.2, rfl⟩

end Uniform

/-- Theorem 1.1. -/
theorem convexBound_of (hW : Weighted) : ConvexBound := by
  intro φ h n hn G hG
  have hx := unif_isWeight hn
  obtain ⟨a, hm⟩ := exists_maxWeight G hn fun _ => (1 : ℝ) / n
  have ha1 : a ≤ 1 := by obtain ⟨-, u, v, -, rfl⟩ := hm; exact w_le_one hx u v
  obtain ⟨h1, h2, h3⟩ := hW (Fin n) G _ φ a hG hx h hm
  rw [unif_sum G φ hn]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total a (1 / 2) with h4 | h4
  · exact (h1 h4).trans (F_le_M h (by norm_num) (by norm_num))
  rcases le_total a (117 / 200) with h5 | h5
  · exact (h2 h4 h5).trans (F_le_M h (by norm_num) (by norm_num))
  · exact (h3 h5).trans (F_le_M h (by linarith) ha1)

/-- Theorem 1.2. -/
theorem fixedCodegree_of (hW : Weighted) : FixedCodegree := by
  intro φ h n hn G hG i j hij hmax ha
  have hx := unif_isWeight hn
  have hm : G.MaxWeight (fun _ => (1 : ℝ) / n) ((G.codeg i j : ℝ) / n) := by
    refine ⟨fun i' j' h' => ?_, i, j, hij, unif_w G i j⟩
    rw [unif_w]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hmax i' j' h') (by positivity)
  rw [unif_sum G φ hn]
  exact mul_le_mul_of_nonneg_left ((hW (Fin n) G _ φ _ hG hx h hm).2.2 (by norm_num at ha ⊢; linarith)) (by positivity)

end Three.Conv
