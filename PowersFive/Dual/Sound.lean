import PowersFive.Dual.Select

/-!
# Soundness of the certificates

* `dual_point`: inequality (D) for one selected 4-set.
* `sound : Sound`, `special : Special`.
-/

namespace PowersFive.Dual

open Finset Powers

variable {n : ℕ} {G : KGraph 5 (Fin n)} {A : Finset (Fin n)}

theorem inA_cnt {N : Finset (Fin n)} {t : Fin 4 → Fin n} : inA (cnt fun j => atom A N (t j)) ↔ ∀ j, t j ∈ A := by
  unfold inA
  rw [cnt_eq_zero, cnt_eq_zero]
  constructor
  · rintro ⟨h2, h3⟩ j
    by_contra hc
    by_cases hv : t j ∈ N
    · exact h2 j (atom_two.2 ⟨hc, hv⟩)
    · exact h3 j (atom_three.2 ⟨hc, hv⟩)
  · intro h
    exact ⟨fun j hj => (atom_two.1 hj).1 (h j), fun j hj => (atom_three.1 hj).1 (h j)⟩

/-- The gain from the missing edges. -/
theorem sum_gain (hn : 1 ≤ n) (N : Finset (Fin n)) {γ : ℝ} (hγ : 0 ≤ γ) :
    γ * (24 * (missing G A / n)) ≤ ∑ t : Fin 4 → Fin n, gain γ (ratio A) (cnt fun j => atom A N (t j)) (part G (atom A N) t) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : γ * (24 * (missing G A / n)) = ∑ t : Fin 4 → Fin n, (if Function.Injective t then
      (if univ.image t ⊆ A then γ * ((((univ \ A).card : ℝ) - (G.nbhd (univ.image t)).card) / n) else 0) else 0) := by
    rw [sum_inj fun T => if T ⊆ A then γ * ((((univ \ A).card : ℝ) - (G.nbhd T).card) / n) else 0, ← sum_filter]
    have h2 : ((univ : Finset (Fin n)).powersetCard 4).filter (fun T => T ⊆ A) = A.powersetCard 4 := by
      ext T; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]; tauto
    rw [h2, ← mul_sum, ← sum_div]
    unfold missing
    ring
  rw [h1]
  refine sum_le_sum fun t _ => ?_
  have hy := (part_A (G := G) (A := A) N t).2
  have h3 := yy_le (G := G) (A := A) hn (univ.image t)
  unfold gain
  by_cases hA : ∀ j, t j ∈ A
  · have hs : univ.image t ⊆ A := by
      intro u hu
      obtain ⟨j, -, rfl⟩ := mem_image.1 hu
      exact hA j
    rw [ite_eq_left (inA_cnt.2 hA), ite_eq_left hs, sub_sub, hy]
    have h4 : 0 ≤ γ * (1 - ratio A - yy G A (univ.image t)) := mul_nonneg hγ (by linarith)
    split_ifs
    · refine mul_le_mul_of_nonneg_left ?_ hγ
      rw [sub_div, compl_div hn, ← xx_add_yy (A := A)]
      have := xx_nonneg (G := G) (A := A) (univ.image t)
      linarith
    · exact h4
  · have hs : ¬ univ.image t ⊆ A := fun hs => hA fun j => hs (mem_image_of_mem t (mem_univ j))
    rw [ite_eq_right (inA_cnt.not.2 hA), ite_eq_right hs]
    simp

/-- Inequality (D) for one selected 4-set. -/
theorem dual_point (h : Setup G A) {p e : ℝ} (hp : 1 ≤ p) (hE : ∀ X : Finset (Fin n), |equalErr G p X| ≤ e * (n : ℝ) ^ 4)
    {S : Finset (Fin n)} (hS : S.card = 4) {kap : ℝ} (hkap : 0 ≤ kap)
    (hmax : ∀ T : Finset (Fin n), T.card = 4 → kap * xx G A T + yy G A T ≤ kap * xx G A S + yy G A S) {H : List (ℝ × ℝ)}
    (hH : ∀ h ∈ H, 0 ≤ h.1 ∧ ∀ T : Finset (Fin n), T.card = 4 → h.1 * xx G A T + yy G A T ≤ h.2) {N : ℕ} {D : Mult N} {g γ : ℝ} (hg : 0 < g) (hγ : 0 ≤ γ)
    (hD : Valid D g p (ratio A) kap (xx G A S) (yy G A S) H γ) :
    24 * G.S p / (n : ℝ) ^ (4 + p) * D.den p (ratio A) (xx G A S) (yy G A S) + g * γ * (24 * (missing G A / (n : ℝ) ^ 5)) ≤
      g * D.rhs (ratio A) (xx G A S) (yy G A S) + 24 * e * ∑ i, |D.mu i| := by
  have hn := one_le_n h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set f := atom A (G.nbhd S) with hf
  have hsz : sz f = atoms (ratio A) (xx G A S) (yy G A S) := sz_atom hn S
  have hw := weak hn h.indep f hp (fun i => hE (cell f i)) (wJ := D.wJ) (mu := D.mu) (nu := fun k => g * D.nu k) (om := D.om)
    (Lam := fun w i => g * D.Lam (cnt w) i) (M := fun w => g * D.M (cnt w))
    (gn := fun t => g * gain γ (ratio A) (cnt fun j => f (t j)) (part G f t)) (fun k => mul_nonneg hg.le (hD.nu k)) hD.om ?_ ?_
  · rw [hsz] at hw
    have h1 : ∑ w : Fin 4 → Fin 4, (∏ j, atoms (ratio A) (xx G A S) (yy G A S) (w j)) * (g * D.M (cnt w)) =
        g * (tys.map fun τ => (mult τ : ℝ) * (∏ i, atoms (ratio A) (xx G A S) (yy G A S) i ^ τ i) * D.M τ).sum := by
      rw [← sum_words, mul_sum]
      refine sum_congr rfl fun w _ => ?_
      ring
    have h2 : 40 / 81 * ∑ k, g * D.nu k * (∑ i, D.om k i * atoms (ratio A) (xx G A S) (yy G A S) i) ^ 5 =
        g * (40 / 81 * ∑ k, D.nu k * (∑ i, D.om k i * atoms (ratio A) (xx G A S) (yy G A S) i) ^ 5) := by
      rw [mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      ring
    rw [h1, h2, ← mul_add] at hw
    have h3 := mul_le_mul_of_nonneg_left (sum_gain (G := G) (A := A) hn (G.nbhd S) hγ) hg.le
    rw [mul_sum] at h3
    have h4 := div_le_div_of_nonneg_right h3 (show (0 : ℝ) ≤ (n : ℝ) ^ 4 by positivity)
    have h5 : g * (γ * (24 * (missing G A / n))) / (n : ℝ) ^ 4 = g * γ * (24 * (missing G A / (n : ℝ) ^ 5)) := by field_simp
    rw [h5] at h4
    unfold Mult.den Mult.rhs
    linarith
  · -- the edge identities
    intro x hx
    have h1 := sum_edge_word D.Lam fun j => f (x j)
    have h2 : 0 ≤ ∑ j : Fin 5, D.Lam (cnt fun i => f (x (j.succAbove i))) (f (x j)) := by
      rw [h1]
      rcases cntE_mem fun j => f (x j) with h3 | h3 | h3
      · refine absurd ?_ (not_subset_of_setup h hx)
        intro u hu
        obtain ⟨j, -, rfl⟩ := mem_image.1 hu
        exact atom_A.1 (h3 j)
      · refine absurd ?_ (h.indep S (by omega) _ hx)
        intro u hu
        obtain ⟨j, -, rfl⟩ := mem_image.1 hu
        exact atom_N.1 (h3 j)
      · exact hD.edge _ h3
    rw [← mul_sum]
    exact mul_nonneg hg.le h2
  · -- one tuple
    intro t
    have h1 := hD.max _ (cnt_mem_tys fun j => f (t j)) _ (point_mem h hS hkap hmax hH t)
    have h2 := mul_le_mul_of_nonneg_left h1 hg.le
    refine le_trans (le_of_eq ?_) h2
    have h3 : ∑ i, (g * D.Lam (cnt fun j => f (t j)) i - ∑ k, g * D.nu k * (∏ j, D.om k (f (t j))) * D.om k i) * part G f t i =
        g * ∑ i, D.lin (cnt fun j => f (t j)) i * part G f t i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      unfold Mult.lin
      rw [← mul_assoc, mul_sub, mul_sum]
      congr 2
      refine sum_congr rfl fun k _ => ?_
      rw [prod_word (D.om k) fun j => f (t j)]
      ring
    rw [h3]
    unfold Mult.val Mult.coef
    rw [sum_part]
    field_simp
    rfl

/-! ## From (D) to the bound -/

/-- The conclusion for a certificate of type S. -/
theorem conclude_S {J L den e K σ m : ℝ} (hK : 1 ≤ K) (hσ : 0 < σ) (hm1 : m ≤ 1 / 24) (hJ : J ≤ 1) (hL : 0 ≤ L) (he : 0 ≤ e) (hden : 0 ≤ den)
    (hden1 : den ≤ 11 * K) (h : J * den ≤ L * den - σ / 32 + 96 * K * e) :
    J + min 24 (σ / (30 * K)) * m ≤ L + 13000 * K / σ * e := by
  have hK0 : 0 < K := by linarith
  have hm2 : min 24 (σ / (30 * K)) * m ≤ min 24 (σ / (30 * K)) * (1 / 24) := mul_le_mul_of_nonneg_left hm1 (by positivity)
  rcases le_or_gt (σ / 64) (96 * K * e) with hc | hc
  · have h1 : 2 ≤ 13000 * K / σ * e := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hσ]; linarith
    have h2 := min_le_left 24 (σ / (30 * K))
    linarith
  · have h1 : σ / 64 ≤ (L - J) * den := by linarith
    have h2 : 0 < L - J := by
      by_contra h3
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h3) hden
      linarith
    have h3 : σ / 64 ≤ (L - J) * (11 * K) := h1.trans (mul_le_mul_of_nonneg_left hden1 h2.le)
    have h4 : σ / (30 * K) * (1 / 24) ≤ L - J := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : (L - J) * (30 * K) = (L - J) * (11 * K) * (30 / 11) := by ring
      rw [this]; linarith
    have h5 : min 24 (σ / (30 * K)) * (1 / 24) ≤ σ / (30 * K) * (1 / 24) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by norm_num)
    have h6 : 0 ≤ 13000 * K / σ * e := by positivity
    linarith

/-- The conclusion for a certificate of type E. -/
theorem conclude_E {J L den e K δ γ g m : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) (hγ : 0 < γ) (hg : 1 / 32 ≤ g) (hm : 0 ≤ m) (he : 0 ≤ e) (hden : δ ≤ den)
    (hden1 : den ≤ 11 * K) (h : J * den + g * γ * (24 * m) ≤ L * den + 96 * K * e) : J + γ / (15 * K) * m ≤ L + 96 * K / δ * e := by
  have hK0 : 0 < K := by linarith
  have hd0 : 0 < den := by linarith
  have h1 : γ / (15 * K) * m * den ≤ g * γ * (24 * m) := by
    have h2 : γ / (15 * K) * m * den ≤ γ / (15 * K) * m * (11 * K) := mul_le_mul_of_nonneg_left hden1 (by positivity)
    have h3 : γ / (15 * K) * m * (11 * K) = 11 / 15 * (γ * m) := by field_simp
    have h4 : 1 / 32 * (γ * m) ≤ g * (γ * m) := mul_le_mul_of_nonneg_right hg (by positivity)
    have h5 : 0 ≤ γ * m := by positivity
    have h6 : g * γ * (24 * m) = 24 * (g * (γ * m)) := by ring
    rw [h6]; linarith
  have h2 : 96 * K * e ≤ 96 * K / δ * e * den := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hδ]
    exact mul_le_mul_of_nonneg_left hden (by positivity)
  have h3 : (J + γ / (15 * K) * m) * den ≤ (L + 96 * K / δ * e) * den := by linarith
  exact le_of_mul_le_mul_right h3 hd0

theorem den_le {N : ℕ} {D : Mult N} {K p : ℝ} (hK : 0 ≤ K) (hD : D.Bdd K) (hp : 1 ≤ p) (hp6 : p ≤ 6) {u : Fin 4 → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hu1 : ∑ i, u i = 1) : D.wJ + (4 + p) * ∑ i, D.mu i * u i ≤ 11 * K := by
  have h1 : ∑ i, D.mu i * u i ≤ K := by
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hD.2 i)) (hu i)).trans ?_
    rw [← mul_sum, hu1, mul_one]
  have h2 := (le_abs_self _).trans hD.1
  have h3 : (4 + p) * ∑ i, D.mu i * u i ≤ (4 + p) * K := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h4 : (4 + p) * K ≤ 10 * K := mul_le_mul_of_nonneg_right (by linarith) hK
  linarith

/-- What has to be shown for one graph. -/
def Concl {n : ℕ} (G : KGraph 5 (Fin n)) (A : Finset (Fin n)) (c C p e : ℝ) : Prop :=
  24 * G.S p / (n : ℝ) ^ (4 + p) + c * (missing G A / (n : ℝ) ^ 5) ≤ 24 * lam 5 p + C * e

theorem Concl.mono {c c' C C' p e : ℝ} (h : Setup G A) (he : 0 ≤ e) (hc : c' ≤ c) (hC : C ≤ C') (H : Concl G A c C p e) : Concl G A c' C' p e := by
  unfold Concl at *
  have h1 := mul_le_mul_of_nonneg_right hc (show 0 ≤ missing G A / (n : ℝ) ^ 5 from div_nonneg (missing_nonneg h) (by positivity))
  have h2 := mul_le_mul_of_nonneg_right hC he
  linarith

theorem missing_div_le (hn : 1 ≤ n) (G : KGraph 5 (Fin n)) (A : Finset (Fin n)) : missing G A / (n : ℝ) ^ 5 ≤ 1 / 24 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  linarith [missing_le n G A]

theorem J_le_one (hn : 1 ≤ n) (G : KGraph 5 (Fin n)) {p : ℝ} (hp : 1 ≤ p) : 24 * G.S p / (n : ℝ) ^ (4 + p) ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [S_div hn, div_le_one (by positivity)]
  linarith [Sn_le hn G hp]

theorem lam_nonneg {p : ℝ} (hp : 1 ≤ p) : 0 ≤ 24 * lam 5 p := by
  have := lam_pos (k := 5) (by norm_num) hp
  linarith

/-- A certificate gives the bound. -/
theorem concl_of_cert (h : Setup G A) {p e : ℝ} (hp : 1 ≤ p) (hp6 : p ≤ 6) (he : 0 ≤ e) (hE : ∀ X : Finset (Fin n), |equalErr G p X| ≤ e * (n : ℝ) ^ 4)
    {S : Finset (Fin n)} (hS : S.card = 4) {kap : ℝ} (hkap : 0 ≤ kap)
    (hmax : ∀ T : Finset (Fin n), T.card = 4 → kap * xx G A T + yy G A T ≤ kap * xx G A S + yy G A S) {H : List (ℝ × ℝ)}
    (hH : ∀ h ∈ H, 0 ≤ h.1 ∧ ∀ T : Finset (Fin n), T.card = 4 → h.1 * xx G A T + yy G A T ≤ h.2) {K σ δ γ : ℝ} (hK : 1 ≤ K) (hσ : 0 < σ) (hδ : 0 < δ)
    (hγ : 0 < γ) (hc : Cert K σ δ γ p (ratio A) kap (xx G A S) (yy G A S) H) :
    Concl G A (min (min 24 (σ / (30 * K))) (γ / (15 * K))) (13000 * K / σ + 96 * K / δ) p e := by
  have hn := one_le_n h
  have hK0 : 0 < K := by linarith
  have hu : ∀ i, 0 ≤ atoms (ratio A) (xx G A S) (yy G A S) i := fun i => by rw [← sz_atom hn]; exact sz_nonneg _ _
  have hu1 : ∑ i, atoms (ratio A) (xx G A S) (yy G A S) i = 1 := by rw [← sz_atom hn]; exact sum_sz hn _
  have hm : 0 ≤ missing G A / (n : ℝ) ^ 5 := div_nonneg (missing_nonneg h) (by positivity)
  have err : ∀ {N : ℕ} {D : Mult N}, D.Bdd K → 24 * e * ∑ i, |D.mu i| ≤ 96 * K * e := by
    intro N D hD
    have h1 : ∑ i, |D.mu i| ≤ 4 * K := by
      refine (sum_le_sum fun i _ => hD.2 i).trans ?_
      simp
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 24 * e by positivity)
    linarith
  rcases hc with ⟨N, D, g, T, hg, hT, hB, hV, hd, hr⟩ | ⟨N, D, g, T, hg, hT, hB, hV, hd, hr⟩
  · have hg0 : 0 < g := by linarith
    have h1 := dual_point h hp hE hS hkap hmax hH hg0 le_rfl hV
    have h2 := mul_le_mul_of_nonneg_left hr hg0.le
    have h3 := mul_le_mul_of_nonneg_right hT hd
    have h4 : 1 / 32 * σ ≤ g * σ := mul_le_mul_of_nonneg_right hg hσ.le
    have h5 := err hB
    refine Concl.mono h he (min_le_left _ _) (show 13000 * K / σ ≤ _ from le_add_of_nonneg_right (by positivity)) ?_
    exact conclude_S hK hσ (missing_div_le hn G A) (J_le_one hn G hp) (lam_nonneg hp) he hd (den_le hK0.le hB hp hp6 hu hu1) (by linarith)
  · have hg0 : 0 < g := by linarith
    have h1 := dual_point h hp hE hS hkap hmax hH hg0 hγ.le hV
    have h2 := mul_le_mul_of_nonneg_left hr hg0.le
    have h3 := mul_le_mul_of_nonneg_right hT (hδ.le.trans hd)
    have h5 := err hB
    refine Concl.mono h he (min_le_right _ _) (show 96 * K / δ ≤ _ from le_add_of_nonneg_left (by positivity)) ?_
    exact conclude_E hK hδ hγ hg hm he hd (den_le hK0.le hB hp hp6 hu hu1) (by linarith)

/-! ## Selections -/

/-- The position of a selected 4-set. -/
theorem position (h : Setup G A) {S : Finset (Fin n)} (hS : S.card = 4) {kap : ℝ} (hkap : 0 < kap) (hkap1 : kap ≤ 1)
    (hmax : ∀ T : Finset (Fin n), T.card = 4 → kap * xx G A T + yy G A T ≤ kap * xx G A S + yy G A S) :
    ∃ ze th : ℝ, 0 ≤ ze ∧ ze ≤ 1 ∧ 1 ≤ th ∧ th * kap ≤ 1 ∧ yy G A S = ze * (1 - ratio A) ∧ xx G A S = ratio A - th * yy G A S := by
  have hn := one_le_n h
  have hy0 := yy_nonneg (G := G) (A := A) S
  have hy1 := yy_le (G := G) (A := A) hn S
  have hs : xx G A S + yy G A S ≤ ratio A := by rw [xx_add_yy]; exact codeg_le_a h hS
  obtain ⟨T, hT, h1, h2⟩ := exists_base h
  have h3 := hmax T hT
  rw [h1, h2] at h3
  rcases hy0.eq_or_lt with h0 | h0
  · refine ⟨0, 1, le_rfl, zero_le_one, le_rfl, by linarith, by rw [← h0]; ring, ?_⟩
    rw [← h0] at h3 hs ⊢
    have h4 : kap * ratio A ≤ kap * xx G A S := by linarith
    have := le_of_mul_le_mul_left h4 hkap
    linarith
  · have hb : 0 < 1 - ratio A := by linarith
    refine ⟨yy G A S / (1 - ratio A), (ratio A - xx G A S) / yy G A S, by positivity, ?_, ?_, ?_, ?_, ?_⟩
    · rw [div_le_one hb]; exact hy1
    · rw [le_div_iff₀ h0]; linarith
    · rw [div_mul_eq_mul_div, div_le_one h0]; linarith
    · field_simp
    · field_simp; ring

/-- Induction over the selections. -/
theorem concl_of_cover (h : Setup G A) {p e : ℝ} (hp : 1 ≤ p) (hp6 : p ≤ 6) (he : 0 ≤ e) (hE : ∀ X : Finset (Fin n), |equalErr G p X| ≤ e * (n : ℝ) ^ 4)
    {K σ δ γ : ℝ} (hK : 1 ≤ K) (hσ : 0 < σ) (hδ : 0 < δ) (hγ : 0 < γ) (m : ℕ) : ∀ H : List (ℝ × ℝ),
      (∀ h ∈ H, 0 ≤ h.1 ∧ ∀ T : Finset (Fin n), T.card = 4 → h.1 * xx G A T + yy G A T ≤ h.2) → Cover K σ δ γ p (ratio A) m H →
        Concl G A (min (min 24 (σ / (30 * K))) (γ / (15 * K))) (13000 * K / σ + 96 * K / δ) p e := by
  induction m with
  | zero => intro H _ hc; exact hc.elim
  | succ m ih =>
    intro H hH ⟨kap, hk0, hk1, hc⟩
    obtain ⟨S, hS, hmax⟩ := exists_select h kap
    obtain ⟨ze, th, h1, h2, h3, h4, h5, h6⟩ := position h hS hk0 hk1 hmax
    rcases hc ze th _ _ h1 h2 h3 h4 h5 h6 (xx_nonneg S) (fun q hq => (hH q hq).2 S hS) with hc | ⟨h', hh, hc⟩
    · exact concl_of_cert h hp hp6 he hE hS hk0.le hmax hH hK hσ hδ hγ hc
    · refine ih _ (fun q hq => ?_) hc
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨hk0.le, fun T hT => (hmax T hT).trans hh⟩
      · exact hH q hq

/-! ## Monotonicity in `K` -/

theorem Mult.Bdd.mono {N : ℕ} {D : Mult N} {K K' : ℝ} (h : K ≤ K') (hD : D.Bdd K) : D.Bdd K' := ⟨hD.1.trans h, fun i => (hD.2 i).trans h⟩

theorem Cert.mono {K K' σ δ γ p a kap X Z : ℝ} {H : List (ℝ × ℝ)} (h : K ≤ K') (hc : Cert K σ δ γ p a kap X Z H) : Cert K' σ δ γ p a kap X Z H := by
  rcases hc with ⟨N, D, g, T, h1, h2, h3, h4⟩ | ⟨N, D, g, T, h1, h2, h3, h4⟩
  · exact Or.inl ⟨N, D, g, T, h1, h2, h3.mono h, h4⟩
  · exact Or.inr ⟨N, D, g, T, h1, h2, h3.mono h, h4⟩

theorem Cover.mono {K K' σ δ γ p a : ℝ} (h : K ≤ K') (m : ℕ) : ∀ H : List (ℝ × ℝ), Cover K σ δ γ p a m H → Cover K' σ δ γ p a m H := by
  induction m with
  | zero => intro H hc; exact hc
  | succ m ih =>
    intro H ⟨kap, h0, h1, hc⟩
    refine ⟨kap, h0, h1, fun ze th X Z e1 e2 e3 e4 e5 e6 e7 e8 => ?_⟩
    rcases hc ze th X Z e1 e2 e3 e4 e5 e6 e7 e8 with hc | ⟨h', hh, hc⟩
    · exact Or.inl (hc.mono h)
    · exact Or.inr ⟨h', hh, ih _ hc⟩

/-! ## The theorems -/

/-- The soundness theorem. -/
theorem sound : Sound := by
  rintro m Q ⟨K, σ, δ, γ, hσ, hδ, hγ, hQ⟩
  set K' := max K 1 with hK'
  have hK1 : 1 ≤ K' := le_max_right _ _
  have hK0 : 0 < K' := by linarith
  refine ⟨min (min 24 (σ / (30 * K'))) (γ / (15 * K')), 13000 * K' / σ + 96 * K' / δ, by positivity, by positivity, 0, fun p n _ G A h hq e he hE => ?_⟩
  obtain ⟨hp, hp6, -, hc⟩ := hQ p (ratio A) hq
  have h1 := concl_of_cover h hp hp6 he hE hK1 hσ hδ hγ m [] (by simp) (hc.mono (le_max_left _ _) m [])
  have h2 : (13000 * K' / σ + 96 * K' / δ) * e ≤ (13000 * K' / σ + 96 * K' / δ) * (e + 1 / n) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  unfold Concl at h1
  linarith

theorem certOn_of_one {Q : Set (ℝ × ℝ)} (h : CertOne Q) : CertOn 1 Q := by
  obtain ⟨K, σ, δ, γ, hσ, hδ, hγ, h⟩ := h
  refine ⟨K, σ, δ, γ, hσ, hδ, hγ, fun p a hq => ?_⟩
  obtain ⟨h1, h2, h3, kap, h4, h5, h6⟩ := h p a hq
  exact ⟨h1, h2, h3, kap, h4, h5, fun ze th X Z e1 e2 e3 e4 e5 e6 e7 _ => Or.inl (h6 ze th X Z e1 e2 e3 e4 e5 e6 e7)⟩

theorem certOn_of_two {Q : Set (ℝ × ℝ)} (h : CertTwo Q) : CertOn 2 Q := by
  obtain ⟨K, σ, δ, γ, hσ, hδ, hγ, h⟩ := h
  refine ⟨K, σ, δ, γ, hσ, hδ, hγ, fun p a hq => ?_⟩
  obtain ⟨h1, h2, h3, k₁, k₂, d₀, h4, h5, h6, h7, h8, h9⟩ := h p a hq
  refine ⟨h1, h2, h3, k₁, h4, h5, fun ze th X Z e1 e2 e3 e4 e5 e6 e7 _ => ?_⟩
  rcases le_or_gt d₀ (a - X) with hd | hd
  · exact Or.inl (h8 ze th X Z e1 e2 e3 e4 e5 e6 e7 hd)
  · -- `k₁ X + Z ≤ k₁ X + a - X = a - (1 - k₁) X`, because `X + Z ≤ a`
    have hZ : 0 ≤ Z := by rw [e5]; exact mul_nonneg e1 (by linarith)
    have hs : X + Z ≤ a := by
      have : 1 * Z ≤ th * Z := mul_le_mul_of_nonneg_right e3 hZ
      linarith
    have hh : k₁ * X + Z ≤ k₁ * a + (1 - k₁) * d₀ := by
      have : (1 - k₁) * (a - X) ≤ (1 - k₁) * d₀ := mul_le_mul_of_nonneg_left hd.le (by linarith)
      linarith
    refine Or.inr ⟨_, hh, k₂, h6, h7, fun ze th X Z e1 e2 e3 e4 e5 e6 e7 e8 => Or.inl ?_⟩
    exact h9 ze th X Z e1 e2 e3 e4 e5 e6 e7 (e8 _ (List.mem_singleton_self _))

/-- One and two slopes. -/
theorem special : Special := fun Q => ⟨fun h => sound 1 Q (certOn_of_one h), fun h => sound 2 Q (certOn_of_two h)⟩

end PowersFive.Dual
