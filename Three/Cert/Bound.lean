import Three.Cert.Sample

/-! # The inequality that follows from the check of a box -/

set_option linter.unusedSectionVars false

namespace Three.Cert
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

theorem ev_FL {P Q : ℝ} (h : P + Q = 1) {lo hi : ℕ} {a : ℝ} (ha : 8192 * a = lo * P + hi * Q) (L m e : ℕ) (hm : m < 256) :
    ev P Q (FL lo hi L (m + 256 * e)) = lamb L m * (8192 * (a - e)) := by
  have e1 : ∀ c, FL lo hi L (m + 256 * e) c = (lamb L m : ℤ) * (el2 lo ((lo : ℤ) + hi) hi c - (e : ℤ) * el2 8192 16384 8192 c) := by
    intro c
    have : FL lo hi L (m + 256 * e) c = (lamb L ((m + 256 * e) % 256) : ℤ) *
      (el2 lo ((lo : ℤ) + hi) hi c - (((m + 256 * e) / 256 : ℕ) : ℤ) * el2 8192 16384 8192 c) := rfl
    rw [this, show (m + 256 * e) % 256 = m by omega, show (m + 256 * e) / 256 = e by omega]
  have e2 : ev P Q (FL lo hi L (m + 256 * e)) = lamb L m * (ev P Q (el2 lo ((lo : ℤ) + hi) hi) - e * ev P Q (el2 8192 16384 8192)) := by
    simp only [ev, e1]; push_cast; ring
  rw [e2, ev_el2 h, ev_el2 h]
  push_cast
  obtain rfl : Q = 1 - P := by linarith
  congr 1
  linear_combination (-1 : ℝ) * ha

theorem E_degree {G : ThreeGraph V} {x : V → ℝ} (hx : IsWeight x) {a : ℝ} (hw : ∀ i j, G.w x i j ≤ a) (f : V → V → V → V → ℕ) :
    0 ≤ E x fun i j k l p => f i j k l * (8192 * (a - ind G i j p)) := by
  unfold E
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => ?_
  have : ∑ p, x i * x j * x k * x l * x p * (f i j k l * (8192 * (a - ind G i j p)))
      = x i * x j * x k * x l * f i j k l * 8192 * (a - G.w x i j) := by
    have e : a - G.w x i j = ∑ p, x p * (a - ind G i j p) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx.sum_one, w_eq, one_mul]
    rw [e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [this]
  have := hx.nonneg i; have := hx.nonneg j; have := hx.nonneg k; have := hx.nonneg l
  have := sub_nonneg.2 (hw i j)
  positivity

theorem cls_lt : ∀ y ∈ cls, y / 1024 < 6 := by decide +kernel

theorem count_col : ∀ s < 6, ∑ i : Fin 5, (1 - col s i) = s := by decide +kernel

/-- The inequality for one sample, summed over all orderings. -/
theorem sample_le {B : Box} (hB : check B cls = true) {κ : V → ℕ} {β : V → V → V → ℕ} (hκ : ∀ v, κ v ≤ 1) (hβ : Good β)
    (hA : ∀ i j k, κ i = 0 → κ j = 0 → κ k = 0 → β i j k = 0) {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (X : Fin 5 → V) :
    ∑ t ∈ P5, ev P Q (vz B κ β (X (t 0)) (X (t 1)) (X (t 2)) (X (t 3)) (X (t 4))) ≤
      ev P Q (nthZ (nth B.cs ((1 - κ (X 0)) + (1 - κ (X 1)) + (1 - κ (X 2)) + (1 - κ (X 3)) + (1 - κ (X 4))))) := by
  obtain ⟨σ, y, hy, h1, h2⟩ := classify (κ := fun i => κ (X i)) (β := fun i j k => β (X i) (X j) (X k)) (fun i => hκ _)
    (hβ.comp X) (fun i j k => hA _ _ _)
  have hs : (1 - κ (X 0)) + (1 - κ (X 1)) + (1 - κ (X 2)) + (1 - κ (X 3)) + (1 - κ (X 4)) = y / 1024 := by
    have e : ∑ i : Fin 5, (1 - κ (X (σ i))) = ∑ i : Fin 5, (1 - κ (X i)) := Equiv.sum_comp σ fun i => 1 - κ (X i)
    rw [← count_col _ (cls_lt y hy), ← Fin.sum_univ_five fun i => 1 - κ (X i), ← e]
    exact Finset.sum_congr rfl fun i _ => by rw [h1]
  rw [hs, ← sum_P5_comp σ fun t => ev P Q (vz B κ β (X (t 0)) (X (t 1)) (X (t 2)) (X (t 3)) (X (t 4)))]
  have e : ∀ t : Fin 5 → Fin 5, vz B κ β (X ((σ ∘ t) 0)) (X ((σ ∘ t) 1)) (X ((σ ∘ t) 2)) (X ((σ ∘ t) 3)) (X ((σ ∘ t) 4)) =
      vz B (fun i : Fin 5 => col (y / 1024) i) (fun i j k : Fin 5 => bit (y % 1024) i j k) (t 0) (t 1) (t 2) (t 3) (t 4) := by
    intro t
    have h1' : (fun i : Fin 5 => col (y / 1024) i) = fun i => κ (X (σ i)) := funext fun i => (h1 i).symm
    have h2' : (fun i j k : Fin 5 => bit (y % 1024) i j k) = fun i j k => β (X (σ i)) (X (σ j)) (X (σ k)) :=
      funext fun i => funext fun j => funext fun k => (h2 i j k).symm
    rw [h1', h2']; rfl
  simp only [e]
  rw [ev_sum]
  exact ev_mono hP hQ fun c hc => check_spec hB y hy c hc

/-- The squares and the degree condition have nonnegative expectation. -/
theorem E_obj_le {B : Box} {G : ThreeGraph V} (hG : G.Free) {x : V → ℝ} (hx : IsWeight x) (A : Finset V) {a P Q : ℝ}
    (hPQ : P + Q = 1) (ha : 8192 * a = B.lo * P + B.hi * Q) (hw : ∀ i j, G.w x i j ≤ a) :
    E x (fun i j k l p => ev P Q (FO B.g (iO (kap A) (ind G) i j k l p))) ≤
      E x fun i j k l p => ev P Q (vz B (kap A) (ind G) i j k l p) := by
  have hκ := kap_le A
  have hβ := (ind_good hG).le_one
  obtain ⟨N1, h1⟩ := ev_quad hPQ (un B.r10) (un B.r11)
  obtain ⟨N3, h3⟩ := ev_quad hPQ (un B.r30) (un B.r31)
  have key : ∀ i j k l p, ev P Q (vz B (kap A) (ind G) i j k l p) =
      ((∑ n ∈ range N1, row (un B.r10) (un B.r11) P Q n (8 * kap A i + f1 (kap A) (ind G) i j k) *
          row (un B.r10) (un B.r11) P Q n (8 * kap A i + f1 (kap A) (ind G) i l p))
        + ∑ n ∈ range N3, row (un B.r30) (un B.r31) P Q n (16 * t3 (kap A) (ind G) i j k + f3 (kap A) (ind G) i j k l) *
          row (un B.r30) (un B.r31) P Q n (16 * t3 (kap A) (ind G) i j k + f3 (kap A) (ind G) i j k p))
        + lamb B.lam (f4 (kap A) (ind G) i j k l) * (8192 * (a - ind G i j p))
        + ev P Q (FO B.g (iO (kap A) (ind G) i j k l p)) := by
    intro i j k l p
    rw [← h1, ← h3, ← ev_FL hPQ ha _ _ _ (f4_lt hκ hβ i j k l)]
    have hF1 : F1 (un B.r10) (un B.r11) (i1 (kap A) (ind G) i j k l p) =
        quad (un B.r10) (un B.r11) (8 * kap A i + f1 (kap A) (ind G) i j k) (8 * kap A i + f1 (kap A) (ind G) i l p) := by
      have e : F1 (un B.r10) (un B.r11) (i1 (kap A) (ind G) i j k l p) = quad (un B.r10) (un B.r11)
        (i1 (kap A) (ind G) i j k l p / 8) (8 * (i1 (kap A) (ind G) i j k l p / 64) + i1 (kap A) (ind G) i j k l p % 8) := rfl
      have := f1_lt hκ hβ i j k; have := f1_lt hκ hβ i l p
      rw [e, i1_def]
      congr 1 <;> omega
    have hF3 : F3 (un B.r30) (un B.r31) (i3 (kap A) (ind G) i j k l p) =
        quad (un B.r30) (un B.r31) (16 * t3 (kap A) (ind G) i j k + f3 (kap A) (ind G) i j k l)
          (16 * t3 (kap A) (ind G) i j k + f3 (kap A) (ind G) i j k p) := by
      have e : F3 (un B.r30) (un B.r31) (i3 (kap A) (ind G) i j k l p) = quad (un B.r30) (un B.r31)
        (i3 (kap A) (ind G) i j k l p / 16) (16 * (i3 (kap A) (ind G) i j k l p / 256) + i3 (kap A) (ind G) i j k l p % 16) := rfl
      have := f3_lt hκ hβ i j k l; have := f3_lt hκ hβ i j k p
      rw [e, i3_def]
      congr 1 <;> omega
    rw [← hF1, ← hF3, ← iL_def]
    simp only [ev, vz]; push_cast; ring
  simp only [key]
  rw [E_add, E_add, E_add]
  have p1 := E_sq1 hx.nonneg N1 fun n i j k => row (un B.r10) (un B.r11) P Q n (8 * kap A i + f1 (kap A) (ind G) i j k)
  have p3 := E_sq3 hx.nonneg N3 fun n i j k l =>
    row (un B.r30) (un B.r31) P Q n (16 * t3 (kap A) (ind G) i j k + f3 (kap A) (ind G) i j k l)
  have pL := E_degree (G := G) hx hw fun i j k l => lamb B.lam (f4 (kap A) (ind G) i j k l)
  linarith

/-- The inequality that a successful check gives for a weighted `3`-graph. -/
theorem box_bound {B : Box} (hB : check B cls = true) {G : ThreeGraph V} (hG : G.Free) {x : V → ℝ} (hx : IsWeight x) {A : Finset V}
    (hAi : ∀ e ∈ G.edges, ¬ e ⊆ A) {a P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q = 1) (ha : 8192 * a = B.lo * P + B.hi * Q)
    (hA : ∑ i ∈ A, x i = a) (hw : ∀ i j, G.w x i j ≤ a) :
    120 * E x (fun i j k l p => ev P Q (FO B.g (iO (kap A) (ind G) i j k l p))) ≤
      (1 - a) ^ 5 * ev P Q (nthZ (nth B.cs 0)) + 5 * a * (1 - a) ^ 4 * ev P Q (nthZ (nth B.cs 1))
        + 10 * a ^ 2 * (1 - a) ^ 3 * ev P Q (nthZ (nth B.cs 2)) + 10 * a ^ 3 * (1 - a) ^ 2 * ev P Q (nthZ (nth B.cs 3))
        + 5 * a ^ 4 * (1 - a) * ev P Q (nthZ (nth B.cs 4)) + a ^ 5 * ev P Q (nthZ (nth B.cs 5)) := by
  have hc : ∀ i j k, kap A i = 0 → kap A j = 0 → kap A k = 0 → ind G i j k = 0 := by
    have h0 : ∀ i, kap A i = 0 → i ∈ A := by
      intro i hi; by_contra h; simp [kap, h] at hi
    intro i j k hi hj hk
    unfold ind
    rw [ite_eq_right]
    intro h
    refine hAi _ h ?_
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact h0 _ hi
    · exact h0 _ hj
    · exact h0 _ hk
  rw [← E_binom hx hA fun s => ev P Q (nthZ (nth B.cs s))]
  refine le_trans (mul_le_mul_of_nonneg_left (E_obj_le hG hx A hPQ ha hw) (by norm_num)) ?_
  rw [E_orderings, E_eq]
  exact Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (sample_le hB (kap_le A) (ind_good hG) hc hP hQ X)
    (Finset.prod_nonneg fun i _ => hx.nonneg _)

/-- The objective function in terms of the coefficients `g`. -/
theorem ev_FO (P Q : ℝ) (g : ℕ → ℕ → ℤ) {ι : Type*} {κ : ι → ℕ} {β : ι → ι → ι → ℕ} (hκ : ∀ i, κ i ≤ 1) (hβ : ∀ i j k, β i j k ≤ 1)
    (i j k l p : ι) : ev P Q (FO g (iO κ β i j k l p)) =
      ev P Q (g (4 * (κ i + (2 * κ j + 4 * κ k)))) + β i j k * (ev P Q (g (4 * (κ i + (2 * κ j + 4 * κ k)) + 1))
        + β i j l * (ev P Q (g (4 * (κ i + (2 * κ j + 4 * κ k)) + 2)) + β i j p * ev P Q (g (4 * (κ i + (2 * κ j + 4 * κ k)) + 3)))) := by
  have e : ∀ x c, FO g x c = g (4 * (x % 8)) c + ((x / 8 % 2 : ℕ) : ℤ) * (g (4 * (x % 8) + 1) c +
    ((x / 16 % 2 : ℕ) : ℤ) * (g (4 * (x % 8) + 2) c + ((x / 32 : ℕ) : ℤ) * g (4 * (x % 8) + 3) c)) := fun _ _ => rfl
  have := hκ i; have := hκ j; have := hκ k; have := hβ i j k; have := hβ i j l; have := hβ i j p
  have h1 : iO κ β i j k l p % 8 = κ i + (2 * κ j + 4 * κ k) := by rw [iO_def]; omega
  have h2 : iO κ β i j k l p / 8 % 2 = β i j k := by rw [iO_def]; omega
  have h3 : iO κ β i j k l p / 16 % 2 = β i j l := by rw [iO_def]; omega
  have h4 : iO κ β i j k l p / 32 = β i j p := by rw [iO_def]; omega
  simp only [ev, e, h1, h2, h3, h4]
  push_cast; ring

end Three.Cert
