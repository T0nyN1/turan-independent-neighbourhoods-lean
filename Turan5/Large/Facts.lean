import Turan5.Large.Ctx
import Turan5.Large.Numeric

/-!
# Section 3.12: the two global estimates and the inequalities for single vertices

For an independent set `I` the paper's `X`, `Y` are `S α I`, `S β I`.
-/

set_option linter.unusedSectionVars false

namespace Turan5.Large

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### Relative weights -/

theorem S_nonneg {ρ : V → ℝ} (h : Prob ρ) (I : Finset V) : 0 ≤ S ρ I :=
  M_nonneg h fun v => by split_ifs <;> norm_num

theorem S_le_one {ρ : V → ℝ} (h : Prob ρ) (I : Finset V) : S ρ I ≤ 1 :=
  M_le_const h fun v _ => by split_ifs <;> norm_num

theorem S_disjoint {ρ : V → ℝ} (h : Prob ρ) {I N : Finset V} (hd : ∀ v ∈ I, v ∉ N) : S ρ N + S ρ I ≤ 1 := by
  unfold S
  rw [← M_add]
  refine M_le_const h fun v _ => ?_
  by_cases hv : v ∈ I
  · simp [hv, hd v hv]
  · by_cases hn : v ∈ N <;> simp [hv, hn]

theorem exists_of_S_pos {ρ : V → ℝ} (h : Prob ρ) {I : Finset V} (hI : 0 < S ρ I) :
    ∃ v ∈ I, 0 < ρ v := by
  by_contra hne
  push Not at hne
  have : S ρ I ≤ 0 := M_le_const h fun v hv => by
    rw [ite_eq_right]
    exact fun hvI => absurd hv (not_lt.2 (hne v hvI))
  linarith

variable {G : FiveGraph V} {A : Finset V} {α β : V → ℝ} {s j h : ℝ}

theorem S_A (c : Ctx G A α β s j h) : S α A = 1 := by
  refine le_antisymm (S_le_one c.hα A) ?_
  rw [← M_const c.hα 1]
  exact M_mono_supp c.hα fun v hv => by simp [(c.suppα v).1 hv]

theorem S_B (c : Ctx G A α β s j h) : S β A = 0 := by
  refine le_antisymm ?_ (S_nonneg c.hβ A)
  exact M_le_const c.hβ fun v hv => by simp [(c.suppβ v).1 hv]

/-! ### The averaged link equations -/

theorem L0_eq_zero (c : Ctx G A α β s j h) {v : V} (hv : v ∈ A) : L G α α α α v = 0 := by
  have h1 := one_sub_L_ge c.hα c.hα c.hα c.hα c.indepA hv
  rw [S_A c] at h1
  have h2 := L_nonneg (G := G) c.hα c.hα c.hα c.hα v
  linarith

/-- `E₁ / Q₁`, the density of the edges with one vertex in `B`. -/
def e1 (G : FiveGraph V) (α β : V → ℝ) : ℝ := M α (L G α α α β)
/-- `E₂ / Q₂` -/
def e2 (G : FiveGraph V) (α β : V → ℝ) : ℝ := M α (L G α α β β)
/-- `E₃ / Q₃` -/
def e3 (G : FiveGraph V) (α β : V → ℝ) : ℝ := M α (L G α β β β)
/-- `E₄ / Q₄` -/
def e4 (G : FiveGraph V) (α β : V → ℝ) : ℝ := M α (L G β β β β)
/-- `E₅ / Q₅` -/
def e5 (G : FiveGraph V) (β : V → ℝ) : ℝ := M β (L G β β β β)

theorem e1_eq (α β : V → ℝ) : M β (L G α α α α) = e1 G α β := by
  rw [M_L, e1]; congr 1; funext v; rw [L_swap12, L_swap23, L_swap34]
theorem e2_eq (α β : V → ℝ) : M β (L G α α α β) = e2 G α β := by
  rw [M_L, e2]; congr 1; funext v; rw [L_swap12, L_swap23]
theorem e3_eq (α β : V → ℝ) : M β (L G α α β β) = e3 G α β := by
  rw [M_L, e3]; congr 1; funext v; rw [L_swap12]
theorem e4_eq (α β : V → ℝ) : M β (L G α β β β) = e4 G α β := by
  rw [M_L, e4]

/-- The link equation averaged over `A`. -/
theorem avg_A (c : Ctx G A α β s j h) :
    |4 * s * e1 G α β + 6 * s ^ 2 * e2 G α β + 4 * s ^ 3 * e3 G α β + s ^ 4 * e4 G α β - j| ≤ h := by
  have h0 : M α (L G α α α α) = 0 := by
    refine sum_eq_zero fun v _ => ?_
    by_cases hv : v ∈ A
    · rw [L0_eq_zero c hv, mul_zero]
    · have := (c.hα.nonneg v).antisymm (not_lt.1 fun h => hv ((c.suppα v).1 h))
      rw [← this, zero_mul]
  have key : 4 * s * e1 G α β + 6 * s ^ 2 * e2 G α β + 4 * s ^ 3 * e3 G α β + s ^ 4 * e4 G α β - j =
      M α fun v => (L G α α α α v + 4 * s * L G α α α β v + 6 * s ^ 2 * L G α α β β v
        + 4 * s ^ 3 * L G α β β β v + s ^ 4 * L G β β β β v - j) := by
    simp only [M_add, M_sub, M_mul, M_const c.hα]
    have h0' : M α (fun v => L G α α α α v) = 0 := h0
    rw [h0', zero_add]
    rfl
  rw [key, abs_le]
  exact ⟨const_le_M c.hα fun v => (abs_le.1 (c.link v)).1, M_le_const c.hα fun v _ => (abs_le.1 (c.link v)).2⟩

/-- The link equation averaged over `B`. -/
theorem avg_B (c : Ctx G A α β s j h) :
    |e1 G α β + 4 * s * e2 G α β + 6 * s ^ 2 * e3 G α β + 4 * s ^ 3 * e4 G α β + s ^ 4 * e5 G β - j| ≤ h := by
  have key : e1 G α β + 4 * s * e2 G α β + 6 * s ^ 2 * e3 G α β + 4 * s ^ 3 * e4 G α β + s ^ 4 * e5 G β - j =
      M β fun v => (L G α α α α v + 4 * s * L G α α α β v + 6 * s ^ 2 * L G α α β β v
        + 4 * s ^ 3 * L G α β β β v + s ^ 4 * L G β β β β v - j) := by
    simp only [M_add, M_sub, M_mul, M_const c.hβ]
    rw [← e1_eq, ← e2_eq, ← e3_eq, ← e4_eq]
    rfl
  rw [key, abs_le]
  exact ⟨const_le_M c.hβ fun v => (abs_le.1 (c.link v)).1, M_le_const c.hβ fun v _ => (abs_le.1 (c.link v)).2⟩

/-- The averaged link equations, added: `F₁(a)` against the sum of the `E_j`. -/
theorem sum_E (c : Ctx G A α β s j h) :
    5 * s + 10 * s ^ 3 + 4 / 5 * (s - 1 / 2) ^ 2 ≤ 5 * s * e1 G α β + 10 * s ^ 2 * e2 G α β
      + 10 * s ^ 3 * e3 G α β + 5 * s ^ 4 * e4 G α β + s ^ 5 * e5 G β + 4 * h := by
  have hF := F1_le c.s_pos c.s_le c.j_ge
  have hA := (abs_le.1 (avg_A c)).1
  have hB := mul_le_mul_of_nonneg_left (abs_le.1 (avg_B c)).1 c.s_pos.le
  have hs := mul_le_mul_of_nonneg_right c.s_le c.h_nonneg
  linear_combination hF + hA + hB + 2 * hs + 2 * 473 / 1000 * c.h_nonneg

theorem e_mem (c : Ctx G A α β s j h) :
    (0 ≤ e1 G α β ∧ e1 G α β ≤ 1) ∧ (0 ≤ e2 G α β ∧ e2 G α β ≤ 1) ∧ (0 ≤ e3 G α β ∧ e3 G α β ≤ 1) ∧
    (0 ≤ e4 G α β ∧ e4 G α β ≤ 1) ∧ (0 ≤ e5 G β ∧ e5 G β ≤ 1) := by
  have key : ∀ {ρ ρ₁ ρ₂ ρ₃ ρ₄ : V → ℝ}, Prob ρ → Prob ρ₁ → Prob ρ₂ → Prob ρ₃ → Prob ρ₄ →
      0 ≤ M ρ (L G ρ₁ ρ₂ ρ₃ ρ₄) ∧ M ρ (L G ρ₁ ρ₂ ρ₃ ρ₄) ≤ 1 := fun h h1 h2 h3 h4 =>
    ⟨M_nonneg h fun v => L_nonneg h1 h2 h3 h4 v, M_le_const h fun v _ => L_le_one h1 h2 h3 h4 v⟩
  exact ⟨key c.hα c.hα c.hα c.hα c.hβ, key c.hα c.hα c.hα c.hβ c.hβ, key c.hα c.hα c.hβ c.hβ c.hβ,
    key c.hα c.hβ c.hβ c.hβ c.hβ, key c.hβ c.hβ c.hβ c.hβ c.hβ⟩

/-- `D = E₁(1 - X - σ Y)` -/
def D (G : FiveGraph V) (α β : V → ℝ) (s : ℝ) : ℝ := 1 - e1 G α β - s * e2 G α β

theorem D_eq (c : Ctx G A α β s j h) : D G α β s = M β fun z => M α fun u => M α fun v => M α fun w =>
    (1 - S α (nb G z u v w) - s * S β (nb G z u v w)) := by
  unfold D
  rw [← e1_eq, ← e2_eq]
  simp only [M_sub, M_mul, M_const c.hα, M_const c.hβ, S_nb]
  rfl

/-- (3.30), first line -/
theorem D_rel (c : Ctx G A α β s j h) :
    10 * s * D G α β s + 5 * s ^ 4 * e4 G α β + 2 * s ^ 5 * e5 G β ≤ 10 * s - (3 - 2 * s) * j + 5 * h := by
  have hA := (abs_le.1 (avg_A c)).1
  have hB := mul_le_mul_of_nonneg_left (abs_le.1 (avg_B c)).2 c.s_pos.le
  have hs := mul_le_mul_of_nonneg_right c.s_le c.h_nonneg
  unfold D
  linear_combination 3 * hA + 2 * hB + 2 * hs + (2 - 2 * 527 / 1000) * c.h_nonneg

theorem D_nonneg (c : Ctx G A α β s j h) : 0 ≤ D G α β s := by
  rw [D_eq c]
  refine M_nonneg c.hβ fun z => M_nonneg c.hα fun u => M_nonneg c.hα fun v => M_nonneg c.hα fun w => ?_
  linarith [c.max _ (nb_indep c.nbhds z u v w)]

/-- (3.31) -/
theorem s_ge (c : Ctx G A α β s j h) : 4999 / 10000 ≤ s := by
  obtain ⟨-, -, -, ⟨h4, -⟩, ⟨h5, -⟩⟩ := e_mem c
  have h0 := c.s_pos
  have := D_rel c
  have h1 := mul_nonneg h0.le (D_nonneg c)
  have h2 := mul_nonneg (pow_nonneg h0.le 4) h4
  have h3 := mul_nonneg (pow_nonneg h0.le 5) h5
  exact half_le h0 c.j_ge c.h_nonneg c.h_le (by linarith)

/-- (3.31) -/
theorem D_bound (c : Ctx G A α β s j h) :
    D G α β s + s ^ 3 / 2 * e4 G α β + s ^ 4 / 5 * e5 G β ≤ 9 / 1000 := by
  have h0 := c.s_pos
  have h1 := D_le (s_ge c) c.s_le c.j_ge c.h_nonneg c.h_le
  have h2 := D_rel c
  have h3 : 10 * s * (D G α β s + s ^ 3 / 2 * e4 G α β + s ^ 4 / 5 * e5 G β) ≤ 10 * s * (9 / 1000) := by
    linarith
  exact le_of_mul_le_mul_left h3 (by linarith)

theorem D_le' (c : Ctx G A α β s j h) : D G α β s ≤ 9 / 1000 := by
  obtain ⟨-, -, -, ⟨h4, -⟩, ⟨h5, -⟩⟩ := e_mem c
  have h0 := c.s_pos
  have := D_bound c
  have h2 := mul_nonneg (pow_nonneg h0.le 3) h4
  have h3 := mul_nonneg (pow_nonneg h0.le 4) h5
  linarith

/-- (3.32) -/
theorem cubic (c : Ctx G A α β s j h) {I : Finset V} (hI : G.Indep I) :
    S α I ^ 3 * S β I * (S α I - s * (1 - S β I)) ≤ 9 / 1000 := by
  refine le_trans ?_ (D_le' c)
  have hX := S_nonneg c.hα I
  have hY := S_nonneg c.hβ I
  set q := S α I - s * (1 - S β I) with hq
  rcases le_or_gt q 0 with h | h
  · refine le_trans ?_ (D_nonneg c)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h
  · rw [D_eq c]
    have : S α I ^ 3 * S β I * q = M β fun z => M α fun u => M α fun v => M α fun w =>
        (if z ∈ I then 1 else 0) * ((if u ∈ I then 1 else 0) * ((if v ∈ I then 1 else 0) *
        ((if w ∈ I then 1 else 0) * q))) := by
      simp only [M_mul, M_mul_right]
      simp only [S]; ring
    rw [this]
    refine M_mono c.hβ fun z => M_mono c.hα fun u => M_mono c.hα fun v => M_mono c.hα fun w => ?_
    have h0 := c.max _ (nb_indep c.nbhds z u v w)
    by_cases hz : z ∈ I <;> by_cases hu : u ∈ I <;> by_cases hv : v ∈ I <;> by_cases hw : w ∈ I <;>
      simp only [hz, hu, hv, hw, ite_true, ite_false, zero_mul, mul_zero, one_mul] <;> try linarith
    have hd : ∀ x ∈ I, x ∉ nb G z u v w := by
      intro x hx hxn
      have h1 := e_eq_zero hI hz hu hv hw hx
      simp only [nb, mem_filter, mem_univ, true_and] at hxn
      simp only [e, hxn, ite_true] at h1
      norm_num at h1
    have h1 := S_disjoint c.hα hd
    have h2 := S_disjoint c.hβ hd
    have h3 := mul_le_mul_of_nonneg_left h2 c.s_pos.le
    rw [hq]; linarith

/-- `X² Y³ ≤ M₃ / Q₃` -/
theorem sq_cube_le (c : Ctx G A α β s j h) {I : Finset V} (hI : G.Indep I) :
    S α I ^ 2 * S β I ^ 3 ≤ 1 - e3 G α β := by
  have h1 : 1 - e3 G α β = M α fun v => (1 - L G α β β β v) := by
    rw [M_sub, M_const c.hα, e3]
  have h2 : S α I ^ 2 * S β I ^ 3 = M α fun v => (if v ∈ I then 1 else 0) * (S α I * S β I ^ 3) := by
    rw [M_mul_right]; simp only [S]; ring
  rw [h1, h2]
  refine M_mono c.hα fun v => ?_
  split_ifs with hv
  · have := one_sub_L_ge c.hα c.hβ c.hβ c.hβ hI hv
    linarith
  · have := L_le_one (G := G) c.hα c.hβ c.hβ c.hβ v
    linarith

/-- (3.33) -/
theorem Y_le (c : Ctx G A α β s j h) {I : Finset V} (hI : G.Indep I) :
    S β I ≤ 21 / 1000 + 6 * (1 - S α I - s * S β I) := by
  by_contra h
  push Not at h
  have h1 := c.max I hI
  have h2 := S_le_one c.hβ I
  have h3 := c.s_le
  exact exclude (1 + 21 / 6000) (527 / 1000 + 1 / 6) (21 / 1000) 1 h3 (cubic c hI) (by nlinarith) (by linarith) h2
    (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem e2_le (c : Ctx G A α β s j h) : e2 G α β ≤ 21 / 1000 + 6 * D G α β s := by
  have : e2 G α β = M β fun z => M α fun u => M α fun v => M α fun w => S β (nb G z u v w) := by
    rw [← e2_eq]; simp only [S_nb]; rfl
  rw [this, D_eq c]
  have : 21 / 1000 + 6 * (M β fun z => M α fun u => M α fun v => M α fun w =>
      (1 - S α (nb G z u v w) - s * S β (nb G z u v w))) = M β fun z => M α fun u => M α fun v => M α fun w =>
      (21 / 1000 + 6 * (1 - S α (nb G z u v w) - s * S β (nb G z u v w))) := by
    simp only [M_add, M_mul, M_const c.hα, M_const c.hβ]
  rw [this]
  exact M_mono c.hβ fun z => M_mono c.hα fun u => M_mono c.hα fun v => M_mono c.hα fun w =>
    Y_le c (nb_indep c.nbhds z u v w)

/-- (3.34); the paper has `0.057`, which is an equality at `σ = 1/2` and leaves no room for the error `h`. -/
theorem quint (c : Ctx G A α β s j h) {I : Finset V} (hI : G.Indep I) :
    S α I ^ 2 * S β I ^ 3 ≤ 571 / 10000 := by
  refine (sq_cube_le c hI).trans ?_
  obtain ⟨⟨-, h1⟩, ⟨h2, -⟩, ⟨-, h3⟩, ⟨h4, -⟩, ⟨h5, -⟩⟩ := e_mem c
  have hs := s_ge c
  have hs' := c.s_le
  have hE := sum_E c
  have hD := D_bound c
  have hD0 := D_nonneg c
  have hY := e2_le c
  have hh := c.h_le
  norm_num at hh
  have hDdef : D G α β s = 1 - e1 G α β - s * e2 G α β := rfl
  -- `s² K ≤ s ē₂ / 2 - D / 2 + E₄' + E₅'`, up to an error
  have h6 : 10 * s * (s ^ 2 * (1 - e3 G α β)) ≤
      10 * s * (s * e2 G α β - (1 - e1 G α β) / 2 + s ^ 3 / 2 * e4 G α β + s ^ 4 / 10 * e5 G β
        + 1 / 10 ^ 9) := by
    have h7 := sq_nonneg (s - 1 / 2)
    norm_num
    linarith
  have h7 := le_of_mul_le_mul_left h6 (by linarith)
  have h8 : 0 ≤ s ^ 4 * e5 G β := by positivity
  have h9 : s * e2 G α β ≤ s * (21 / 1000 + 6 * D G α β s) := mul_le_mul_of_nonneg_left hY (by linarith)
  have h10 : (3 * s - 14997 / 10000) * D G α β s ≤ (3 * s - 14997 / 10000) * (9 / 1000) :=
    mul_le_mul_of_nonneg_left (D_le' c) (by linarith)
  have h11 : s ^ 2 * (1 - e3 G α β) ≤ s ^ 2 * (571 / 10000) := by
    norm_num at h7
    nlinarith
  exact le_of_mul_le_mul_left h11 (by positivity)

/-! ### Inequalities for single vertices -/

/-- (3.36), divided by `4 s`: the link equation for a vertex of `A`. -/
theorem link_A (c : Ctx G A α β s j h) {v : V} (hv : v ∈ A) :
    (1 - L G α α α β v) + s ^ 2 * (1 - L G α β β β v) ≤
      3 / 2 * s * L G α α β β v + s ^ 3 / 4 * L G β β β β v + 42 / 10000 := by
  have h1 := (abs_le.1 (c.link v)).1
  rw [L0_eq_zero c hv] at h1
  have h2 := delta_le (s_ge c) c.s_le c.j_ge c.h_le
  have h3 : 4 * s * ((1 - L G α α α β v) + s ^ 2 * (1 - L G α β β β v)) ≤
      4 * s * (3 / 2 * s * L G α α β β v + s ^ 3 / 4 * L G β β β β v + 42 / 10000) := by
    linear_combination h2 + h1
  exact le_of_mul_le_mul_left h3 (by linarith [c.s_pos])

/-- (3.37), multiplied by `4 s` and with a small error: the link equation for a vertex of `B`. -/
theorem link_B (c : Ctx G A α β s j h) (z : V) :
    (1 - L G α α α α z) + 6 * s ^ 2 * (1 - L G α α β β z) ≤
      4 * s * (L G α α α β z + s ^ 2 * L G α β β β z + s ^ 3 / 4 * L G β β β β z) + 1 / 5000 := by
  have h1 := (abs_le.1 (c.link z)).1
  have h2 := P02_le (s_ge c) c.s_le c.j_ge c.h_le
  linear_combination h2 + h1

/-- (3.45), one type of quadruples -/
theorem transfer (c : Ctx G A α β s j h) {z : V} (hz : z ∉ A) :
    ∃ v₁ v₂ v₃ v₄, v₁ ∈ A ∧ v₂ ∈ A ∧ v₃ ∈ A ∧ v₄ ∈ A ∧
      L G α α α β z ≤ (1 - L G α α α β v₁) + (1 - L G α α α β v₂) + (1 - L G α α α β v₃) + (1 - L G α α α β v₄) ∧
      L G α β β β z ≤ (1 - L G α β β β v₁) + (1 - L G α β β β v₂) + (1 - L G α β β β v₃) + (1 - L G α β β β v₄) := by
  obtain ⟨v₁, v₂, v₃, v₄, h1, h2, h3, h4, he⟩ := c.edge z hz
  refine ⟨v₁, v₂, v₃, v₄, h1, h2, h3, h4, ?_, ?_⟩
  · linarith [union_bound c.nbhds c.hα c.hα c.hα c.hβ he]
  · linarith [union_bound c.nbhds c.hα c.hβ c.hβ c.hβ he]

/-- (3.45) -/
theorem transfer1 (c : Ctx G A α β s j h) {t : ℝ} (h : ∀ v ∈ A, 1 - L G α α α β v ≤ t) {z : V} (hz : z ∉ A) :
    L G α α α β z ≤ 4 * t := by
  obtain ⟨v₁, v₂, v₃, v₄, h1, h2, h3, h4, h5, -⟩ := transfer c hz
  linarith [h _ h1, h _ h2, h _ h3, h _ h4]

/-- (3.45) -/
theorem transfer13 (c : Ctx G A α β s j h) {t : ℝ}
    (h : ∀ v ∈ A, (1 - L G α α α β v) + s ^ 2 * (1 - L G α β β β v) ≤ t) {z : V} (hz : z ∉ A) :
    L G α α α β z + s ^ 2 * L G α β β β z ≤ 4 * t := by
  obtain ⟨v₁, v₂, v₃, v₄, h1, h2, h3, h4, h5, h6⟩ := transfer c hz
  have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg s)
  linarith [h _ h1, h _ h2, h _ h3, h _ h4]

/-- Lemma 3.4 for a bound `X + q Y ≤ t` and all types. -/
theorem adj' (c : Ctx G A α β s j h) {q t : ℝ} (H : ∀ I, G.Indep I → S α I + q * S β I ≤ t) (v : V) :
    L G α α α α v + q * L G α α α β v ≤ t ∧ L G α α α β v + q * L G α α β β v ≤ t ∧
    L G α α β β v + q * L G α β β β v ≤ t ∧ L G α β β β v + q * L G β β β β v ≤ t := by
  have H' : ∀ I, G.Indep I → 1 * S α I + q * S β I ≤ t := fun I hI => by rw [one_mul]; exact H I hI
  have t1 : L G α α β α v = L G α α α β v := L_swap34 ..
  have t2 : L G α β β α v = L G α α β β v := by rw [L_swap34, L_swap23]
  have t3 : L G β β β α v = L G α β β β v := by rw [L_swap34, L_swap23, L_swap12]
  have a1 := adj c.nbhds c.hα c.hα c.hα α β H' v
  have a2 := adj c.nbhds c.hα c.hα c.hβ α β H' v
  have a3 := adj c.nbhds c.hα c.hβ c.hβ α β H' v
  have a4 := adj c.nbhds c.hβ c.hβ c.hβ α β H' v
  rw [one_mul] at a1 a2 a3 a4
  rw [t1] at a2; rw [t2] at a3; rw [t3] at a4
  exact ⟨a1, a2, a3, a4⟩

end Turan5.Large
