import PowersFive.Low.Tests

/-!
# From the kernel tests to inequalities at real points
-/

namespace PowersFive.Low

open Finset PowersFive.Dual MvPolynomial Kron Turan5.Checker

/-- The multipliers at the parameter `θ`. -/
def rowR (r r' : Row ℕ) (θ : ℝ) : Row ℝ := ⟨Leaf.mix r.x r'.x θ, Leaf.mix r.wc r'.wc θ, Leaf.mix r.y r'.y θ, Leaf.mix r.v0 r'.v0 θ, Leaf.mix r.v1 r'.v1 θ,
  Leaf.mix r.v2 r'.v2 θ, Leaf.mix r.v3 r'.v3 θ, Leaf.mix r.v4 r'.v4 θ⟩

namespace Leaf

variable {L : Leaf} {f : (Fin 4 → ℕ) → Row ℕ × Row ℕ} {θ α : ℝ}

/-- The bounds at the parameters `θ`, `α`. -/
def bdR (L : Leaf) (θ α : ℝ) : Bds ℝ := ⟨mix L.m0 L.m0' θ, mix L.m1 L.m1' θ, mix L.m2 L.m2' θ, mix L.m3 L.m3' θ, L.A1.int θ α, L.B1.int θ α, L.A2.int θ α, L.B2.int θ α,
  L.A3.int θ α, L.B3.int θ α, L.A4.int θ α, L.B4.int θ α, L.k, L.kc, L.nA, L.nB⟩

/-- The density at the parameter `θ`, in units of `2 ^ (-60)`. -/
noncomputable def fR (L : Leaf) (θ : ℝ) (ε : Fin 4 → ℕ) : ℝ := 1024 * (mix L.n1 L.n1' θ * wE L.al1 L.be1 ε + mix L.n2 L.n2' θ * wE L.al2 L.be2 ε)

/-- The positive part at the parameters `θ`, `α`. -/
noncomputable def pR (L : Leaf) (θ α : ℝ) (ε : Fin 4 → ℕ) : ℝ := 2 ^ 120 * multE ε + 1000000 * (mix L.w L.w' θ * L.T.int θ α * multE ε + L.TT.int θ α *
  (mix L.m0 L.m0' θ * (multE ε * ε 0 / 5) + mix L.m1 L.m1' θ * (multE ε * ε 1 / 5) + (mix L.m2 L.m2' θ * (multE ε * ε 2 / 5) + mix L.m3 L.m3' θ * (multE ε * ε 3 / 5))))

theorem ph_pp (hθ : θ < 1) (x x' : ℕ) : (1 - θ) * ph θ α (pp x x') = mix x x' θ := by
  have h1 : (1 - θ) * (θ / (1 - θ)) = θ := mul_div_cancel₀ _ (by linarith)
  rw [pp, map_add, map_mul, ph_C, ph_C, ph_zero, mix]
  linear_combination (x' : ℝ) * h1

theorem ph_JP (hθ : θ < 1) (hα : α < 1) : (1 - θ) * (1 - α) * ph θ α JP = 1 := by
  have h1 : (1 - θ) * (θ / (1 - θ)) = θ := mul_div_cancel₀ _ (by linarith)
  have h2 : (1 - α) * (α / (1 - α)) = α := mul_div_cancel₀ _ (by linarith)
  rw [JP, map_mul, map_add, map_add, map_one, ph_zero, ph_one]
  linear_combination (1 - α) * (1 + α / (1 - α)) * h1 + h2

theorem ph_gUP (hθ : θ < 1) (hα : α < 1) (τ : Fin 4 → ℕ) (i : Fin 4) : (1 - θ) ^ 2 * (1 - α) * ph θ α (L.gUP f τ i) =
    gU (L.bdR θ α) ((L.CP τ).1.int θ α) ((L.CP τ).2.int θ α) (rowR (f τ).1 (f τ).2 θ) i := by
  have hp := ph_pp (α := α) hθ
  have hq := ph_quad hθ hα
  rw [gUP, map_gU]
  fin_cases i <;> simp only [gU, Bds.map, Row.map, bP, rowP, bdR, rowR, ← hp, ← hq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] <;> ring

theorem ph_gNP (hθ : θ < 1) (τ : Fin 4 → ℕ) (i : Fin 4) : (1 - θ) * ph θ α (L.gNP f τ i) = gN (L.bdR θ α) (rowR (f τ).1 (f τ).2 θ) i := by
  have hp := ph_pp (α := α) hθ
  rw [gNP, map_gN]
  fin_cases i <;> simp only [gN, Bds.map, Row.map, bP, rowP, bdR, rowR, ← hp, ph_C, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] <;> ring

theorem ph_gRP (hθ : θ < 1) (τ : Fin 4 → ℕ) (i : Fin 4) : (1 - θ) * ph θ α (L.gRP f τ i) = gR (L.bdR θ α) (rowR (f τ).1 (f τ).2 θ) i := by
  have hp := ph_pp (α := α) hθ
  rw [gRP, map_gR]
  fin_cases i <;> simp only [gR, Bds.map, Row.map, bP, rowP, bdR, rowR, ← hp, ph_C, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] <;> ring

theorem hat_smul (c : ℝ) (g : (Fin 4 → ℕ) → Fin 4 → ℝ) (ε : Fin 4 → ℕ) : c * hat g ε = hat (fun τ i => c * g τ i) ε := by
  unfold hat
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split_ifs
  · exact mul_zero c
  · ring

theorem ph_f1 (hθ : θ < 1) (ε : Fin 4 → ℕ) : (1 - θ) * ph θ α (L.f1P ε) = L.fR θ ε := by
  have hp := ph_pp (α := α) hθ
  simp only [f1P, fR, map_mul, map_add, ph_C, ← hp]
  push_cast; ring

/-- The sums with the constraints and with their right sides at the parameters. -/
def hN (L : Leaf) (f : (Fin 4 → ℕ) → Row ℕ × Row ℕ) (θ α : ℝ) (ε : Fin 4 → ℕ) : ℝ := hat (fun τ => gN (L.bdR θ α) (rowR (f τ).1 (f τ).2 θ)) ε
def hR (L : Leaf) (f : (Fin 4 → ℕ) → Row ℕ × Row ℕ) (θ α : ℝ) (ε : Fin 4 → ℕ) : ℝ := hat (fun τ => gR (L.bdR θ α) (rowR (f τ).1 (f τ).2 θ)) ε
def hU (L : Leaf) (f : (Fin 4 → ℕ) → Row ℕ × Row ℕ) (θ α : ℝ) (ε : Fin 4 → ℕ) : ℝ :=
  hat (fun τ => gU (L.bdR θ α) ((L.CP τ).1.int θ α) ((L.CP τ).2.int θ α) (rowR (f τ).1 (f τ).2 θ)) ε

theorem ph_NFP (hθ : θ < 1) (hα : α < 1) (ε : Fin 4 → ℕ) : (1 - θ) ^ 2 * (1 - α) * ph θ α (L.NFP f ε) = 2 ^ 30 * L.hN f θ α ε + 1000 * L.fR θ ε := by
  have h1 : (1 - θ) * ph θ α (hat (L.gNP f) ε) = L.hN f θ α ε := by rw [hat_map, hat_smul]; simp only [ph_gNP hθ]; rfl
  rw [NFP, map_mul, map_add, map_mul, map_mul, ph_C, ph_C, ← h1, ← ph_f1 (α := α) hθ]
  have h2 := ph_JP hθ hα
  push_cast
  linear_combination ((1 - θ) * (2 ^ 30 * ph θ α (hat (L.gNP f) ε) + 1000 * ph θ α (L.f1P ε))) * h2

theorem ph_RFP (hθ : θ < 1) (hα : α < 1) (ε : Fin 4 → ℕ) : (1 - θ) ^ 2 * (1 - α) * ph θ α (L.RFP f ε) = 81 * 2 ^ 30 * L.hR f θ α ε + 40000000 * L.fR θ ε := by
  have h1 : (1 - θ) * ph θ α (hat (L.gRP f) ε) = L.hR f θ α ε := by rw [hat_map, hat_smul]; simp only [ph_gRP hθ]; rfl
  have e : ph θ α (L.RFP f ε) = ph θ α JP * (81 * 2 ^ 30 * ph θ α (hat (L.gRP f) ε) + 40000000 * ph θ α (L.f1P ε)) := by
    rw [RFP]; simp only [map_mul (ph θ α), map_add (ph θ α), ph_C]; push_cast; ring
  rw [e, ← h1, ← ph_f1 (α := α) hθ]
  have h2 := ph_JP hθ hα
  linear_combination ((1 - θ) * (81 * 2 ^ 30 * ph θ α (hat (L.gRP f) ε) + 40000000 * ph θ α (L.f1P ε))) * h2

theorem cast_div {ε : Fin 4 → ℕ} (hε : ε ∈ fty) (i : Fin 4) : ((multE ε * ε i / 5 : ℕ) : ℝ) = multE ε * ε i / 5 := by
  by_cases h : ε i = 0
  · simp [h]
  · rw [multE_eq ε hε i h, Nat.mul_div_cancel_left _ (by norm_num)]
    have h1 : ((multE ε * ε i : ℕ) : ℝ) = (5 * mult (pred ε i) : ℕ) := congrArg _ (multE_eq ε hε i h)
    push_cast at h1
    linarith

theorem ph_PFP (hθ : θ < 1) (hα : α < 1) {ε : Fin 4 → ℕ} (hε : ε ∈ fty) : (1 - θ) ^ 2 * (1 - α) * ph θ α (L.PFP ε) = L.pR θ α ε := by
  have hp := ph_pp (α := α) hθ
  have hq := ph_quad hθ hα
  have h1 : (1 - θ) * (θ / (1 - θ)) = θ := mul_div_cancel₀ _ (by linarith)
  have h2 := ph_JP hθ hα
  have e : ph θ α (L.PFP ε) = 2 ^ 120 * ((1 + θ / (1 - θ)) * ph θ α JP) * multE ε + 1000000 * (ph θ α (pp L.w L.w') * ph θ α L.T.pol * multE ε + ph θ α L.TT.pol *
      (ph θ α (pp L.m0 L.m0') * (multE ε * ε 0 / 5) + ph θ α (pp L.m1 L.m1') * (multE ε * ε 1 / 5) + (ph θ α (pp L.m2 L.m2') * (multE ε * ε 2 / 5) +
        ph θ α (pp L.m3 L.m3') * (multE ε * ε 3 / 5)))) := by
    have h3 : ph θ α (1 + X 0) = 1 + θ / (1 - θ) := by rw [map_add, map_one, ph_zero]
    rw [← cast_div hε, ← cast_div hε, ← cast_div hε, ← cast_div hε, PFP]
    simp only [map_mul (ph θ α), map_add (ph θ α) (_ * _), map_add (ph θ α) (_ + _), h3, ph_C]
    push_cast; ring
  rw [e, pR, ← hp, ← hp, ← hp, ← hp, ← hp, ← hq, ← hq]
  linear_combination (2 ^ 120 * (multE ε : ℝ)) * ((1 - θ) * (1 + θ / (1 - θ)) * h2 + h1)

/-- What the kernel test proves at real points. -/
theorem core (h : chk L = true) : L.Box ∧ L.Small ∧ ∃ f : (Fin 4 → ℕ) → Row ℕ × Row ℕ, (∀ τ ∈ tys, RowOk L.Mw τ (f τ).1 ∧ RowOk L.Mw' τ (f τ).2) ∧
    ∀ θ α : ℝ, 0 ≤ θ → θ < 1 → 0 ≤ α → α < 1 → ∃ s : (Fin 4 → ℕ) → ℝ, (∀ ε, 0 ≤ s ε) ∧
      (∀ ε ∈ fty, occ ε → 1000 * L.hU f θ α ε ≤ 2 ^ 30 * L.hN f θ α ε + 1000 * L.fR θ ε + s ε) ∧
      ∀ ζ τ : ℝ, 0 ≤ ζ → ζ ≤ 1 → 0 ≤ τ → τ ≤ 1 → L.lowR θ ≤ ∑ ε ∈ fty.toFinset,
        (L.pR θ α ε - (81 * 2 ^ 30 * L.hR f θ α ε + 40000000 * L.fR θ ε) - 81000 * s ε) * mon (L.uR α ζ τ) ε := by
  obtain ⟨h1, f, S, h2, h3⟩ := chk_split L h
  have hS := small_spec h1
  obtain ⟨s, Kt, hl, hK, ht⟩ := tests hS (fun τ hτ => (h2 τ hτ).2.2) h3
  obtain ⟨hB, hlow⟩ := last_sound (q := unp Kt) (deg_unp Kt) (fun ε _ => unp_block Kt ε) hK (by have := hS.n; omega) hl
  refine ⟨hB, hS, f, fun τ hτ => ⟨(h2 τ hτ).1, (h2 τ hτ).2.1⟩, fun θ α hθ hθ1 hα hα1 => ?_⟩
  have hd : 0 < 1 - θ := sub_pos.2 hθ1
  have he : 0 < 1 - α := sub_pos.2 hα1
  have hde : 0 ≤ (1 - θ) ^ 2 * (1 - α) := by positivity
  have hpt : ∀ i, 0 ≤ (![θ / (1 - θ), α / (1 - α), 0, 0] : Fin 4 → ℝ) i := fun i => by
    fin_cases i
    · exact div_nonneg hθ hd.le
    · exact div_nonneg hα he.le
    · exact le_rfl
    · exact le_rfl
  have hph : ∀ P : MvPolynomial (Fin 4) ℕ, 0 ≤ ph θ α P := fun P => by
    change 0 ≤ eval₂ _ _ P
    rw [eval₂_eq']
    exact sum_nonneg fun m _ => mul_nonneg (by simp) (prod_nonneg fun i _ => pow_nonneg (hpt i) _)
  refine ⟨fun ε => (1 - θ) ^ 2 * (1 - α) * ph θ α (s ε), fun ε => mul_nonneg hde (hph _), fun ε hε ho => ?_, fun ζ τ hζ hζ1 hτ hτ1 => ?_⟩
  · have a1 := mul_le_mul_of_nonneg_left (real_le (ht ε hε).1 hpt) hde
    have a1 : (1 - θ) ^ 2 * (1 - α) * ph θ α (C 1000 * hat (L.gUP f) ε) ≤ (1 - θ) ^ 2 * (1 - α) * ph θ α (L.NFP f ε + s ε + occP ε) := a1
    have a2 : occP ε = 0 := by rw [occP, ite_eq_left ho, C_0, mul_zero]
    have a3 : (1 - θ) ^ 2 * (1 - α) * ph θ α (hat (L.gUP f) ε) = L.hU f θ α ε := by rw [hat_map, hat_smul]; simp only [ph_gUP hθ1 hα1]; rfl
    rw [a2, add_zero, map_add, map_mul, ph_C, mul_add, ph_NFP hθ1 hα1] at a1
    rw [← a3]
    push_cast at a1
    linarith
  · refine (hlow θ α ζ τ hθ hθ1 hα hα1 hζ hζ1 hτ hτ1).trans (le_of_eq (sum_congr rfl fun ε hε => ?_))
    have hε := List.mem_toFinset.1 hε
    have b1 := congrArg (fun P => (1 - θ) ^ 2 * (1 - α) * ph θ α P) (ht ε hε).2
    simp only [map_add (ph θ α), map_mul (ph θ α), ph_C, mul_add, ph_RFP hθ1 hα1, ph_PFP hθ1 hα1 hε] at b1
    refine congrArg (fun x => x * mon (L.uR α ζ τ) ε) ?_
    push_cast at b1
    linear_combination b1

end Leaf

end PowersFive.Low
