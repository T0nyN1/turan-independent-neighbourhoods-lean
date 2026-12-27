import PowersFive.Low.Real

/-!
# The certificate from an accepted leaf

`Leaf.sound`: an accepted leaf gives a certificate of type S (in the sense of part Dual) for all points of its box with `θ, α < 1`, if the linear bounds for the
powers and the target are correct.

**What a consumer supplies** at the point with the parameters `θ, α, ζ, τ`:
* `cap`: the points satisfy `kc x + y ≤ kc a + (1 - kc) d1` (for `kc = 0`, `d1 = 1` this is `y ≤ 1`);
* `pow`, `rh`: the bounds for `s ^ p` and `p s ^ (p - 1)` on the points, in units of `g`;
* `T g ≤ L(p)`, where `T` and `T (4 + p)` are at least the interpolations of the numbers in the leaf.
-/

namespace PowersFive.Low

open Finset Powers PowersFive.Dual

namespace Leaf

variable {L : Leaf} {f : (Fin 4 → ℕ) → Row ℕ × Row ℕ} {θ α : ℝ}

/-- `2 ^ 30`. -/
def un : ℝ := 1073741824

/-- The multipliers of the certificate. -/
noncomputable def ed (L : Leaf) (f : (Fin 4 → ℕ) → Row ℕ × Row ℕ) (θ α : ℝ) (s : (Fin 4 → ℕ) → ℝ) : ED 2 where
  w := mix L.w L.w' θ / un
  mu := ![mix L.m0 L.m0' θ / un, mix L.m1 L.m1' θ / un, mix L.m2 L.m2' θ / un, mix L.m3 L.m3' θ / un]
  nu := ![mix L.n1 L.n1' θ / un, mix L.n2 L.n2' θ / un]
  om := ![![L.al1 / 16, L.al1 / 16, L.be1 / 16, L.be1 / 16], ![L.al2 / 16, L.al2 / 16, L.be2 / 16, L.be2 / 16]]
  x := fun τ => (rowR (f τ).1 (f τ).2 θ).x / un
  wc := fun τ => (rowR (f τ).1 (f τ).2 θ).wc / un
  y := fun τ => (rowR (f τ).1 (f τ).2 θ).y / un
  V := fun τ i => gU (L.bdR θ α) ((L.CP τ).1.int θ α) 0 (rowR (f τ).1 (f τ).2 θ) i / un ^ 2
  P := fun τ => (L.CP τ).2.int θ α / un
  s := fun ε => s ε / (1000 * un ^ 2 * multE ε)

theorem mix_nonneg {x y : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ mix x y t :=
  add_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (mul_nonneg h0 (Nat.cast_nonneg _))

theorem mix_le {x y : ℕ} {t : ℝ} {B : ℕ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (h : x + y ≤ B) : mix x y t ≤ B := by
  have hx : (x : ℝ) + y ≤ B := by exact_mod_cast h
  have h2 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
  unfold mix
  nlinarith [mul_nonneg h0 h2, mul_nonneg (sub_nonneg.2 h1) h3]

theorem multE_pos : ∀ ε ∈ fty, 0 < multE ε := by decide +kernel

/-- The density part. -/
theorem W_ed (s : (Fin 4 → ℕ) → ℝ) {ε : Fin 4 → ℕ} : multE ε * (L.ed f θ α s).W ε = L.fR θ ε / un ^ 2 * (16 ^ 5 / 16 ^ (∑ i, ε i)) := by
  unfold ED.W ed fR wE un
  simp only [Fin.sum_univ_two, Fin.prod_univ_four, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, div_pow, pow_add]
  push_cast
  field_simp
  ring

theorem W_ed' (s : (Fin 4 → ℕ) → ℝ) {ε : Fin 4 → ℕ} (hε : ε ∈ fty) : multE ε * (L.ed f θ α s).W ε = L.fR θ ε / un ^ 2 := by
  rw [W_ed, sum_eq_five ε hε, div_self (by norm_num), mul_one]

theorem un_pos : 0 < un := by norm_num [un]

/-- The coefficients of the edge types. -/
theorem cf_ed (s : (Fin 4 → ℕ) → ℝ) {ε : Fin 4 → ℕ} (hε : ε ∈ fty) : multE ε * (L.ed f θ α s).cf 0 (L.k / 1000) (L.kc / 1000) ε =
    5 * (L.hU f θ α ε / un ^ 2 - L.hN f θ α ε / (1000 * un) - L.fR θ ε / un ^ 2) := by
  have h1 := hat_real (fun τ => gU (L.bdR θ α) ((L.CP τ).1.int θ α) ((L.CP τ).2.int θ α) (rowR (f τ).1 (f τ).2 θ)) hε
  have h2 := hat_real (fun τ => gN (L.bdR θ α) (rowR (f τ).1 (f τ).2 θ)) hε
  have h3 : ∀ τ i, (L.ed f θ α s).V τ i + (L.ed f θ α s).P τ * (L.ed f θ α s).mu i - (L.ed f θ α s).x τ - (L.ed f θ α s).wc τ * side (L.kc / 1000) i -
      (L.ed f θ α s).y τ * side (L.k / 1000) i - gm 0 τ i = gU (L.bdR θ α) ((L.CP τ).1.int θ α) ((L.CP τ).2.int θ α) (rowR (f τ).1 (f τ).2 θ) i / un ^ 2 -
        gN (L.bdR θ α) (rowR (f τ).1 (f τ).2 θ) i / (1000 * un) := fun τ i => by
    have hu := un_pos.ne'
    have h0 : gm 0 τ i = 0 := by unfold gm; split_ifs <;> rfl
    rw [h0]
    fin_cases i <;> simp [ed, gU, gN, side, bdR] <;> field_simp <;> ring
  have h4 : L.hU f θ α ε = _ := h1
  have h5 : L.hN f θ α ε = _ := h2
  rw [← W_ed' (f := f) (α := α) s hε, h4, h5, ED.cf, sum_congr rfl fun i _ => by rw [h3 (pred ε i) i]]
  simp only [mul_sub, sum_sub_distrib, ← mul_div_assoc, ← sum_div]
  ring

/-- The linear forms for `k X + Z` and for the right side of the cap. -/
noncomputable def lsR (L : Leaf) : Fin 4 → ℝ := ![L.k / 1000, 0, 1, 0]
noncomputable def lcR (L : Leaf) : Fin 4 → ℝ := ![L.nA / 1000000, L.nA / 1000000, L.nB / 1000000, L.nB / 1000000]

theorem rw_ed (s : (Fin 4 → ℕ) → ℝ) {ε : Fin 4 → ℕ} (hε : ε ∈ fty) : multE ε * (L.ed f θ α s).rw' 0 L.lsR L.lcR ε = 5 * (L.hR f θ α ε / (1000000 * un)) := by
  have h1 := hat_real (fun τ => gR (L.bdR θ α) (rowR (f τ).1 (f τ).2 θ)) hε
  have h3 : ∀ τ i, (L.ed f θ α s).x τ * onA i + (L.ed f θ α s).wc τ * L.lcR i + (L.ed f θ α s).y τ * L.lsR i + gm 0 τ i =
      gR (L.bdR θ α) (rowR (f τ).1 (f τ).2 θ) i / (1000000 * un) := fun τ i => by
    have hu := un_pos.ne'
    have h0 : gm 0 τ i = 0 := by unfold gm; split_ifs <;> rfl
    rw [h0]
    fin_cases i <;> simp [ed, gR, onA, bdR, lsR, lcR] <;> field_simp <;> ring
  have h4 : L.hR f θ α ε = _ := h1
  rw [h4, ED.rw', sum_congr rfl fun i _ => by rw [h3 (pred ε i) i]]
  simp only [← mul_div_assoc, ← sum_div]
  ring

/-- The slacks. -/
theorem sl_ed {s : (Fin 4 → ℕ) → ℝ} (hs : ∀ ε, 0 ≤ s ε) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) {T p : ℝ} (hT : L.T.int θ α / (81 * un) ≤ T)
    (hTT : L.TT.int θ α / (81 * un) ≤ T * (4 + p)) {ε : Fin 4 → ℕ} (hε : ε ∈ fty) :
    ((L.pR θ α ε - (81 * 2 ^ 30 * L.hR f θ α ε + 40000000 * L.fR θ ε) - 81000 * s ε) - 2 ^ 120 * multE ε) / (81000000 * un ^ 2) ≤
      multE ε * ((L.ed f θ α s).sl 0 T p L.lsR L.lcR ε / 5) := by
  have hm : (0 : ℝ) < multE ε := by exact_mod_cast multE_pos ε hε
  have hu := un_pos
  have h1 := rw_ed (L := L) (f := f) (θ := θ) (α := α) s hε
  have h2 := W_ed' (L := L) (f := f) (θ := θ) (α := α) s hε
  have h3 : multE ε * (if occ ε then (L.ed f θ α s).s ε else 0) ≤ s ε / (1000 * un ^ 2) := by
    split_ifs
    · have : (L.ed f θ α s).s ε = s ε / (1000 * un ^ 2 * multE ε) := rfl
      rw [this]; apply le_of_eq; field_simp
    · rw [mul_zero]; exact div_nonneg (hs ε) (by positivity)
  have w0 : 0 ≤ mix L.w L.w' θ := mix_nonneg hθ hθ1
  have m0 : 0 ≤ mix L.m0 L.m0' θ := mix_nonneg hθ hθ1
  have m1 : 0 ≤ mix L.m1 L.m1' θ := mix_nonneg hθ hθ1
  have m2 : 0 ≤ mix L.m2 L.m2' θ := mix_nonneg hθ hθ1
  have m3 : 0 ≤ mix L.m3 L.m3' θ := mix_nonneg hθ hθ1
  have e0 : ∀ i, (0 : ℝ) ≤ multE ε * ε i / 5 := fun i => by positivity
  have h4 : mix L.w L.w' θ * multE ε * (L.T.int θ α / (81 * un)) ≤ mix L.w L.w' θ * multE ε * T := mul_le_mul_of_nonneg_left hT (mul_nonneg w0 hm.le)
  have h5 := mul_le_mul_of_nonneg_left hTT (add_nonneg (add_nonneg (mul_nonneg m0 (e0 0)) (mul_nonneg m1 (e0 1))) (add_nonneg (mul_nonneg m2 (e0 2)) (mul_nonneg m3 (e0 3))))
  have hmu : ∑ i, (ε i : ℝ) * (L.ed f θ α s).mu i = (ε 0 * mix L.m0 L.m0' θ + ε 1 * mix L.m1 L.m1' θ + ε 2 * mix L.m2 L.m2' θ + ε 3 * mix L.m3 L.m3' θ) / un := by
    rw [Fin.sum_univ_four]; simp only [ed, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hw : (L.ed f θ α s).w = mix L.w L.w' θ / un := rfl
  have e1 : multE ε * ((L.ed f θ α s).sl 0 T p L.lsR L.lcR ε / 5) = multE ε * T * mix L.w L.w' θ / un + T * (4 + p) * multE ε / 5 *
      ((ε 0 * mix L.m0 L.m0' θ + ε 1 * mix L.m1 L.m1' θ + ε 2 * mix L.m2 L.m2' θ + ε 3 * mix L.m3 L.m3' θ) / un) - multE ε * (L.ed f θ α s).rw' 0 L.lsR L.lcR ε / 5 -
      40 / 81 * (multE ε * (L.ed f θ α s).W ε) - multE ε * (if occ ε then (L.ed f θ α s).s ε else 0) := by
    rw [ED.sl, hmu, hw]; ring
  rw [e1, h1, h2]
  have e2 : ((L.pR θ α ε - (81 * 2 ^ 30 * L.hR f θ α ε + 40000000 * L.fR θ ε) - 81000 * s ε) - 2 ^ 120 * multE ε) / (81000000 * un ^ 2) =
      (mix L.w L.w' θ * multE ε * (L.T.int θ α / (81 * un)) + (mix L.m0 L.m0' θ * (multE ε * ε 0 / 5) + mix L.m1 L.m1' θ * (multE ε * ε 1 / 5) +
        (mix L.m2 L.m2' θ * (multE ε * ε 2 / 5) + mix L.m3 L.m3' θ * (multE ε * ε 3 / 5))) * (L.TT.int θ α / (81 * un))) / un -
      5 * (L.hR f θ α ε / (1000000 * un)) / 5 - 40 / 81 * (L.fR θ ε / un ^ 2) - s ε / (1000 * un ^ 2) := by
    rw [pR, un]; ring
  rw [e2]
  have h6 := div_le_div_of_nonneg_right (add_le_add h4 h5) hu.le
  have e3 : multE ε * T * mix L.w L.w' θ / un + T * (4 + p) * multE ε / 5 *
      ((ε 0 * mix L.m0 L.m0' θ + ε 1 * mix L.m1 L.m1' θ + ε 2 * mix L.m2 L.m2' θ + ε 3 * mix L.m3 L.m3' θ) / un) =
      (mix L.w L.w' θ * multE ε * T + (mix L.m0 L.m0' θ * (multE ε * ε 0 / 5) + mix L.m1 L.m1' θ * (multE ε * ε 1 / 5) +
        (mix L.m2 L.m2' θ * (multE ε * ε 2 / 5) + mix L.m3 L.m3' θ * (multE ε * ε 3 / 5))) * (T * (4 + p))) / un := by ring
  rw [e3]
  linarith

/-- The weights of the atoms are the polynomials in the checker. -/
theorem uR_eq {a X Z ζ τ : ℝ} (ha : a = mix L.a0 L.a1 α / 1000) (hZ : Z = mix L.z0 L.z1 ζ / 1024 * (1 - a)) (hX : X = a - mix L.t0 L.t1 τ / 2048 * Z) (i : Fin 4) :
    L.uR α ζ τ i = 2097152000 * atoms a X Z i := by
  subst hX; subst hZ; subst ha
  fin_cases i <;> simp [uR, atoms, bR] <;> ring

theorem sum_ge {s : (Fin 4 → ℕ) → ℝ} (hs : ∀ ε, 0 ≤ s ε) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) {T p a X Z ζ τ : ℝ} (hT : L.T.int θ α / (81 * un) ≤ T)
    (hTT : L.TT.int θ α / (81 * un) ≤ T * (4 + p)) (ha : a = mix L.a0 L.a1 α / 1000) (hZ : Z = mix L.z0 L.z1 ζ / 1024 * (1 - a))
    (hX : X = a - mix L.t0 L.t1 τ / 2048 * Z) (hu0 : ∀ i, 0 ≤ atoms a X Z i)
    (h : L.lowR θ ≤ ∑ ε ∈ fty.toFinset, (L.pR θ α ε - (81 * 2 ^ 30 * L.hR f θ α ε + 40000000 * L.fR θ ε) - 81000 * s ε) * mon (L.uR α ζ τ) ε) :
    mix L.sg L.sg' θ / (81000000 * un ^ 2) ≤
      (fty.map fun ε => (multE ε : ℝ) * (∏ i, atoms a X Z i ^ ε i) * ((L.ed f θ α s).sl 0 T p L.lsR L.lcR ε / 5)).sum := by
  have hu := un_pos
  have h1 : ∀ ε ∈ fty, mon (L.uR α ζ τ) ε = 2097152000 ^ 5 * mon (atoms a X Z) ε := fun ε hε => by
    rw [← mon_smul _ _ hε]; exact congrArg (fun u => mon u ε) (funext (uR_eq ha hZ hX))
  have hm : ∀ ε, 0 ≤ mon (atoms a X Z) ε := fun ε => prod_nonneg fun i _ => pow_nonneg (hu0 i) _
  have h2 : ∑ ε ∈ fty.toFinset, (multE ε : ℝ) * mon (atoms a X Z) ε = 1 := by
    have h3 := sum_fty (atoms a X Z)
    rw [show ∑ i, atoms a X Z i = 1 by rw [Fin.sum_univ_four]; simp [atoms], one_pow] at h3
    rw [← h3, List.sum_toFinset _ fty_nodup]; rfl
  rw [sum_congr rfl fun ε hε => by rw [h1 ε (List.mem_toFinset.1 hε)]] at h
  have h4 : L.lowR θ = 2097152000 ^ 5 * (2 ^ 120 + mix L.sg L.sg' θ) := by unfold lowR mix; ring
  have h5 : 2 ^ 120 + mix L.sg L.sg' θ ≤ ∑ ε ∈ fty.toFinset, (L.pR θ α ε - (81 * 2 ^ 30 * L.hR f θ α ε + 40000000 * L.fR θ ε) - 81000 * s ε) * mon (atoms a X Z) ε := by
    have h6 : (0 : ℝ) < 2097152000 ^ 5 := by positivity
    refine le_of_mul_le_mul_left ?_ h6
    rw [← h4, mul_sum]
    exact h.trans (le_of_eq (sum_congr rfl fun ε _ => by ring))
  have h7 : mix L.sg L.sg' θ ≤ ∑ ε ∈ fty.toFinset,
      ((L.pR θ α ε - (81 * 2 ^ 30 * L.hR f θ α ε + 40000000 * L.fR θ ε) - 81000 * s ε) - 2 ^ 120 * multE ε) * mon (atoms a X Z) ε := by
    have h8 : ∑ ε ∈ fty.toFinset, ((L.pR θ α ε - (81 * 2 ^ 30 * L.hR f θ α ε + 40000000 * L.fR θ ε) - 81000 * s ε) - 2 ^ 120 * multE ε) * mon (atoms a X Z) ε =
        ∑ ε ∈ fty.toFinset, (L.pR θ α ε - (81 * 2 ^ 30 * L.hR f θ α ε + 40000000 * L.fR θ ε) - 81000 * s ε) * mon (atoms a X Z) ε -
          2 ^ 120 * ∑ ε ∈ fty.toFinset, (multE ε : ℝ) * mon (atoms a X Z) ε := by
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun ε _ => by ring
    rw [h8, h2]; linarith
  rw [← List.sum_toFinset _ fty_nodup]
  calc mix L.sg L.sg' θ / (81000000 * un ^ 2) ≤ (∑ ε ∈ fty.toFinset,
        ((L.pR θ α ε - (81 * 2 ^ 30 * L.hR f θ α ε + 40000000 * L.fR θ ε) - 81000 * s ε) - 2 ^ 120 * multE ε) * mon (atoms a X Z) ε) / (81000000 * un ^ 2) :=
        div_le_div_of_nonneg_right h7 (by positivity)
    _ = ∑ ε ∈ fty.toFinset, ((L.pR θ α ε - (81 * 2 ^ 30 * L.hR f θ α ε + 40000000 * L.fR θ ε) - 81000 * s ε) - 2 ^ 120 * multE ε) / (81000000 * un ^ 2) *
          mon (atoms a X Z) ε := by rw [sum_div]; exact sum_congr rfl fun ε _ => by ring
    _ ≤ _ := sum_le_sum fun ε hε => by
        have := mul_le_mul_of_nonneg_right (sl_ed (L := L) (f := f) (α := α) hs hθ hθ1 hT hTT (List.mem_toFinset.1 hε)) (hm ε)
        refine this.trans (le_of_eq ?_)
        unfold mon; ring

/-- The bounds for the powers at one type, in units of `g`. -/
structure Pow (L : Leaf) (θ α g p : ℝ) (τ : Fin 4 → ℕ) (c : Fin 4 → ℝ) : Prop where
  b0 : (∑ i, c i) ^ p ≤ g * ((L.CP τ).1.int θ α / un * ∑ i, c i)
  b1 : (∑ i, c i) ^ p ≤ g * ((L.A1.int θ α * (c 0 + c 1) + L.B1.int θ α * (c 2 + c 3)) / un)
  b2 : (∑ i, c i) ^ p ≤ g * ((L.A2.int θ α * (c 0 + c 1) + L.B2.int θ α * (c 2 + c 3)) / un)
  b3 : (∑ i, c i) ^ p ≤ g * ((L.A3.int θ α * (c 0 + c 1) + L.B3.int θ α * (c 2 + c 3)) / un)
  b4 : (∑ i, c i) ^ p ≤ g * ((L.A4.int θ α * (c 0 + c 1) + L.B4.int θ α * (c 2 + c 3)) / un)
  rh : p * (∑ i, c i) ^ (p - 1) ≤ g * ((L.CP τ).2.int θ α / un)

theorem rowOk_mix {M M' : Wm} {τ : Fin 4 → ℕ} {r r' : Row ℕ} (h : RowOk M τ r) (h' : RowOk M' τ r') (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    mix M.w M'.w θ + (mix M.m0 M'.m0 θ * τ 0 + mix M.m1 M'.m1 θ * τ 1 + (mix M.m2 M'.m2 θ * τ 2 + mix M.m3 M'.m3 θ * τ 3)) ≤
      (rowR r r' θ).v0 + (rowR r r' θ).v1 + ((rowR r r' θ).v2 + (rowR r r' θ).v3) + (rowR r r' θ).v4 := by
  have h1 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 h) (sub_nonneg.2 hθ1)
  have h2 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 h') hθ
  push_cast at h1 h2
  simp only [rowR, mix]
  linarith

/-- **An accepted leaf gives a certificate** at every point of its box. -/
theorem soundS (h : chk L = true) {ζ τ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hα : 0 ≤ α) (hα1 : α < 1) (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {K σ p g a k X Z kc hc T : ℝ} {H : List (ℝ × ℝ)} (hK : 1024 ≤ K) (hp : 1 ≤ p) (hg : 1 / 32 ≤ g) (hkc : L.kc ≤ 1000)
    (ek : k = L.k / 1000) (ea : a = mix L.a0 L.a1 α / 1000) (eZ : Z = mix L.z0 L.z1 ζ / 1024 * (1 - a)) (eX : X = a - mix L.t0 L.t1 τ / 2048 * Z)
    (ekc : kc = L.kc / 1000) (ehc : hc = kc * a + (1 - kc) * (L.d1 / 1000))
    (hX : 0 ≤ X) (hXa : X ≤ a) (hZ : 0 ≤ Z) (hZb : Z ≤ 1 - a)
    (hcap : ∀ τ ∈ tys, ∀ c, Point a k X Z H τ c → kc * (c 0 + c 1) + c 2 + c 3 ≤ hc) (hpow : ∀ τ ∈ tys, ∀ c, Point a k X Z H τ c → L.Pow θ α g p τ c)
    (hTg : T * g ≤ 24 * lam 5 p) (hT : L.T.int θ α / (81 * un) ≤ T) (hTT : L.TT.int θ α / (81 * un) ≤ T * (4 + p))
    (hσ : σ ≤ mix L.sg L.sg' θ / (81000000 * un ^ 2)) : CertS K σ p a k X Z H := by
  obtain ⟨hB, hS, f, hrow, hc'⟩ := core h
  obtain ⟨s, hs, hocc, hfin⟩ := hc' θ α hθ hθ1 hα hα1
  have hu := un_pos
  have hn := hS.n
  have hu0 := atoms_nonneg hX hXa hZ hZb
  have big : ∀ {x y : ℕ}, x + y ≤ 2 ^ 40 → mix x y θ / un ≤ K := fun {x y} hxy => by
    have h1 := mix_le (B := 2 ^ 40) hθ hθ1.le hxy
    rw [div_le_iff₀ hu]
    calc mix x y θ ≤ ((2 ^ 40 : ℕ) : ℝ) := h1
      _ = 1024 * un := by norm_num [un]
      _ ≤ K * un := mul_le_mul_of_nonneg_right hK hu.le
  have nn : ∀ x y : ℕ, 0 ≤ mix x y θ / un := fun x y => div_nonneg (mix_nonneg hθ hθ1.le) hu.le
  have hrow' : ∀ τ ∈ tys, _ := fun τ hτ => rowOk_mix (hrow τ hτ).1 (hrow τ hτ).2 hθ hθ1.le
  have ok : (L.ed f θ α s).OK K g 0 p a k X Z H kc hc := by
    refine ⟨nn _ _, big (by omega), fun i => ?_, fun i => ?_, fun i => ?_, fun i j => ?_, fun _ _ => nn _ _, fun _ _ => nn _ _, fun _ _ => nn _ _, fun ε => ?_, hcap,
      fun τ hτ c hc => ?_, fun τ hτ c hc => (hpow τ hτ c hc).rh, fun ε hε ho => ?_⟩
    · fin_cases i <;> exact nn _ _
    · fin_cases i <;> exact big (by omega)
    · fin_cases i <;> exact nn _ _
    · fin_cases i <;> fin_cases j <;> exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
    · exact div_nonneg (hs ε) (by positivity)
    · -- the row
      have b := hpow τ hτ c hc
      have r := hrow' τ hτ
      have hsp : 0 ≤ (∑ i, c i) ^ p := Real.rpow_nonneg (sum_nonneg fun i _ => hc.nonneg i) _
      have v : ∀ x y : ℕ, 0 ≤ mix x y θ := fun x y => mix_nonneg hθ hθ1.le
      have h1 := mul_le_mul_of_nonneg_right r hsp
      have a0 := mul_le_mul_of_nonneg_left b.b0 (v (f τ).1.v0 (f τ).2.v0)
      have a1 := mul_le_mul_of_nonneg_left b.b1 (v (f τ).1.v1 (f τ).2.v1)
      have a2 := mul_le_mul_of_nonneg_left b.b2 (v (f τ).1.v2 (f τ).2.v2)
      have a3 := mul_le_mul_of_nonneg_left b.b3 (v (f τ).1.v3 (f τ).2.v3)
      have a4 := mul_le_mul_of_nonneg_left b.b4 (v (f τ).1.v4 (f τ).2.v4)
      have e1 : ((L.ed f θ α s).w + ∑ i, (L.ed f θ α s).mu i * τ i) * (∑ i, c i) ^ p = (mix L.w L.w' θ + (mix L.m0 L.m0' θ * τ 0 + mix L.m1 L.m1' θ * τ 1 +
          (mix L.m2 L.m2' θ * τ 2 + mix L.m3 L.m3' θ * τ 3))) * (∑ i, c i) ^ p / un := by
        rw [Fin.sum_univ_four (f := fun i => (L.ed f θ α s).mu i * τ i)]
        simp only [ed, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      have e2 : g * ∑ i, (L.ed f θ α s).V τ i * c i = (mix (f τ).1.v0 (f τ).2.v0 θ * (g * ((L.CP τ).1.int θ α / un * ∑ i, c i)) +
          mix (f τ).1.v1 (f τ).2.v1 θ * (g * ((L.A1.int θ α * (c 0 + c 1) + L.B1.int θ α * (c 2 + c 3)) / un)) +
          mix (f τ).1.v2 (f τ).2.v2 θ * (g * ((L.A2.int θ α * (c 0 + c 1) + L.B2.int θ α * (c 2 + c 3)) / un)) +
          mix (f τ).1.v3 (f τ).2.v3 θ * (g * ((L.A3.int θ α * (c 0 + c 1) + L.B3.int θ α * (c 2 + c 3)) / un)) +
          mix (f τ).1.v4 (f τ).2.v4 θ * (g * ((L.A4.int θ α * (c 0 + c 1) + L.B4.int θ α * (c 2 + c 3)) / un))) / un := by
        simp only [Fin.sum_univ_four, ed, gU, rowR, bdR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp
        ring
      rw [e1, e2]
      refine div_le_div_of_nonneg_right ?_ hu.le
      refine h1.trans ?_
      simp only [rowR]
      linarith
    · have hm : (0 : ℝ) < multE ε := by exact_mod_cast multE_pos ε hε
      have h1 := cf_ed (L := L) (f := f) (θ := θ) (α := α) s hε
      have h2 := hocc ε hε ho
      refine le_of_mul_le_mul_left ?_ hm
      rw [ek, ekc, h1]
      have h3 : (multE ε : ℝ) * (5 * (L.ed f θ α s).s ε) = 5 * (s ε / (1000 * un ^ 2)) := by
        have : (L.ed f θ α s).s ε = s ε / (1000 * un ^ 2 * multE ε) := rfl
        rw [this]; field_simp
      rw [h3]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have h4 := div_le_div_of_nonneg_right h2 (show 0 ≤ 1000 * un ^ 2 by positivity)
      have h5 : 1000 * L.hU f θ α ε / (1000 * un ^ 2) = L.hU f θ α ε / un ^ 2 := by field_simp
      have h6 : (2 ^ 30 * L.hN f θ α ε + 1000 * L.fR θ ε + s ε) / (1000 * un ^ 2) = L.hN f θ α ε / (1000 * un) + L.fR θ ε / un ^ 2 + s ε / (1000 * un ^ 2) := by
        have : (2 : ℝ) ^ 30 = un := by norm_num [un]
        rw [this]; field_simp
      rw [h5, h6] at h4
      linarith
  have hA : ∑ i, L.lsR i * atoms a X Z i = k * X + Z := by rw [Fin.sum_univ_four, ek]; simp [lsR, atoms]
  have hC : ∑ i, L.lcR i * atoms a X Z i = hc := by
    have h1 : (L.nB : ℝ) = (1000 - L.kc) * L.d1 := by rw [nB_eq]; push_cast [Nat.cast_sub hkc]; ring
    have h2 : (L.nA : ℝ) = 1000 * L.kc + (1000 - L.kc) * L.d1 := by rw [nA_eq]; push_cast; rw [h1]
    rw [Fin.sum_univ_four, ehc, ekc]
    simp only [lcR, atoms, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  exact ok.certS' hg hp hTg hX hXa hZ hZb hA hC (hσ.trans (sum_ge hs hθ hθ1.le hT hTT ea eZ eX hu0 (hfin ζ τ hζ hζ1 hτ hτ1)))

/-- The same as one of the two types. -/
theorem sound (h : chk L = true) {ζ τ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hα : 0 ≤ α) (hα1 : α < 1) (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {K σ δ γ p g a k X Z kc hc T : ℝ} {H : List (ℝ × ℝ)} (hK : 1024 ≤ K) (hp : 1 ≤ p) (hg : 1 / 32 ≤ g) (hkc : L.kc ≤ 1000)
    (ek : k = L.k / 1000) (ea : a = mix L.a0 L.a1 α / 1000) (eZ : Z = mix L.z0 L.z1 ζ / 1024 * (1 - a)) (eX : X = a - mix L.t0 L.t1 τ / 2048 * Z)
    (ekc : kc = L.kc / 1000) (ehc : hc = kc * a + (1 - kc) * (L.d1 / 1000))
    (hX : 0 ≤ X) (hXa : X ≤ a) (hZ : 0 ≤ Z) (hZb : Z ≤ 1 - a)
    (hcap : ∀ τ ∈ tys, ∀ c, Point a k X Z H τ c → kc * (c 0 + c 1) + c 2 + c 3 ≤ hc) (hpow : ∀ τ ∈ tys, ∀ c, Point a k X Z H τ c → L.Pow θ α g p τ c)
    (hTg : T * g ≤ 24 * lam 5 p) (hT : L.T.int θ α / (81 * un) ≤ T) (hTT : L.TT.int θ α / (81 * un) ≤ T * (4 + p))
    (hσ : σ ≤ mix L.sg L.sg' θ / (81000000 * un ^ 2)) : Cert K σ δ γ p a k X Z H :=
  Or.inl (soundS h hθ hθ1 hα hα1 hζ hζ1 hτ hτ1 hK hp hg hkc ek ea eZ eX ekc ehc hX hXa hZ hZb hcap hpow hTg hT hTT hσ)

end Leaf

end PowersFive.Low
