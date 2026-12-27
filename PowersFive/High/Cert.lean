import PowersFive.High.End

/-!
# From the two ends to a certificate

`Lin` for the exponents between the two ends: slopes, intercepts and bounds are interpolated linearly.
-/

namespace PowersFive.High

open Finset PowersFive.Dual

variable {x y t : ℝ} {G : Geo} {a ze th : ℝ}

/-! ## Types -/

/-- The types of `tys`, by number. -/
def tyF (n : ℕ) : Fin 4 → ℕ :=
  ![(tab.getD n (0, 0, 0, 0)).1, (tab.getD n (0, 0, 0, 0)).2.1, (tab.getD n (0, 0, 0, 0)).2.2.1, (tab.getD n (0, 0, 0, 0)).2.2.2]

def idx (τ : Fin 4 → ℕ) : ℕ := tys.idxOf τ

theorem tys_eq : tys = (List.range 35).map tyF := by decide +kernel
theorem idx_tyF : ∀ n < 35, idx (tyF n) = n := by decide +kernel
theorem mlts_eq : ∀ n < 35, mult (tyF n) = mlts.getD n 0 := by decide +kernel
theorem tab_sum : ∀ n < 35, (tab.getD n (0, 0, 0, 0)).1 + (tab.getD n (0, 0, 0, 0)).2.1 + (tab.getD n (0, 0, 0, 0)).2.2.1 + (tab.getD n (0, 0, 0, 0)).2.2.2 = 4 := by
  decide +kernel

/-- For each type of edges the entries of `Lam` in the edge identity: factor, number of the type, atom. -/
def etab : List (List (ℕ × ℕ × ℕ)) :=
  [[(5, 0, 3)], [(1, 0, 2), (4, 1, 3)], [(2, 1, 2), (3, 2, 3)], [(3, 2, 2), (2, 3, 3)], [(4, 3, 2), (1, 4, 3)], [(1, 0, 1), (4, 5, 3)],
    [(1, 1, 1), (1, 5, 2), (3, 6, 3)], [(1, 2, 1), (2, 6, 2), (2, 7, 3)], [(1, 3, 1), (3, 7, 2), (1, 8, 3)], [(1, 4, 1), (4, 8, 2)],
    [(2, 5, 1), (3, 9, 3)], [(2, 6, 1), (1, 9, 2), (2, 10, 3)], [(2, 7, 1), (2, 10, 2), (1, 11, 3)], [(2, 8, 1), (3, 11, 2)],
    [(3, 9, 1), (2, 12, 3)], [(3, 10, 1), (1, 12, 2), (1, 13, 3)], [(3, 11, 1), (2, 13, 2)], [(4, 12, 1), (1, 14, 3)], [(4, 13, 1), (1, 14, 2)],
    [(1, 0, 0), (4, 15, 3)], [(1, 1, 0), (1, 15, 2), (3, 16, 3)], [(1, 2, 0), (2, 16, 2), (2, 17, 3)], [(1, 3, 0), (3, 17, 2), (1, 18, 3)],
    [(1, 5, 0), (1, 15, 1), (3, 19, 3)], [(1, 6, 0), (1, 16, 1), (1, 19, 2), (2, 20, 3)], [(1, 7, 0), (1, 17, 1), (2, 20, 2), (1, 21, 3)],
    [(1, 8, 0), (1, 18, 1), (3, 21, 2)], [(1, 9, 0), (2, 19, 1), (2, 22, 3)], [(1, 10, 0), (2, 20, 1), (1, 22, 2), (1, 23, 3)],
    [(1, 11, 0), (2, 21, 1), (2, 23, 2)], [(1, 12, 0), (3, 22, 1), (1, 24, 3)], [(1, 13, 0), (3, 23, 1), (1, 24, 2)], [(2, 15, 0), (3, 25, 3)],
    [(2, 16, 0), (1, 25, 2), (2, 26, 3)], [(2, 17, 0), (2, 26, 2), (1, 27, 3)], [(2, 19, 0), (1, 25, 1), (2, 28, 3)],
    [(2, 20, 0), (1, 26, 1), (1, 28, 2), (1, 29, 3)], [(2, 21, 0), (1, 27, 1), (2, 29, 2)], [(2, 22, 0), (2, 28, 1), (1, 30, 3)],
    [(2, 23, 0), (2, 29, 1), (1, 30, 2)], [(3, 25, 0), (2, 31, 3)], [(3, 26, 0), (1, 31, 2), (1, 32, 3)], [(3, 28, 0), (1, 31, 1), (1, 33, 3)],
    [(3, 29, 0), (1, 32, 1), (1, 33, 2)], [(4, 31, 0), (1, 34, 3)]]

def lamZ (C : Con) (n i : ℕ) : ℤ := (C.Lam.getD n []).getD i 0

/-- The edge identities. -/
def edgeB (C : Con) : Bool := etab.all fun l => decide (0 ≤ (l.map fun q => (q.1 : ℤ) * lamZ C q.2.1 q.2.2).sum)

theorem etab_eq : etab = etys.map fun ε => ((List.finRange 4).filter fun i => ε i ≠ 0).map fun i => (ε i, idx (pred ε i), i.val) := by decide +kernel

theorem edge_sound {C : Con} (h : edgeB C = true) : ∀ ε ∈ etys, 0 ≤ ∑ i, (ε i : ℝ) * lamR C (idx (pred ε i)) i := by
  intro ε hε
  have h1 := List.all_eq_true.1 h (((List.finRange 4).filter fun i => ε i ≠ 0).map fun i => (ε i, idx (pred ε i), i.val))
    (by rw [etab_eq]; exact List.mem_map_of_mem (f := fun ε : Fin 4 → ℕ => ((List.finRange 4).filter fun i => ε i ≠ 0).map fun i => (ε i, idx (pred ε i), i.val)) hε)
  have h2 := of_decide_eq_true h1
  rw [List.map_map] at h2
  have h3 : ∀ l : List (Fin 4), ((l.filter fun i => ε i ≠ 0).map ((fun q : ℕ × ℕ × ℕ => (q.1 : ℤ) * lamZ C q.2.1 q.2.2) ∘ fun i => (ε i, idx (pred ε i), i.val))).sum =
      (l.map fun i => (ε i : ℤ) * lamZ C (idx (pred ε i)) i).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      by_cases h0 : ε i = 0
      · rw [List.filter_cons_of_neg (by simpa using h0), ih]; simp [h0]
      · rw [List.filter_cons_of_pos (by simpa using h0)]
        simp only [List.map_cons, List.sum_cons, ih]; rfl
  rw [h3] at h2
  have h4 : ∑ i, (ε i : ℝ) * lamR C (idx (pred ε i)) i = (((List.finRange 4).map fun i => (ε i : ℤ) * lamZ C (idx (pred ε i)) i).sum : ℤ) / 10 ^ 5 := by
    have h5 : ((List.finRange 4).map fun i => (ε i : ℤ) * lamZ C (idx (pred ε i)) i).sum = ∑ i, (ε i : ℤ) * lamZ C (idx (pred ε i)) i := by
      rw [← List.ofFn_eq_map, List.sum_ofFn]
    rw [h5]; push_cast; rw [sum_div]
    exact sum_congr rfl fun i _ => by unfold lamR lamZ; ring
  rw [h4]
  exact div_nonneg (by exact_mod_cast h2) (by norm_num)

/-! ## The multipliers -/

/-- The multipliers at one position. -/
noncomputable def mkD (C : Con) (a : ℝ) (M : ℕ → ℝ) : Mult 1 where
  wJ := C.wJ / 10 ^ 5
  mu := ![C.mu0 / 10 ^ 5, C.mu1 / 10 ^ 5, 0, 0]
  nu := fun _ => C.nu / 10 ^ 5
  om := fun _ => ![2 * (1 - a), 2 * (1 - a), a, a]
  Lam := fun τ i => lamR C (idx τ) i
  M := fun τ => M (idx τ)

/-- The three pieces. -/
noncomputable def pcs (a r1 m1 m2 ρ1 ρ2 : ℝ) : List Piece :=
  [⟨0, 1 - a, r1, 0, ρ1⟩, ⟨1 - a, 1 / 2, m1, (r1 - m1) * (1 - a), ρ2⟩, ⟨1 / 2, a, m2, (1 - m2) * a, 1⟩]

theorem flA_iff {n : ℕ} : flA (tab.getD n (0, 0, 0, 0)) = true ↔ inA (tyF n) := by
  unfold flA inA tyF
  rw [Nat.beq_eq]
  simp only [Matrix.cons_val]
  omega

theorem flN_iff {n : ℕ} : flN (tab.getD n (0, 0, 0, 0)) = true ↔ inN (tyF n) := by
  unfold flN inN tyF
  rw [Nat.beq_eq]
  simp only [Matrix.cons_val, Matrix.cons_val_one]
  omega

/-- From the condition of the checker to `Dom`. -/
theorem dom_of_PDn {C : Con} {kap X Z : ℝ} {E : Bool} {n : ℕ} (hn : n < 35) {al be rh q lo hi p : ℝ} {M : ℕ → ℝ} (h : PDn C kap X Z a E n al be q lo hi (M n))
    (h0 : q * C.mu0 = p * rh * C.mu0) (h1 : q * C.mu1 = p * rh * C.mu1) :
    Dom (mkD C a M) p a kap X Z (if E then 1 / 100 else 0) [] ⟨lo, hi, al, be, rh⟩ (tyF n) := by
  obtain ⟨x, x', y, z0, z1, z2, z3, hx, hx', hy, hz0, hz1, hz2, hz3, g0, g1, g2, g3, g⟩ := h
  have hs := tab_sum n hn
  have eA := flA_iff (n := n)
  have eN := flN_iff (n := n)
  have hi := idx_tyF n hn
  have hga : (if inA (tyF n) then (if E then (1 : ℝ) / 100 else 0) else 0) = gaR E (flA (tab.getD n (0, 0, 0, 0))) := by
    unfold gaR
    by_cases hA : inA (tyF n)
    · rw [ite_eq_left hA, eA.2 hA]; simp
    · have : flA (tab.getD n (0, 0, 0, 0)) = false := by rw [← Bool.not_eq_true, eA]; exact hA
      rw [ite_eq_right hA, this]; simp
  have hc : (mkD C a M).coef (tyF n) = (C.wJ + C.mu0 * (tab.getD n (0, 0, 0, 0)).1 + C.mu1 * (tab.getD n (0, 0, 0, 0)).2.1) / 10 ^ 5 := by
    simp [Mult.coef, mkD, Fin.sum_univ_four, tyF]; ring
  have hw : ∏ j, (mkD C a M).om 0 j ^ tyF n j =
      (2 * (1 - a)) ^ ((tab.getD n (0, 0, 0, 0)).1 + (tab.getD n (0, 0, 0, 0)).2.1) * a ^ (4 - ((tab.getD n (0, 0, 0, 0)).1 + (tab.getD n (0, 0, 0, 0)).2.1)) := by
    have : 4 - ((tab.getD n (0, 0, 0, 0)).1 + (tab.getD n (0, 0, 0, 0)).2.1) = (tab.getD n (0, 0, 0, 0)).2.2.1 + (tab.getD n (0, 0, 0, 0)).2.2.2 := by omega
    rw [this, pow_add, pow_add]
    simp [mkD, Fin.prod_univ_four, tyF]; ring
  have hl : ∀ i, (mkD C a M).lin (tyF n) i = lamR C n i - wtR C a ((tab.getD n (0, 0, 0, 0)).1 + (tab.getD n (0, 0, 0, 0)).2.1) * (mkD C a M).om 0 i := by
    intro i
    have : (mkD C a M).Lam (tyF n) i = lamR C n i := by change lamR C (idx (tyF n)) i = _; rw [hi]
    unfold Mult.lin
    rw [this, Fin.sum_univ_one, hw]
    unfold wtR
    have : (mkD C a M).nu 0 = C.nu / 10 ^ 5 := rfl
    rw [this]
  have hM : (mkD C a M).M (tyF n) = M n := by change M (idx (tyF n)) = _; rw [hi]
  have o0 : (mkD C a M).om 0 0 = 2 * (1 - a) := rfl
  have o1 : (mkD C a M).om 0 1 = 2 * (1 - a) := rfl
  have o2 : (mkD C a M).om 0 2 = a := rfl
  have o3 : (mkD C a M).om 0 3 = a := rfl
  have u0 : (mkD C a M).mu 0 = C.mu0 / 10 ^ 5 := rfl
  have u1 : (mkD C a M).mu 1 = C.mu1 / 10 ^ 5 := rfl
  have u2 : (mkD C a M).mu 2 = 0 := rfl
  have u3 : (mkD C a M).mu 3 = 0 := rfl
  refine ⟨x, x', y, fun _ => 0, ![z0, z1, z2, z3], hx, hx', hy, fun _ _ => le_rfl, fun i => ?_, fun i hf => ?_, ?_⟩
  · fin_cases i
    exacts [hz0, hz1, hz2, hz3]
  · unfold PowersFive.Dual.slope
    rw [hc, hl]
    simp only [List.map_nil, List.sum_nil, add_zero]
    fin_cases i
    · have a1 : flA (tab.getD n (0, 0, 0, 0)) = false := by rw [← Bool.not_eq_true, eA]; exact fun h => hf.1 ⟨h, Or.inl rfl⟩
      have a2 : flN (tab.getD n (0, 0, 0, 0)) = false := by rw [← Bool.not_eq_true, eN]; exact fun h => hf.2 ⟨h, Or.inl rfl⟩
      have := g0 ⟨a1, a2⟩
      simp only [Fin.zero_eta, Fin.isValue, o0, u0, side, Matrix.cons_val_zero, true_or, ite_true]
      rw [ite_eq_right (by rintro ⟨-, h | h⟩ <;> exact absurd h (by decide))]
      linear_combination this - h0 / 10 ^ 5
    · have a1 : flA (tab.getD n (0, 0, 0, 0)) = false := by rw [← Bool.not_eq_true, eA]; exact fun h => hf.1 ⟨h, Or.inr rfl⟩
      have := g1 a1
      rw [ite_eq_right (by rintro ⟨-, h | h⟩ <;> exact absurd h (by decide))]
      have s : side kap (⟨1, by decide⟩ : Fin 4) = kap := by unfold side; rw [ite_eq_left (by decide)]
      rw [s]
      change _ + p * rh * (mkD C a M).mu 1 + (lamR C n 1 - _ * (mkD C a M).om 0 1) - _ ≤ x - x' + y * kap + z1
      rw [o1, u1]
      linear_combination this - h1 / 10 ^ 5
    · have a2 : flN (tab.getD n (0, 0, 0, 0)) = false := by rw [← Bool.not_eq_true, eN]; exact fun h => hf.2 ⟨h, Or.inr rfl⟩
      have := g2 a2
      have e : (if inA (tyF n) ∧ ((⟨2, by decide⟩ : Fin 4) = 2 ∨ (⟨2, by decide⟩ : Fin 4) = 3) then (if E then (1 : ℝ) / 100 else 0) else 0) =
          gaR E (flA (tab.getD n (0, 0, 0, 0))) := by rw [← hga]; congr 1; simp
      rw [e]
      have s : side kap (⟨2, by decide⟩ : Fin 4) = 1 := by unfold side; rw [ite_eq_right (by decide)]
      rw [s]
      change _ + p * rh * (mkD C a M).mu 2 + (lamR C n 2 - _ * (mkD C a M).om 0 2) - _ ≤ x - x' + y * 1 + z2
      rw [o2, u2]
      linear_combination this
    · have := g3
      have e : (if inA (tyF n) ∧ ((⟨3, by decide⟩ : Fin 4) = 2 ∨ (⟨3, by decide⟩ : Fin 4) = 3) then (if E then (1 : ℝ) / 100 else 0) else 0) =
          gaR E (flA (tab.getD n (0, 0, 0, 0))) := by rw [← hga]; congr 1; simp
      rw [e]
      have s : side kap (⟨3, by decide⟩ : Fin 4) = 1 := by unfold side; rw [ite_eq_right (by decide)]
      rw [s]
      change _ + p * rh * (mkD C a M).mu 3 + (lamR C n 3 - _ * (mkD C a M).om 0 3) - _ ≤ x - x' + y * 1 + z3
      rw [o3, u3]
      linear_combination this
  · rw [hc, hM]
    have e : (if inA (tyF n) then (if E then (1 : ℝ) / 100 else 0) * (1 - a) else 0) = gaR E (flA (tab.getD n (0, 0, 0, 0))) * (1 - a) := by
      rw [← hga]; split_ifs <;> ring
    rw [e]
    simp only [List.map_nil, List.sum_nil, add_zero, Fin.sum_univ_four, atoms, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination g

/-! ## The right side -/

theorem hsum_comb (U0 U1 U2 U3 v : ℝ) (M M' : ℕ → ℝ) :
    hsum U0 U1 U2 U3 (fun n => (1 - v) * M n + v * M' n) = (1 - v) * hsum U0 U1 U2 U3 M + v * hsum U0 U1 U2 U3 M' := by
  unfold hsum
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_add]
  congr 1
  exact List.map_congr_left fun n _ => by ring

theorem rhs_eq (C : Con) (X Z : ℝ) (M : ℕ → ℝ) :
    (mkD C a M).rhs a X Z = hsum X (a - X) Z (1 - a - Z) M + 40 / 81 * (C.nu / 10 ^ 5 * (3 * (a * (1 - a))) ^ 5) := by
  have e1 : (mkD C a M).nu 0 = C.nu / 10 ^ 5 := rfl
  have e2 : ∑ i, (mkD C a M).om 0 i * atoms a X Z i = 3 * (a * (1 - a)) := by
    simp only [mkD, atoms, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have e3 : (tys.map fun τ => (mult τ : ℝ) * (∏ i, atoms a X Z i ^ τ i) * (mkD C a M).M τ).sum = hsum X (a - X) Z (1 - a - Z) M := by
    unfold hsum
    rw [tys_eq, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun n hn => ?_)
    have hn' := List.mem_range.1 hn
    have hM : (mkD C a M).M (tyF n) = M n := by change M (idx (tyF n)) = _; rw [idx_tyF n hn']
    change (mult (tyF n) : ℝ) * (∏ i, atoms a X Z i ^ tyF n i) * (mkD C a M).M (tyF n) = _
    rw [hM, mlts_eq n hn', Fin.prod_univ_four]
    simp only [atoms, tyF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  unfold Mult.rhs
  rw [e3, Fin.sum_univ_one, e1, e2]

theorem den_eq (C : Con) (X Z p : ℝ) (M : ℕ → ℝ) :
    (mkD C a M).den p a X Z = C.wJ / 10 ^ 5 + (4 + p) * (C.mu0 / 10 ^ 5 * X + C.mu1 / 10 ^ 5 * (a - X)) := by
  simp only [Mult.den, mkD, atoms, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-! ## Both ends -/

theorem PDn.comb {C : Con} {kap X Z v al be rh al' be' rh' lo hi M M' : ℝ} {E : Bool} {n : ℕ} (h : PDn C kap X Z a E n al be rh lo hi M)
    (h' : PDn C kap X Z a E n al' be' rh' lo hi M') (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    PDn C kap X Z a E n ((1 - v) * al + v * al') ((1 - v) * be + v * be') ((1 - v) * rh + v * rh') lo hi ((1 - v) * M + v * M') := PD.comb h h' h0 h1

theorem lin_of_ends {C : Con} (hC : C.Ok) (he : edgeB C = true) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {kap X Z v p P P' r1 m1 m2 r1' m1' m2' ρ1 ρ2 : ℝ} {E : Bool} {M M' : ℕ → ℝ}
    (h : ∀ n < 35, PD3 C kap X Z a E n P r1 m1 m2 ρ1 ρ2 (M n)) (h' : ∀ n < 35, PD3 C kap X Z a E n P' r1' m1' m2' ρ1 ρ2 (M' n)) (h0 : 0 ≤ v) (h1 : v ≤ 1)
    (hp : p = (1 - v) * P + v * P' ∨ (C.mu0 = 0 ∧ C.mu1 = 0)) :
    Lin (mkD C a fun n => (1 - v) * M n + v * M' n) 11 p a kap X Z (if E then 1 / 100 else 0) []
      (pcs a ((1 - v) * r1 + v * r1') ((1 - v) * m1 + v * m1') ((1 - v) * m2 + v * m2') ρ1 ρ2) := by
  have hb {m : ℕ} (hm : m ≤ 2 ^ 20) : (m : ℝ) / 10 ^ 5 ≤ 11 := by
    have : (m : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hm
    rw [div_le_iff₀ (by norm_num)]; linarith
  refine ⟨by simp only [mkD]; positivity, hb hC.wJ, fun i => ?_, fun i => ?_, fun _ => by simp only [mkD]; positivity, fun _ i => ?_, edge_sound he, fun τ hτ l hl => ?_⟩
  · fin_cases i <;> simp [mkD] <;> positivity
  · fin_cases i
    exacts [hb hC.mu0, hb hC.mu1, by simp [mkD], by simp [mkD]]
  · have : 0 ≤ 2 * (1 - a) := by linarith
    fin_cases i
    exacts [this, this, ha0, ha0]
  · rw [tys_eq, List.mem_map] at hτ
    obtain ⟨n, hn, rfl⟩ := hτ
    have hn := List.mem_range.1 hn
    obtain ⟨p0, p1, p2⟩ := h n hn
    obtain ⟨q0, q1, q2⟩ := h' n hn
    have e (ρ : ℝ) : ((1 - v) * (P * ρ) + v * (P' * ρ)) * C.mu0 = p * ρ * C.mu0 ∧ ((1 - v) * (P * ρ) + v * (P' * ρ)) * C.mu1 = p * ρ * C.mu1 := by
      rcases hp with rfl | ⟨h3, h4⟩
      · constructor <;> ring
      · simp [h3, h4]
    simp only [pcs, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · have := p0.comb q0 h0 h1
      rw [mul_zero, mul_zero, add_zero] at this
      exact dom_of_PDn hn (M := fun n => (1 - v) * M n + v * M' n) this (e ρ1).1 (e ρ1).2
    · have := p1.comb q1 h0 h1
      rw [show (1 - v) * ((r1 - m1) * (1 - a)) + v * ((r1' - m1') * (1 - a)) = ((1 - v) * r1 + v * r1' - ((1 - v) * m1 + v * m1')) * (1 - a) by ring] at this
      exact dom_of_PDn hn (M := fun n => (1 - v) * M n + v * M' n) this (e ρ2).1 (e ρ2).2
    · have := p2.comb q2 h0 h1
      rw [show (1 - v) * ((1 - m2) * a) + v * ((1 - m2') * a) = (1 - ((1 - v) * m2 + v * m2')) * a by ring] at this
      exact dom_of_PDn hn (M := fun n => (1 - v) * M n + v * M' n) this (e 1).1 (e 1).2

end PowersFive.High
