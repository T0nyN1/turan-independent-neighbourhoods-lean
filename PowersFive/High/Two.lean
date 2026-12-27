import PowersFive.High.Row

/-!
# Several slopes

A second or later selection of `Cover`: slope `k / 1000`, and the half plane `kc / 1000 x + y ≤ hc` from the selection before. Its multiplier is one number `W n / 10 ^ 5`
for each type `n`, the same on all three pieces. So it can be moved into `Lam` and into the bound `M` (`dom_mkW`): the matrix `Lam` of `Con` is the one of the
certificate minus `o / 10 ^ 5` and minus the half-plane multiplier, and the conditions for the maxima are the same as in `Dom.lean`. What changes is the edge
identities (`edgeW`) and the bounds in the final inequality (`MsW`). The first selection uses the format of `Row.lean`.
-/

namespace PowersFive.High

open Finset PowersFive.Dual Powers

/-! ## Computation -/

/-- The half plane `kc / 1000 x + y ≤ kc / 1000 a + (1 - kc / 1000) d / 10 ^ 6`, and its multipliers in units of `10 ^ (-5)`. -/
structure HP where
  kc : ℕ
  d : ℕ
  W : List ℕ

def hcN (h : HP) (G : Geo) : ℕ := Nat.add (ml h.kc G.a) (ln ((1000 - h.kc) * h.d) ((1000 - h.kc) * h.d))
def hqN (h : HP) (G : Geo) : ℕ := ml (ml (10 ^ 27 * G.D) b5) (ml (hcN h G) G.q0)
def cell4 (z : ℕ) : T2 := [[z, z], [z, z]]

def MsW (h : HP) (E : Bool) (C : Con) (G : Geo) (R : End) (rh1 rh2 c n : ℕ) : T2 := aT (Ms E C G R rh1 rh2 c n) (cell4 (ml (h.W.getD n 0) (hqN h G)))

def finW (o : ℕ) (h : HP) (E : Bool) (C : Con) (G : Geo) (R : End) (rh1 rh2 c : ℕ) : Bool :=
  nnT (aT (aT (if E then lfE C G R else lfS C G R) (nT (cst o G))) (nT (aT (edg C G) (sm 81 (horner (u0 G) (u1 G) (u2 G) (u3 G) (MsW h E C G R rh1 rh2 c))))))

def edgeW (o : ℕ) (h : HP) (C : Con) : Bool :=
  etab.all fun l => decide (0 ≤ (l.map fun q => (q.1 : ℤ) * (1000 * lamZ C q.2.1 q.2.2 + ((h.W.getD q.2.1 0 * (if q.2.2 < 2 then h.kc else 1000) : ℕ) : ℤ))).sum + 5000 * o)

def HP.ok (h : HP) : Bool := Nat.ble h.kc 1000 && Nat.ble h.d 1000000 && h.W.all fun w => Nat.ble w 16777216

def conW (o : ℕ) (h : HP) (E : Bool) (C : Con) : Bool :=
  Nat.ble C.wJ 1048576 && Nat.ble C.mu0 1048576 && Nat.ble C.mu1 1048576 && Nat.ble C.nu 16777216 && C.Lam.all (fun l => l.all fun x => Nat.ble x.natAbs 16777216) &&
    edgeW o h C && (!E || (Nat.ble 100000 C.wJ && Nat.beq C.mu0 0 && Nat.beq C.mu1 0)) && Nat.ble o 1048576 && h.ok

def leafW (o : ℕ) (h : HP) (E : Bool) (C : Con) (k P0 P1 : ℕ) (B : Box) (d : LDat) (c0 c1 : ℕ) : Bool :=
  boxB k B && powB E P0 P1 B d && finW o h E C (mkGeo k B) (mkEnd P0 d.E0) (lp d.E0.r1) (lp d.E0.r2) c0 &&
    finW o h E C (mkGeo k B) (mkEnd P1 d.E1) (lp d.E0.r1) (lp d.E0.r2) c1

/-- No position in the box satisfies the inequality of the half plane. -/
def skipB (h : HP) (k : ℕ) (B : Box) : Bool :=
  Nat.blt (1024 * 1024 * k * (1000 - h.kc) * h.d) (B.z0 * (1000000 - B.A1) * (1024 * k * (1000 - h.kc) - h.kc * B.v1 * (1000 - k)))

/-! ## The certificate -/

structure HP.Ok (h : HP) : Prop where
  kc : h.kc ≤ 1000
  d : h.d ≤ 1000000
  W : ∀ n, h.W.getD n 0 ≤ 2 ^ 24

theorem HP.ok_of {h : HP} (hh : h.ok = true) : h.Ok := by
  simp only [HP.ok, Bool.and_eq_true] at hh
  refine ⟨Nat.le_of_ble_eq_true hh.1.1, Nat.le_of_ble_eq_true hh.1.2, fun n => ?_⟩
  by_cases hn : n < h.W.length
  · rw [List.getD_eq_getElem _ _ hn]; exact Nat.le_of_ble_eq_true (List.all_eq_true.1 hh.2 _ (List.getElem_mem hn))
  · rw [List.getD_eq_default _ _ (not_lt.1 hn)]; exact Nat.zero_le _

noncomputable def wR (h : HP) (n : ℕ) : ℝ := (h.W.getD n 0 : ℕ) / 10 ^ 5
noncomputable def hcR (h : HP) (a : ℝ) : ℝ := h.kc / 1000 * a + (1 - h.kc / 1000) * (h.d / 10 ^ 6)

theorem wR_nonneg (h : HP) (n : ℕ) : 0 ≤ wR h n := by unfold wR; positivity

/-- The multipliers at one position. `M` are the bounds without the half plane. -/
noncomputable def mkW (o : ℕ) (h : HP) (C : Con) (a : ℝ) (M : ℕ → ℝ) : Mult 2 where
  wJ := C.wJ / 10 ^ 5
  mu := ![C.mu0 / 10 ^ 5, C.mu1 / 10 ^ 5, 0, 0]
  nu := ![C.nu / 10 ^ 5, o / 10 ^ 5]
  om := ![![2 * (1 - a), 2 * (1 - a), a, a], fun _ => 1]
  Lam := fun τ i => lamR C (idx τ) i + o / 10 ^ 5 + wR h (idx τ) * side (h.kc / 1000) i
  M := fun τ => M (idx τ) + wR h (idx τ) * hcR h a

variable {a : ℝ}

theorem denW_eq (o : ℕ) (h : HP) (C : Con) (X Z p : ℝ) (M : ℕ → ℝ) :
    (mkW o h C a M).den p a X Z = C.wJ / 10 ^ 5 + (4 + p) * (C.mu0 / 10 ^ 5 * X + C.mu1 / 10 ^ 5 * (a - X)) := den_eq C X Z p M

theorem rhsW_eq (o : ℕ) (h : HP) (C : Con) (X Z : ℝ) (M : ℕ → ℝ) :
    (mkW o h C a M).rhs a X Z = hsum X (a - X) Z (1 - a - Z) (fun n => M n + wR h n * hcR h a) + 40 / 81 * (C.nu / 10 ^ 5 * (3 * (a * (1 - a))) ^ 5) + 40 / 81 * (o / 10 ^ 5) :=
  rhsO_eq o C X Z fun n => M n + wR h n * hcR h a

theorem hsum_combW (h : HP) (U0 U1 U2 U3 v : ℝ) (M M' : ℕ → ℝ) :
    hsum U0 U1 U2 U3 (fun n => (1 - v) * M n + v * M' n + wR h n * hcR h a) =
      (1 - v) * hsum U0 U1 U2 U3 (fun n => M n + wR h n * hcR h a) + v * hsum U0 U1 U2 U3 (fun n => M' n + wR h n * hcR h a) := by
  rw [← hsum_comb]; congr 1; funext n; ring

/-- The multiplier of the half plane is moved into `Lam` and `M`. -/
theorem dom_mkW {o n : ℕ} (hn : n < 35) {h1p : HP} (_hh : h1p.Ok) {C : Con} {M : ℕ → ℝ} {p kap X Z γ : ℝ} {l : Piece} (h : Dom (mkD C a M) p a kap X Z γ [] l (tyF n)) :
    Dom (mkW o h1p C a M) p a kap X Z γ [(h1p.kc / 1000, hcR h1p a)] l (tyF n) := by
  have hi := idx_tyF n hn
  have e1 : (mkW o h1p C a M).coef (tyF n) = (mkD C a M).coef (tyF n) := rfl
  have e2 : (mkW o h1p C a M).M (tyF n) = (mkD C a M).M (tyF n) + wR h1p n * hcR h1p a := by
    change M (idx (tyF n)) + wR h1p (idx (tyF n)) * _ = M (idx (tyF n)) + _; rw [hi]
  have e3 : ∀ i, (mkW o h1p C a M).lin (tyF n) i = (mkD C a M).lin (tyF n) i + wR h1p n * side (h1p.kc / 1000) i := by
    intro i
    unfold Mult.lin
    rw [Fin.sum_univ_two, Fin.sum_univ_one]
    have f1 : (mkW o h1p C a M).Lam (tyF n) i = (mkD C a M).Lam (tyF n) i + o / 10 ^ 5 + wR h1p n * side (h1p.kc / 1000) i := by
      change lamR C (idx (tyF n)) i + _ + wR h1p (idx (tyF n)) * _ = lamR C (idx (tyF n)) i + _ + _; rw [hi]
    have f2 : (mkW o h1p C a M).nu 0 = (mkD C a M).nu 0 := rfl
    have f3 : (mkW o h1p C a M).om 0 = (mkD C a M).om 0 := rfl
    have f4 : (mkW o h1p C a M).nu 1 = o / 10 ^ 5 := rfl
    have f5 : (mkW o h1p C a M).om 1 = fun _ => 1 := rfl
    rw [f1, f2, f3, f4, f5]; simp only [one_pow, prod_const_one, mul_one]; ring
  have e4 : ∀ i, PowersFive.Dual.slope (mkW o h1p C a M) p γ l (tyF n) i = PowersFive.Dual.slope (mkD C a M) p γ l (tyF n) i + wR h1p n * side (h1p.kc / 1000) i := by
    intro i
    unfold PowersFive.Dual.slope
    have : (mkW o h1p C a M).mu i = (mkD C a M).mu i := rfl
    rw [e1, e3, this]; ring
  obtain ⟨x, x', y, w, z, hx, hx', hy, _, hz, g1, g2⟩ := h
  simp only [List.map_nil, List.sum_nil, add_zero] at g1 g2
  refine ⟨x, x', y, fun _ => wR h1p n, z, hx, hx', hy, fun _ _ => wR_nonneg _ _, hz, fun i hf => ?_, ?_⟩
  · rw [e4]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linarith [g1 i hf]
  · rw [e1, e2]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linarith

theorem edgeW_sound {o : ℕ} {h1p : HP} {C : Con} (h : edgeW o h1p C = true) :
    ∀ ε ∈ etys, 0 ≤ ∑ i, (ε i : ℝ) * (lamR C (idx (pred ε i)) i + o / 10 ^ 5 + wR h1p (idx (pred ε i)) * side (h1p.kc / 1000) i) := by
  intro ε hε
  have h1 := List.all_eq_true.1 h (((List.finRange 4).filter fun i => ε i ≠ 0).map fun i => (ε i, idx (pred ε i), i.val))
    (by rw [etab_eq]; exact List.mem_map_of_mem (f := fun ε : Fin 4 → ℕ => ((List.finRange 4).filter fun i => ε i ≠ 0).map fun i => (ε i, idx (pred ε i), i.val)) hε)
  have h2 := of_decide_eq_true h1
  rw [List.map_map] at h2
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ → ℤ, g = fun n i => 1000 * lamZ C n i + ((h1p.W.getD n 0 * (if i < 2 then h1p.kc else 1000) : ℕ) : ℤ) := ⟨_, rfl⟩
  have h3 : ∀ l : List (Fin 4), ((l.filter fun i => ε i ≠ 0).map ((fun q : ℕ × ℕ × ℕ => (q.1 : ℤ) * g q.2.1 q.2.2) ∘ fun i => (ε i, idx (pred ε i), i.val))).sum =
      (l.map fun i => (ε i : ℤ) * g (idx (pred ε i)) i).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      by_cases h0 : ε i = 0
      · rw [List.filter_cons_of_neg (by simpa using h0), ih]; simp [h0]
      · rw [List.filter_cons_of_pos (by simpa using h0)]
        simp only [List.map_cons, List.sum_cons, ih]; rfl
  have h3' := h3 (List.finRange 4)
  rw [hg] at h3'
  rw [h3', ← hg] at h2
  have h5 : ((List.finRange 4).map fun i => (ε i : ℤ) * g (idx (pred ε i)) i).sum = ∑ i, (ε i : ℤ) * g (idx (pred ε i)) i := by
    rw [← List.ofFn_eq_map, List.sum_ofFn]
  rw [h5] at h2
  have h6 : (0 : ℝ) ≤ ∑ i, (ε i : ℝ) * (g (idx (pred ε i)) i : ℤ) + 5000 * o := by exact_mod_cast h2
  have h7 : ∑ i, (ε i : ℝ) = 5 := by exact_mod_cast ety_sum ε hε
  have h4 : ∑ i, (ε i : ℝ) * (lamR C (idx (pred ε i)) i + o / 10 ^ 5 + wR h1p (idx (pred ε i)) * side (h1p.kc / 1000) i) =
      (∑ i, (ε i : ℝ) * (g (idx (pred ε i)) i : ℤ) + 5000 * o) / 10 ^ 8 := by
    rw [show (5000 : ℝ) * o = (∑ i, (ε i : ℝ)) * (1000 * o) by rw [h7]; ring, sum_mul, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun i _ => ?_
    have hs : side ((h1p.kc : ℝ) / 1000) i = ((if (i : ℕ) < 2 then h1p.kc else 1000 : ℕ) : ℝ) / 1000 := by
      fin_cases i <;> simp [side]
    rw [hg, hs]
    unfold lamR lamZ wR
    push_cast
    ring
  rw [h4]
  exact div_nonneg h6 (by norm_num)

theorem linW_of_ends {C : Con} (hC : C.Ok) {o : ℕ} {h1p : HP} (hh : h1p.Ok) (he : edgeW o h1p C = true) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {kap X Z v p P P' r1 m1 m2 r1' m1' m2' ρ1 ρ2 : ℝ} {E : Bool} {M M' : ℕ → ℝ}
    (h : ∀ n < 35, PD3 C kap X Z a E n P r1 m1 m2 ρ1 ρ2 (M n)) (h' : ∀ n < 35, PD3 C kap X Z a E n P' r1' m1' m2' ρ1 ρ2 (M' n)) (h0 : 0 ≤ v) (h1 : v ≤ 1)
    (hp : p = (1 - v) * P + v * P' ∨ (C.mu0 = 0 ∧ C.mu1 = 0)) :
    Lin (mkW o h1p C a fun n => (1 - v) * M n + v * M' n) 11 p a kap X Z (if E then 1 / 100 else 0) [(h1p.kc / 1000, hcR h1p a)]
      (pcs a ((1 - v) * r1 + v * r1') ((1 - v) * m1 + v * m1') ((1 - v) * m2 + v * m2') ρ1 ρ2) := by
  have hb {m : ℕ} (hm : m ≤ 2 ^ 20) : (m : ℝ) / 10 ^ 5 ≤ 11 := by
    have : (m : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hm
    rw [div_le_iff₀ (by norm_num)]; linarith
  refine ⟨by simp only [mkW]; positivity, hb hC.wJ, fun i => ?_, fun i => ?_, fun k => ?_, fun k i => ?_, edgeW_sound he, fun τ hτ l hl => ?_⟩
  · fin_cases i <;> simp [mkW] <;> positivity
  · fin_cases i
    exacts [hb hC.mu0, hb hC.mu1, by simp [mkW], by simp [mkW]]
  · fin_cases k <;> simp [mkW] <;> positivity
  · have : 0 ≤ 2 * (1 - a) := by linarith
    fin_cases k
    · fin_cases i
      exacts [this, this, ha0, ha0]
    · exact zero_le_one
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
      refine dom_mkW hn hh (dom_of_PDn hn (M := fun n => (1 - v) * M n + v * M' n) this (e ρ1).1 (e ρ1).2)
    · have := p1.comb q1 h0 h1
      rw [show (1 - v) * ((r1 - m1) * (1 - a)) + v * ((r1' - m1') * (1 - a)) = ((1 - v) * r1 + v * r1' - ((1 - v) * m1 + v * m1')) * (1 - a) by ring] at this
      refine dom_mkW hn hh (dom_of_PDn hn (M := fun n => (1 - v) * M n + v * M' n) this (e ρ2).1 (e ρ2).2)
    · have := p2.comb q2 h0 h1
      rw [show (1 - v) * ((1 - m2) * a) + v * ((1 - m2') * a) = (1 - ((1 - v) * m2 + v * m2')) * a by ring] at this
      refine dom_mkW hn hh (dom_of_PDn hn (M := fun n => (1 - v) * M n + v * M' n) this (e 1).1 (e 1).2)

/-! ## The final inequality at one end -/

section

set_option exponentiation.threshold 600

attribute [local irreducible] Wm H H1 ml ng sb ps mx nn ln iz b1 b4 b5 b8 b10

variable {x y t : ℝ} {G : Geo} {ze th : ℝ}

/-- `horner_sound` with one more bit. -/
theorem hornerW_sound {u0 u1 u2 u3 : T2} {U0 U1 U2 U3 : ℝ} (h0 : Qk x y t 55 1 u0 U0) (h1 : Qk x y t 55 1 u1 U1) (h2 : Qk x y t 55 1 u2 U2) (h3 : Qk x y t 55 1 u3 U3)
    {M : ℕ → T2} {m' : ℕ → ℝ} (hM : ∀ n < 35, Qk x y t 235 6 (M n) (m' n)) : Qk x y t 468 10 (horner u0 u1 u2 u3 M) (hsum U0 U1 U2 U3 m') := by
  have m (n : ℕ) (hn : n < 35 := by norm_num) : Qk x y t 240 6 (M n) (m' n) := (hM n hn).mono (by norm_num) le_rfl
  have s (c n : ℕ) (hc : c ≤ 2 ^ 5) (hn : n < 35 := by norm_num) : Qk x y t 240 6 (sm c (M n)) (c * m' n) := Qk.sm hc (hM n hn)
  have c1 {e d : ℕ} {a0 : T2} {r0 : ℝ} (g0 : Qk x y t e d a0 r0) : Qk x y t (e + 57) (d + 1) (mT a0 u0) (r0 * U0) := (g0.mul h0).mono (by omega) le_rfl
  have c2 {e d : ℕ} {a0 a1 : T2} {r0 r1 : ℝ} (g0 : Qk x y t e d a0 r0) (g1 : Qk x y t e d a1 r1) :
      Qk x y t (e + 57) (d + 1) (aT (mT a0 u0) (mT a1 u1)) (r0 * U0 + r1 * U1) := ((g0.mul h0).add (g1.mul h1)).mono (by omega) le_rfl
  have c3 {e d : ℕ} {a0 a1 a2 : T2} {r0 r1 r2 : ℝ} (g0 : Qk x y t e d a0 r0) (g1 : Qk x y t e d a1 r1) (g2 : Qk x y t e d a2 r2) :
      Qk x y t (e + 57) (d + 1) (aT (mT a0 u0) (aT (mT a1 u1) (mT a2 u2))) (r0 * U0 + (r1 * U1 + r2 * U2)) :=
    ((g0.mul h0).mono (by omega) le_rfl).add ((g1.mul h1).add (g2.mul h2))
  have c4 {e d : ℕ} {a0 a1 a2 a3 : T2} {r0 r1 r2 r3 : ℝ} (g0 : Qk x y t e d a0 r0) (g1 : Qk x y t e d a1 r1) (g2 : Qk x y t e d a2 r2) (g3 : Qk x y t e d a3 r3) :
      Qk x y t (e + 57) (d + 1) (aT (aT (mT a0 u0) (mT a1 u1)) (aT (mT a2 u2) (mT a3 u3))) (r0 * U0 + r1 * U1 + (r2 * U2 + r3 * U3)) :=
    ((g0.mul h0).add (g1.mul h1)).add ((g2.mul h2).add (g3.mul h3))
  have q0003 := c4 (s 4 15 (by norm_num)) (s 4 5 (by norm_num)) (s 4 1 (by norm_num)) (m 0)
  have q0012 := c3 (s 12 16 (by norm_num)) (s 12 6 (by norm_num)) (s 6 2 (by norm_num))
  have q0021 := c3 (s 12 17 (by norm_num)) (s 12 7 (by norm_num)) (s 4 3 (by norm_num))
  have q0030 := c3 (s 4 18 (by norm_num)) (s 4 8 (by norm_num)) (m 4)
  have q0102 := c2 (s 12 19 (by norm_num)) (s 6 9 (by norm_num))
  have q0111 := c2 (s 24 20 (by norm_num)) (s 12 10 (by norm_num))
  have q0120 := c2 (s 12 21 (by norm_num)) (s 6 11 (by norm_num))
  have q0201 := c2 (s 12 22 (by norm_num)) (s 4 12 (by norm_num))
  have q0210 := c2 (s 12 23 (by norm_num)) (s 4 13 (by norm_num))
  have q0300 := c2 (s 4 24 (by norm_num)) (m 14)
  have q1002 := c1 (s 6 25 (by norm_num))
  have q1011 := c1 (s 12 26 (by norm_num))
  have q1020 := c1 (s 6 27 (by norm_num))
  have q1101 := c1 (s 12 28 (by norm_num))
  have q1110 := c1 (s 12 29 (by norm_num))
  have q1200 := c1 (s 6 30 (by norm_num))
  have q2001 := c1 (s 4 31 (by norm_num))
  have q2010 := c1 (s 4 32 (by norm_num))
  have q2100 := c1 (s 4 33 (by norm_num))
  have q3000 := c1 (m 34)
  have q0002 := c4 q1002 q0102 q0012 q0003
  have q0011 := c3 q1011 q0111 q0021
  have q0020 := c3 q1020 q0120 q0030
  have q0101 := c2 q1101 q0201
  have q0110 := c2 q1110 q0210
  have q0200 := c2 q1200 q0300
  have q1001 := c1 q2001
  have q1010 := c1 q2010
  have q1100 := c1 q2100
  have q2000 := c1 q3000
  have q0001 := c4 q1001 q0101 q0011 q0002
  have q0010 := c3 q1010 q0110 q0020
  have q0100 := c2 q1100 q0200
  have q1000 := c1 q2000
  have q0000 := c4 q1000 q0100 q0010 q0001
  have hE : List.range 35 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] := by decide
  refine q0000.eq ?_
  unfold hsum
  rw [hE]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tab, mlts, List.getD_cons_zero, List.getD_cons_succ]
  push_cast
  ring


theorem hcN_Pk (h : Env G x y t a ze th) {h1p : HP} (hh : h1p.Ok) : Pk t 32 1 (hcN h1p G) (10 ^ 9 * (1 + t) * hcR h1p a) := by
  have hk : h1p.kc ≤ 2 ^ 10 := hh.kc.trans (by norm_num)
  have hd : (1000 - h1p.kc) * h1p.d ≤ 2 ^ 30 := (Nat.mul_le_mul (Nat.sub_le _ _) hh.d).trans (by norm_num)
  have h1 := ((Pk.const (t := t) hk).mul h.ha).mono (e' := 31) (d' := 1) (by norm_num) (by norm_num)
  have h2 : Pk t 31 1 (ln ((1000 - h1p.kc) * h1p.d) ((1000 - h1p.kc) * h1p.d)) _ := Pk.ln (t := t) (by omega)
  refine (h1.add h2).eq ?_
  have e : ((1000 - h1p.kc : ℕ) : ℝ) = 1000 - h1p.kc := by rw [Nat.cast_sub hh.kc]; norm_num
  unfold hcR
  rw [Nat.cast_mul, e]
  field_simp
  ring

theorem hqN_Pk (h : Env G x y t a ze th) {h1p : HP} (hh : h1p.Ok) {n : ℕ} :
    Pk t 230 6 (ml (h1p.W.getD n 0) (hqN h1p G)) (10 ^ 27 * G.D * (1 + t) ^ 5 * (10 ^ 9 * (1 + t) * hcR h1p a * (G.k * 2 ^ 20)) * (h1p.W.getD n 0 : ℕ)) := by
  have hD : 10 ^ 27 * G.D ≤ 2 ^ 121 := (Nat.mul_le_mul_left _ h.D_le).trans (by norm_num)
  have hq : (G.q0 : ℝ) = G.k * 2 ^ 20 := by rw [h.hq]; push_cast; ring
  have h1 := (Pk.const (t := t) (hh.W n)).mul (((Pk.const (t := t) hD).mul b5_Pk).mul ((hcN_Pk h hh).mul (Pk.const (t := t) h.q_le)))
  refine (h1.mono (by norm_num) (by norm_num)).eq ?_
  rw [hq]; push_cast; ring

theorem MsW_sound (h : Env G x y t a ze th) {h1p : HP} (hh : h1p.Ok) {E : Bool} {C : Con} {R : End} {rh1 rh2 c n : ℕ} {M : ℝ} (_hn : n < 35)
    (hM : Qk x y t 234 6 (Ms E C G R rh1 rh2 c n) (K6 G x y t * M)) :
    Qk x y t 235 6 (MsW h1p E C G R rh1 rh2 c n) (K6 G x y t * (M + wR h1p n * hcR h1p a)) := by
  refine (hM.add ((box4 (x := x) (y := y) (hqN_Pk h hh (n := n))).mono (e' := 234) (d' := 6) (by norm_num) le_rfl)).eq ?_
  unfold K6 V5 wR
  ring

theorem finW_sound (h : Env G x y t a ze th) {C : Con} (hC : C.Ok) {R : End} {r1 m1 m2 T ρ1 ρ2 : ℝ} (hR : EndOk t R r1 m1 m2 T) {rh1 rh2 : ℕ}
    (h1 : Pk t 23 1 rh1 (10 ^ 6 * (1 + t) * ρ1)) (h2 : Pk t 23 1 rh2 (10 ^ 6 * (1 + t) * ρ2)) {o : ℕ} (ho : o ≤ 2 ^ 20) {h1p : HP} (hh : h1p.Ok) (E : Bool) (c : ℕ) (hf : finW o h1p E C G R rh1 rh2 c = true) :
    ∃ M : ℕ → ℝ, (∀ n < 35, PD3 C (G.k / 1000) (a - th * (ze * (1 - a))) (ze * (1 - a)) a E n (R.P / 100) r1 m1 m2 ρ1 ρ2 (M n)) ∧
      hsum (a - th * (ze * (1 - a))) (th * (ze * (1 - a))) (ze * (1 - a)) (1 - a - ze * (1 - a)) (fun n => M n + wR h1p n * hcR h1p a) + 40 / 81 * (C.nu / 10 ^ 5 * (3 * (a * (1 - a))) ^ 5) + 40 / 81 * (o / 10 ^ 5) ≤
        if E then Dual.Ftar a r1 * (C.wJ / 10 ^ 5) else
          T * (C.wJ / 10 ^ 5 + (4 + R.P / 100) * (C.mu0 / 10 ^ 5 * (a - th * (ze * (1 - a))) + C.mu1 / 10 ^ 5 * (th * (ze * (1 - a))))) - 1 / 10 ^ 5 := by
  have hM := fun (n : ℕ) (hn : n < 35) => Ms_sound h hC hR h1 h2 E c n hn
  have hFu : 0 < Fu G x y t := Fu_pos h
  choose! M hM1 hM2 using hM
  obtain ⟨e0, e1, e2, e3⟩ := u_sound h
  refine ⟨M, hM2, ?_⟩
  have hH := hornerW_sound e0 e1 e2 e3 (fun n hn => MsW_sound h hh hn (hM1 n hn))
  have hs : hsum (Su G x y t * (a - th * (ze * (1 - a)))) (Su G x y t * (th * (ze * (1 - a)))) (Su G x y t * (ze * (1 - a))) (Su G x y t * (1 - a - ze * (1 - a)))
      (fun n => K6 G x y t * (M n + wR h1p n * hcR h1p a)) = Su G x y t ^ 4 * K6 G x y t *
        hsum (a - th * (ze * (1 - a))) (th * (ze * (1 - a))) (ze * (1 - a)) (1 - a - ze * (1 - a)) (fun n => M n + wR h1p n * hcR h1p a) := by
    unfold hsum
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun n hn => ?_
    have hd : ∀ n < 35, (tab.getD n (0, 0, 0, 0)).1 + (tab.getD n (0, 0, 0, 0)).2.1 + (tab.getD n (0, 0, 0, 0)).2.2.1 + (tab.getD n (0, 0, 0, 0)).2.2.2 = 4 := by decide +kernel
    have := hd n (List.mem_range.1 hn)
    rw [← this]; simp only [mul_pow, pow_add]; ring
  have hE := (edg_sound h hC).add ((Qk.sm (c := 81) (e := 7) (by norm_num) hH).mono (e' := 475) (d' := 10) (by norm_num) le_rfl)
  have hL : Qk x y t 476 10 (if E then lfE C G R else lfS C G R) (Fu G x y t * if E then Dual.Ftar a r1 * (C.wJ / 10 ^ 5) else
      T * (C.wJ / 10 ^ 5 + (4 + R.P / 100) * (C.mu0 / 10 ^ 5 * (a - th * (ze * (1 - a))) + C.mu1 / 10 ^ 5 * (th * (ze * (1 - a))))) - 1 / 10 ^ 5) := by
    cases E with
    | true => exact (lfE_sound h hC hR).mono (by norm_num) le_rfl
    | false => exact (lfS_sound h hC hR).mono (by norm_num) le_rfl
  have hF := (((hL.mono (e' := 477) (d' := 10) (by norm_num) le_rfl).add ((cst_sound h ho).mono (e' := 477) (d' := 10) (by norm_num) le_rfl).neg).add (hE.mono (e' := 478) (d' := 10) (by norm_num) le_rfl).neg).nn (by norm_num) (by norm_num) h.hx h.hy h.ht hf
  rw [hs] at hF
  have hK : (81 : ℕ) * (Su G x y t ^ 4 * K6 G x y t) = Fu G x y t := by
    unfold Fu K6 V5 Su
    generalize 1 + t = w; generalize 1 + x = X; generalize 1 + y = Y
    push_cast; ring
  generalize hsum (a - th * (ze * (1 - a))) (th * (ze * (1 - a))) (ze * (1 - a)) (1 - a - ze * (1 - a)) (fun n => M n + wR h1p n * hcR h1p a) = s0 at hF ⊢
  generalize 40 / 81 * (C.nu / 10 ^ 5 * (3 * (a * (1 - a))) ^ 5) = W at hF ⊢
  generalize 40 / 81 * ((o : ℝ) / 10 ^ 5) = V at hF ⊢
  generalize (if E then Dual.Ftar a r1 * (C.wJ / 10 ^ 5) else
      T * (C.wJ / 10 ^ 5 + (4 + R.P / 100) * (C.mu0 / 10 ^ 5 * (a - th * (ze * (1 - a))) + C.mu1 / 10 ^ 5 * (th * (ze * (1 - a))))) - 1 / 10 ^ 5) = L at hF ⊢
  rw [← hK] at hF hFu
  generalize Su G x y t ^ 4 * K6 G x y t = F at hF hFu
  refine le_of_mul_le_mul_left (a := (81 : ℕ) * F) ?_ hFu
  linarith

end

/-! ## The constants -/

theorem conW_ok {o : ℕ} {h1p : HP} {E : Bool} {C : Con} (h : conW o h1p E C = true) :
    C.Ok ∧ edgeW o h1p C = true ∧ (E = true → 100000 ≤ C.wJ ∧ C.mu0 = 0 ∧ C.mu1 = 0) ∧ o ≤ 2 ^ 20 ∧ h1p.Ok := by
  simp only [conW, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h0⟩, hw⟩ := h
  refine ⟨⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3, Nat.le_of_ble_eq_true h4, fun n i => ?_⟩, h6, fun hE => ?_, Nat.le_of_ble_eq_true h0, HP.ok_of hw⟩
  · rw [List.all_eq_true] at h5
    by_cases hn : n < C.Lam.length
    · have h8 := h5 _ (List.getElem_mem hn)
      rw [List.all_eq_true] at h8
      rw [List.getD_eq_getElem _ _ hn]
      by_cases hi : i < C.Lam[n].length
      · rw [List.getD_eq_getElem _ _ hi]; exact Nat.le_of_ble_eq_true (h8 _ (List.getElem_mem hi))
      · rw [List.getD_eq_default _ _ (not_lt.1 hi)]; simp
    · rw [List.getD_eq_default _ _ (not_lt.1 hn)]; simp
  · rw [hE] at h7
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h7
    exact ⟨Nat.le_of_ble_eq_true h7.1.1, Nat.eq_of_beq_eq_true h7.1.2, Nat.eq_of_beq_eq_true h7.2⟩

/-! ## Leaves and trees -/

/-- The data of a leaf that is skipped. -/
def noL : LDat := ⟨0, ⟨(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), 0, 0⟩, ⟨(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩

attribute [local irreducible] Wm H H1 ml ng sb ps mx nn ln iz b1 b4 b5 b8 b10 up1 up2 lin1 low1 tgtB finW

theorem leafW_ok {o : ℕ} {h1p : HP} {E : Bool} {C : Con} (hC : conW o h1p E C = true) {k P0 P1 : ℕ} {B : Box} {d : LDat} {c0 c1 : ℕ} (hc : leafW o h1p E C k P0 P1 B d c0 c1 = true)
    {p a ze th X Z : ℝ} (hp0 : (P0 : ℝ) / 100 ≤ p) (hp1 : p ≤ P1 / 100) (hM : B.Mem k a ze th) (hz0 : 0 ≤ ze) (hz1 : ze ≤ 1) (hth : 1 ≤ th) (hZ : Z = ze * (1 - a))
    (hX : X = a - th * Z) (hX0 : 0 ≤ X) : Cert 11 (1 / 10 ^ 5) 1 (1 / 100) p a (k / 1000) X Z [(h1p.kc / 1000, hcR h1p a)] := by
  obtain ⟨hOk, hedge, hE, ho, hh⟩ := conW_ok hC
  simp only [leafW, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := hc
  obtain ⟨x, y, t, env, aok⟩ := env_ok b1 hM
  have ht := aok.ht
  have hA1 : a ≤ B.A1 / 10 ^ 6 := by rw [le_div_iff₀ (by norm_num)]; linarith [hM.a1]
  have W := pows_ok aok hA1 b2
  have a12 := aok.a0
  have a1 := aok.a1
  have a0 : 0 < a := by linarith
  have b0 : 0 < 1 - a := by linarith
  have hk : ((mkGeo k B).k : ℝ) / 1000 = k / 1000 := rfl
  have hPa : ((mkEnd P0 d.E0).P : ℝ) = P0 := rfl
  have hPb : ((mkEnd P1 d.E1).P : ℝ) = P1 := rfl
  obtain ⟨M, m1, m2⟩ := finW_sound env hOk W.e0 W.e0.r1 W.s0 ho hh E c0 b3
  obtain ⟨M', m1', m2'⟩ := finW_sound env hOk W.e1 W.e0.r1 W.s0 ho hh E c1 b4
  rw [hk] at m1 m1'
  rw [hPa] at m1 m2
  rw [hPb] at m1' m2'
  have hXe : a - th * (ze * (1 - a)) = X := by rw [hX, hZ]
  have hXe' : th * (ze * (1 - a)) = a - X := by rw [hX, hZ]; ring
  rw [← hZ] at m1 m2 m1' m2' hXe hXe'
  rw [hXe] at m1 m2 m1' m2'
  rw [hXe'] at m2 m2'
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  have hZb : Z ≤ 1 - a := by rw [hZ]; exact mul_le_of_le_one_left b0.le hz1
  have hXa : X ≤ a := by rw [hX]; have : 0 ≤ th * Z := mul_nonneg (by linarith) hZ0
                         linarith
  have q0 : (101 : ℝ) ≤ P0 := by exact_mod_cast W.p0
  have q01 : (P0 : ℝ) < P1 := by exact_mod_cast W.p01
  have q1 : (P1 : ℝ) ≤ 511 := by exact_mod_cast W.p1
  have hp : 1 ≤ p := by linarith
  have hp6 : p ≤ 6 := by linarith
  have hg := unitOk p a hp hp6 a12.le
  have hx1 : (1 - a) / a ≤ 1 := by rw [div_le_one a0]; linarith
  have hy1 : 1 / (2 * a) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hx0 : 0 < (1 - a) / a := div_pos b0 a0
  have hy0 : 0 < 1 / (2 * a) := by positivity
  have hρ1 : ((1 - a) / a) ^ (p - 1) ≤ vl t d.E0.r1 := (Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)).trans W.u1
  have hρ2 : (1 / (2 * a)) ^ (p - 1) ≤ vl t d.E0.r2 := (Real.rpow_le_rpow_of_exponent_ge hy0 hy1 (by linarith)).trans W.u2
  -- lines between the ends
  have lines : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      ((1 - v) * vl t d.E0.r2 + v * vl t d.E1.r2) / 2 ≤ ((1 - v) * vl t d.E0.m1 + v * vl t d.E1.m1) * (1 / 2) +
        ((1 - v) * vl t d.E0.r1 + v * vl t d.E1.r1 - ((1 - v) * vl t d.E0.m1 + v * vl t d.E1.m1)) * (1 - a) ∧
      ((1 - v) * vl t d.E0.r2 + v * vl t d.E1.r2) / 2 ≤ ((1 - v) * vl t d.E0.m2 + v * vl t d.E1.m2) * (1 / 2) + (1 - ((1 - v) * vl t d.E0.m2 + v * vl t d.E1.m2)) * a := by
    intro v h0 h1
    have g1 := interp_le h0 h1 W.l0.1 W.l1.1
    have g2 := interp_le h0 h1 W.l0.2 W.l1.2
    constructor <;> linarith
  cases E with
  | false =>
    obtain ⟨w1, w2, w3, w4⟩ := W.tS rfl
    obtain ⟨v, h0, h1, hv⟩ := exists_interp (Or.inl ⟨hp0, hp1⟩)
    have L := linW_of_ends hOk hh hedge a0.le a1.le m1 m1' h0 h1 (Or.inl hv)
    have cov := covers_ok hp a12 a1 (r2 := (1 - v) * vl t d.E0.r2 + v * vl t d.E1.r2)
      (by rw [show p - 1 = (1 - v) * ((P0 : ℝ) / 100 - 1) + v * (P1 / 100 - 1) by rw [hv]; ring]; exact (pow_interp hx0 h0 h1).trans (interp_le h0 h1 W.u1 w1))
      (by rw [show p - 1 = (1 - v) * ((P0 : ℝ) / 100 - 1) + v * (P1 / 100 - 1) by rw [hv]; ring]; exact (pow_interp hy0 h0 h1).trans (interp_le h0 h1 W.u2 w2))
      (lines v h0 h1).1 (lines v h0 h1).2 hρ1 hρ2
    simp only [Bool.false_eq_true, ite_false] at L m2 m2'
    refine L.certS hg hp cov (T := (1 - v) * vl t d.E0.T + v * vl t d.E1.T + d.g.e / 10 ^ 6) ?_ hX0 hXa hZ0 hZb ?_
    · rw [hv]; exact w4 v h0 h1
    · rw [rhsW_eq, denW_eq, hsum_combW]
      have hm : 0 ≤ (C.mu0 : ℝ) / 10 ^ 5 * X + C.mu1 / 10 ^ 5 * (a - X) := by
        have : 0 ≤ a - X := by linarith
        positivity
      have := fin_comb h0 h1 (show (0 : ℝ) ≤ C.wJ / 10 ^ 5 by positivity) hm (show (0 : ℝ) ≤ d.g.e / 10 ^ 6 by positivity) (by linarith) (by linarith) w3 m2 m2'
      rw [← hv] at this
      linarith
  | true =>
    obtain ⟨w1, w2⟩ := W.tE rfl
    obtain ⟨wJ, mu0, mu1⟩ := hE rfl
    have hr1 : vl t d.E1.r1 ≤ ((1 - a) / a) ^ (p - 1) := w1.trans (Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith))
    obtain ⟨v, h0, h1, hv⟩ := exists_interp (Or.inr ⟨hr1, hρ1⟩)
    have L := linW_of_ends hOk hh hedge a0.le a1.le m1 m1' h0 h1 (p := p) (Or.inr ⟨mu0, mu1⟩)
    have cov := covers_ok hp a12 a1 (r2 := (1 - v) * vl t d.E0.r2 + v * vl t d.E1.r2) (le_of_eq hv) (by rw [w2]; linarith)
      (lines v h0 h1).1 (lines v h0 h1).2 hρ1 hρ2
    simp only [ite_true] at L m2 m2'
    have hw : (1 : ℝ) ≤ C.wJ / 10 ^ 5 := by
      rw [le_div_iff₀ (by norm_num)]; have : (100000 : ℝ) ≤ C.wJ := by exact_mod_cast wJ
      linarith
    have hden : (mkW o h1p C a fun n => (1 - v) * M n + v * M' n).den p a X Z = C.wJ / 10 ^ 5 := by rw [denW_eq, mu0, mu1]; simp
    refine L.certE hg hp cov (T := Ftar a (((1 - a) / a) ^ (p - 1))) ?_ (by rw [hden]; exact hw) ?_
    · refine targetE p a _ hp a0 a1.le (le_of_eq ?_)
      rw [← Real.mul_rpow hx0.le a0.le]; congr 1; field_simp
    · rw [hden, rhsW_eq, hsum_combW, hv]
      have g := interp_le h0 h1 m2 m2'
      have e : (1 - v) * (Ftar a (vl t d.E0.r1) * (C.wJ / 10 ^ 5)) + v * (Ftar a (vl t d.E1.r1) * (C.wJ / 10 ^ 5)) =
          Ftar a ((1 - v) * vl t d.E0.r1 + v * vl t d.E1.r1) * (C.wJ / 10 ^ 5) := by unfold Ftar; ring
      rw [e] at g
      linarith

theorem skipB_sound {h1p : HP} (hh : h1p.Ok) {k : ℕ} (hk0 : 0 < k) (hk1 : k < 1000) {B : Box} {a ze th X Z : ℝ} (hM : B.Mem k a ze th) (hz0 : 0 ≤ ze) (_hth : 1 ≤ th)
    (ha1 : a ≤ 1) (hZ : Z = ze * (1 - a)) (hX : X = a - th * Z) (hcut : h1p.kc / 1000 * X + Z ≤ hcR h1p a) : ¬ skipB h1p k B = true := by
  intro hs
  have hs : 1024 * 1024 * k * (1000 - h1p.kc) * h1p.d < B.z0 * (1000000 - B.A1) * (1024 * k * (1000 - h1p.kc) - h1p.kc * B.v1 * (1000 - k)) := by
    simpa [skipB, Nat.blt_eq] using hs
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 1024 * k * (1000 - h1p.kc) - h1p.kc * B.v1 * (1000 - k) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 1000000 - B.A1 := ⟨_, rfl⟩
  rw [← hN, ← hA] at hs
  have N0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at hs; omega
    · exact h
  have A0 : 0 < A := by
    rcases Nat.eq_zero_or_pos A with h | h
    · rw [h] at hs; omega
    · exact h
  have eN : N + h1p.kc * B.v1 * (1000 - k) = 1024 * k * (1000 - h1p.kc) := by omega
  have eA : A + B.A1 = 1000000 := by omega
  have c1 : ((1000 - k : ℕ) : ℝ) = 1000 - k := by rw [Nat.cast_sub hk1.le]; norm_num
  have c2 : ((1000 - h1p.kc : ℕ) : ℝ) = 1000 - h1p.kc := by rw [Nat.cast_sub hh.kc]; norm_num
  have rN : (N : ℝ) + h1p.kc * B.v1 * (1000 - k) = 1024 * k * (1000 - h1p.kc) := by rw [← c1, ← c2]; exact_mod_cast eN
  have rA : (A : ℝ) + B.A1 = 1000000 := by exact_mod_cast eA
  have rs : (1024 * 1024 * k * (1000 - h1p.kc) * h1p.d : ℝ) < B.z0 * A * N := by rw [← c2]; exact_mod_cast hs
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk0
  have k1 : (0 : ℝ) < 1000 - k := by have : (k : ℝ) < 1000 := by exact_mod_cast hk1
                                     linarith
  have K0 : (0 : ℝ) ≤ h1p.kc := Nat.cast_nonneg _
  have rN0 : (0 : ℝ) < N := by exact_mod_cast N0
  have rA0 : (0 : ℝ) < A := by exact_mod_cast A0
  have hv := hM.v1
  rw [div_lt_iff₀ k1] at hv
  have hv' : 1024 * (th - 1) * k ≤ B.v1 * (1000 - k) := by linarith
  have m1 : (N : ℝ) ≤ 1024 * k * (1000 - h1p.kc * th) := by
    have := mul_le_mul_of_nonneg_left hv' K0
    nlinarith
  have b0 : 0 ≤ 1 - a := by linarith
  have m2 : (A : ℝ) ≤ 10 ^ 6 * (1 - a) := by
    have := hM.a1
    norm_num at this ⊢; linarith
  have m3 := hM.z0
  have hcut' : Z * (1000 - h1p.kc * th) ≤ (1000 - h1p.kc) * (h1p.d / 10 ^ 6) := by
    unfold hcR at hcut; rw [hX] at hcut; nlinarith
  have m4 : (B.z0 : ℝ) * A ≤ 1024 * ze * (10 ^ 6 * (1 - a)) := mul_le_mul m3 m2 rA0.le (by positivity)
  have m5 : (B.z0 : ℝ) * A * N ≤ 1024 * ze * (10 ^ 6 * (1 - a)) * (1024 * k * (1000 - h1p.kc * th)) := mul_le_mul m4 m1 rN0.le (by positivity)
  have m6 : 1024 * ze * (10 ^ 6 * (1 - a)) * (1024 * k * (1000 - h1p.kc * th)) = 1024 * 1024 * k * 10 ^ 6 * (Z * (1000 - h1p.kc * th)) := by rw [hZ]; ring
  have m7 := mul_le_mul_of_nonneg_left hcut' (show (0 : ℝ) ≤ 1024 * 1024 * k * 10 ^ 6 by positivity)
  have m8 : (1024 * 1024 * k * 10 ^ 6 * ((1000 - h1p.kc) * (h1p.d / 10 ^ 6)) : ℝ) = 1024 * 1024 * k * (1000 - h1p.kc) * h1p.d := by field_simp
  linarith

/-- No position in the box satisfies `d / 10 ^ 6 ≤ a - X`. -/
def skipF (d k : ℕ) (B : Box) : Bool :=
  Nat.ble B.A1 1000000 && Nat.blt (B.z1 * (1024 * k + B.v1 * (1000 - k)) * (1000000 - B.A0)) (1024 * 1024 * k * d)

theorem skipF_sound {d k : ℕ} (hk0 : 0 < k) (hk1 : k < 1000) {B : Box} {a ze th X Z : ℝ} (hM : B.Mem k a ze th) (hz0 : 0 ≤ ze) (hth : 1 ≤ th)
    (hZ : Z = ze * (1 - a)) (hX : X = a - th * Z) (hfar : (d : ℝ) / 10 ^ 6 ≤ a - X) : ¬ skipF d k B = true := by
  intro hs
  simp only [skipF, Bool.and_eq_true] at hs
  obtain ⟨h1, h2⟩ := hs
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 : B.z1 * (1024 * k + B.v1 * (1000 - k)) * (1000000 - B.A0) < 1024 * 1024 * k * d := by simpa [Nat.blt_eq] using h2
  have g0 := hM.a0
  have g1 := hM.a1
  have g2 := hM.z1
  have hv := hM.v1
  have r1 : (B.A1 : ℝ) ≤ 1000000 := by exact_mod_cast h1
  have A01 : B.A0 ≤ 1000000 := by have : (B.A0 : ℝ) ≤ 1000000 := by linarith
                                  exact_mod_cast this
  have c1 : ((1000 - k : ℕ) : ℝ) = 1000 - k := by rw [Nat.cast_sub hk1.le]; norm_num
  have c2 : ((1000000 - B.A0 : ℕ) : ℝ) = 1000000 - B.A0 := by rw [Nat.cast_sub A01]; norm_num
  have h2 : (B.z1 * (1024 * k + B.v1 * (1000 - k)) * (1000000 - B.A0) : ℝ) < 1024 * 1024 * k * d := by rw [← c1, ← c2]; exact_mod_cast h2
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk0
  have k1 : (0 : ℝ) < 1000 - k := by have : (k : ℝ) < 1000 := by exact_mod_cast hk1
                                     linarith
  rw [div_lt_iff₀ k1] at hv
  have m1 : 1024 * k * th ≤ 1024 * k + B.v1 * (1000 - k) := by linarith
  have b0 : 0 ≤ 1 - a := by norm_num at g1; linarith
  have m2 : 10 ^ 6 * (1 - a) ≤ 1000000 - B.A0 := by norm_num at g0 ⊢; linarith
  have t0 : 0 ≤ 1024 * k * th := by positivity
  have m3 : 1024 * ze * (1024 * k * th) ≤ B.z1 * (1024 * k + B.v1 * (1000 - k)) := mul_le_mul g2.le m1 t0 (Nat.cast_nonneg _)
  have m4 : 1024 * ze * (1024 * k * th) * (10 ^ 6 * (1 - a)) ≤ B.z1 * (1024 * k + B.v1 * (1000 - k)) * (1000000 - B.A0) :=
    mul_le_mul m3 m2 (by positivity) ((mul_nonneg (by positivity) t0).trans m3)
  have m5 : 1024 * ze * (1024 * k * th) * (10 ^ 6 * (1 - a)) = 1024 * 1024 * k * (10 ^ 6 * (a - X)) := by rw [hX, hZ]; ring
  have m6 : (d : ℝ) ≤ 10 ^ 6 * (a - X) := by rw [div_le_iff₀ (by norm_num)] at hfar; linarith
  have m7 := mul_le_mul_of_nonneg_left m6 (show (0 : ℝ) ≤ 1024 * 1024 * k by positivity)
  linarith

def okW (f o : ℕ) (h1p : HP) (E : Bool) (C : Con) (k P0 P1 : ℕ) : Tree → Box → Bool
  | .leaf d c0 c1, B => (skipB h1p k B || skipF f k B || leafW o h1p E C k P0 P1 B d c0 c1)
  | .sa m l r, B => okW f o h1p E C k P0 P1 l { B with A1 := m } && okW f o h1p E C k P0 P1 r { B with A0 := m }
  | .sz m l r, B => okW f o h1p E C k P0 P1 l { B with z1 := m } && okW f o h1p E C k P0 P1 r { B with z0 := m }
  | .sv m l r, B => okW f o h1p E C k P0 P1 l { B with v1 := m } && okW f o h1p E C k P0 P1 r { B with v0 := m }

theorem okW_sound {f o : ℕ} {h1p : HP} {E : Bool} {C : Con} (hC : conW o h1p E C = true) {k P0 P1 : ℕ} {p a ze th X Z : ℝ} (hp0 : (P0 : ℝ) / 100 ≤ p) (hp1 : p ≤ P1 / 100) (hz0 : 0 ≤ ze) (hz1 : ze ≤ 1)
    (hth : 1 ≤ th) (hZ : Z = ze * (1 - a)) (hX : X = a - th * Z) (hX0 : 0 ≤ X) (hk0 : 0 < k) (hk1 : k < 1000)
    (ha1 : a ≤ 1) (hcut : h1p.kc / 1000 * X + Z ≤ hcR h1p a) (hfar : (f : ℝ) / 10 ^ 6 ≤ a - X) :
    ∀ (T : Tree) (B : Box), okW f o h1p E C k P0 P1 T B = true → B.Mem k a ze th → Cert 11 (1 / 10 ^ 5) 1 (1 / 100) p a (k / 1000) X Z [(h1p.kc / 1000, hcR h1p a)] := by
  intro T
  induction T with
  | leaf d c0 c1 =>
    intro B h hM
    simp only [okW, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact absurd h (skipB_sound (conW_ok hC).2.2.2.2 hk0 hk1 hM hz0 hth ha1 hZ hX hcut)
    · exact absurd h (skipF_sound hk0 hk1 hM hz0 hth hZ hX hfar)
    · exact leafW_ok hC h hp0 hp1 hM hz0 hz1 hth hZ hX hX0
  | sa m l r hl hr =>
    intro B h hM
    simp only [okW, Bool.and_eq_true] at h
    rcases lt_or_ge (10 ^ 6 * a) (m : ℝ) with g | g
    · exact hl _ h.1 ⟨hM.a0, g, hM.z0, hM.z1, hM.v0, hM.v1⟩
    · exact hr _ h.2 ⟨g, hM.a1, hM.z0, hM.z1, hM.v0, hM.v1⟩
  | sz m l r hl hr =>
    intro B h hM
    simp only [okW, Bool.and_eq_true] at h
    rcases lt_or_ge (1024 * ze) (m : ℝ) with g | g
    · exact hl _ h.1 ⟨hM.a0, hM.a1, hM.z0, g, hM.v0, hM.v1⟩
    · exact hr _ h.2 ⟨hM.a0, hM.a1, g, hM.z1, hM.v0, hM.v1⟩
  | sv m l r hl hr =>
    intro B h hM
    simp only [okW, Bool.and_eq_true] at h
    rcases lt_or_ge (1024 * (th - 1) * k / (1000 - k)) (m : ℝ) with g | g
    · exact hl _ h.1 ⟨hM.a0, hM.a1, hM.z0, hM.z1, hM.v0, g⟩
    · exact hr _ h.2 ⟨hM.a0, hM.a1, hM.z0, hM.z1, g, hM.v1⟩

def okF (d : ℕ) (o : ℕ) (E : Bool) (C : Con) (k P0 P1 : ℕ) : Tree → Box → Bool
  | .leaf e c0 c1, B => (skipF d k B || leafO o E C k P0 P1 B e c0 c1)
  | .sa m l r, B => okF d o E C k P0 P1 l { B with A1 := m } && okF d o E C k P0 P1 r { B with A0 := m }
  | .sz m l r, B => okF d o E C k P0 P1 l { B with z1 := m } && okF d o E C k P0 P1 r { B with z0 := m }
  | .sv m l r, B => okF d o E C k P0 P1 l { B with v1 := m } && okF d o E C k P0 P1 r { B with v0 := m }

theorem okF_sound {d o : ℕ} {E : Bool} {C : Con} (hC : conO o E C = true) {k P0 P1 : ℕ} {p a ze th X Z : ℝ} (hp0 : (P0 : ℝ) / 100 ≤ p) (hp1 : p ≤ P1 / 100) (hz0 : 0 ≤ ze) (hz1 : ze ≤ 1)
    (hth : 1 ≤ th) (hZ : Z = ze * (1 - a)) (hX : X = a - th * Z) (hX0 : 0 ≤ X) (hk0 : 0 < k) (hk1 : k < 1000)
    (hfar : (d : ℝ) / 10 ^ 6 ≤ a - X) :
    ∀ (T : Tree) (B : Box), okF d o E C k P0 P1 T B = true → B.Mem k a ze th → Cert 11 (1 / 10 ^ 5) 1 (1 / 100) p a (k / 1000) X Z [] := by
  intro T
  induction T with
  | leaf e c0 c1 =>
    intro B h hM
    simp only [okF, Bool.or_eq_true] at h
    rcases h with h | h
    · exact absurd h (skipF_sound hk0 hk1 hM hz0 hth hZ hX hfar)
    · exact leafO_ok hC h hp0 hp1 hM hz0 hz1 hth hZ hX hX0
  | sa m l r hl hr =>
    intro B h hM
    simp only [okF, Bool.and_eq_true] at h
    rcases lt_or_ge (10 ^ 6 * a) (m : ℝ) with g | g
    · exact hl _ h.1 ⟨hM.a0, g, hM.z0, hM.z1, hM.v0, hM.v1⟩
    · exact hr _ h.2 ⟨g, hM.a1, hM.z0, hM.z1, hM.v0, hM.v1⟩
  | sz m l r hl hr =>
    intro B h hM
    simp only [okF, Bool.and_eq_true] at h
    rcases lt_or_ge (1024 * ze) (m : ℝ) with g | g
    · exact hl _ h.1 ⟨hM.a0, hM.a1, hM.z0, g, hM.v0, hM.v1⟩
    · exact hr _ h.2 ⟨hM.a0, hM.a1, g, hM.z1, hM.v0, hM.v1⟩
  | sv m l r hl hr =>
    intro B h hM
    simp only [okF, Bool.and_eq_true] at h
    rcases lt_or_ge (1024 * (th - 1) * k / (1000 - k)) (m : ℝ) with g | g
    · exact hl _ h.1 ⟨hM.a0, hM.a1, hM.z0, hM.z1, hM.v0, g⟩
    · exact hr _ h.2 ⟨hM.a0, hM.a1, hM.z0, hM.z1, g, hM.v1⟩

/-! ## Cells -/

def partF (d k P0 P1 A0 A1 z0 z1 : ℕ) (q : PartO) : Bool := conO q.o q.E q.C && okF d q.o q.E q.C k P0 P1 q.T ⟨A0, A1, z0, z1, 0, 1025⟩

/-- One part of the second selection. -/
structure PartW where
  o : ℕ
  W : List ℕ
  E : Bool
  C : Con
  T : Tree

def partW (kc d f k P0 P1 A0 A1 z0 z1 : ℕ) (q : PartW) : Bool := conW q.o ⟨kc, d, q.W⟩ q.E q.C && okW f q.o ⟨kc, d, q.W⟩ q.E q.C k P0 P1 q.T ⟨A0, A1, z0, z1, 0, 1025⟩

/-- First selection, slope `k / 1000`: certificates for the positions with `1024 ze < z` and `d / 10 ^ 6 ≤ a - X`. -/
def UpFar (d k P0 P1 A0 A1 z : ℕ) : Prop :=
  ∀ p a ze th X Z : ℝ, (p, a) ∈ cellSet P0 P1 A0 A1 → 0 ≤ ze → ze ≤ 1 → 1 ≤ th → th * (k / 1000) ≤ 1 → Z = ze * (1 - a) → X = a - th * Z → 0 ≤ X → d / 10 ^ 6 ≤ a - X → 1024 * ze < z →
    Cert 11 (1 / 10 ^ 5) 1 (1 / 100) p a (k / 1000) X Z []

/-- The half plane from a selection with slope `kc / 1000` in which `a - X < d / 10 ^ 6`. -/
noncomputable def hpR (kc d : ℕ) (a : ℝ) : ℝ × ℝ := (kc / 1000, kc / 1000 * a + (1 - kc / 1000) * (d / 10 ^ 6))

/-- A later selection, slope `k / 1000`, with one half plane, for the positions with `f / 10 ^ 6 ≤ a - X` (`f = 0`: all positions). -/
def UpNear (kc d f k P0 P1 A0 A1 z : ℕ) : Prop :=
  ∀ p a ze th X Z : ℝ, (p, a) ∈ cellSet P0 P1 A0 A1 → 0 ≤ ze → ze ≤ 1 → 1 ≤ th → th * (k / 1000) ≤ 1 → Z = ze * (1 - a) → X = a - th * Z → 0 ≤ X →
    (hpR kc d a).1 * X + Z ≤ (hpR kc d a).2 → f / 10 ^ 6 ≤ a - X → 1024 * ze < z → Cert 11 (1 / 10 ^ 5) 1 (1 / 100) p a (k / 1000) X Z [hpR kc d a]

/-- For small `ze` there is nothing to show in the first selection. -/
theorem upFar_start {d k P0 P1 A0 A1 z : ℕ} (hk : Nat.blt 0 k && Nat.ble A0 1000000 && Nat.ble A1 1000000 && Nat.ble (z * 1000 * (1000000 - A0)) (d * 1024 * k) = true) : UpFar d k P0 P1 A0 A1 z := by
  intro p a ze th X Z hq z0 _ t0 t1 hZ hX _ hd hz
  exfalso
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨k0, k1⟩, k4⟩, k2⟩ := hk
  have k0 : (0 : ℝ) < k := by exact_mod_cast (by simpa [Nat.blt_eq] using k0 : 0 < k)
  have k4 : (A1 : ℝ) ≤ 1000000 := by exact_mod_cast Nat.le_of_ble_eq_true k4
  have k1 := Nat.le_of_ble_eq_true k1
  have k2 := Nat.le_of_ble_eq_true k2
  have c : ((1000000 - A0 : ℕ) : ℝ) = 1000000 - A0 := by rw [Nat.cast_sub k1]; norm_num
  have k2 : (z : ℝ) * 1000 * (1000000 - A0) ≤ d * 1024 * k := by rw [← c]; exact_mod_cast k2
  obtain ⟨_, _, g3, g4⟩ := hq
  simp only at g3 g4
  have k1 : (A0 : ℝ) ≤ 1000000 := by exact_mod_cast k1
  have hZ1 : a - X = th * Z := by rw [hX]; ring
  rw [hZ1] at hd
  have z1 : 0 < (z : ℝ) := by linarith
  have a1 : a < 1 := by linarith
  · have b0 : 0 < 1 - a := by linarith
    have b1 : 10 ^ 6 * (1 - a) ≤ 1000000 - A0 := by norm_num at g3 ⊢; linarith
    have e1 : 1024 * ze * (10 ^ 6 * (1 - a)) < z * (1000000 - A0) := by
      calc 1024 * ze * (10 ^ 6 * (1 - a)) < z * (10 ^ 6 * (1 - a)) := mul_lt_mul_of_pos_right hz (by positivity)
        _ ≤ z * (1000000 - A0) := mul_le_mul_of_nonneg_left b1 z1.le
    have e2 : th * k ≤ 1000 := by linarith
    have e3 : (d : ℝ) ≤ 10 ^ 6 * (th * Z) := by rw [div_le_iff₀ (by norm_num)] at hd; linarith
    have e4 : (d : ℝ) * 1024 * k ≤ 1000 * (1024 * ze * (10 ^ 6 * (1 - a))) := by
      have h1 := mul_le_mul_of_nonneg_right e3 (show (0 : ℝ) ≤ 1024 * k by positivity)
      have h2 := mul_le_mul_of_nonneg_right e2 (show (0 : ℝ) ≤ 1024 * ze * (10 ^ 6 * (1 - a)) by positivity)
      rw [hZ] at h1; nlinarith
    nlinarith

theorem UpFar.step {d k P0 P1 A0 A1 z z' : ℕ} (h : UpFar d k P0 P1 A0 A1 z) (hk : Nat.blt 0 k && Nat.blt k 1000 = true) {q : PartO} (h' : partF d k P0 P1 A0 A1 z z' q = true) :
    UpFar d k P0 P1 A0 A1 z' := by
  intro p a ze th X Z hq z0 z1 t0 t1 hZ hX hX0 hd hz
  rcases lt_or_ge (1024 * ze) (z : ℝ) with g | g
  · exact h p a ze th X Z hq z0 z1 t0 t1 hZ hX hX0 hd g
  simp only [Bool.and_eq_true] at hk
  have k0' : 0 < k := by simpa [Nat.blt_eq] using hk.1
  have k1' : k < 1000 := by simpa [Nat.blt_eq] using hk.2
  have k1 : (k : ℝ) < 1000 := by exact_mod_cast k1'
  have d0 : (0 : ℝ) < 1000 - k := by linarith
  obtain ⟨g1, g2, g3, g4⟩ := hq
  simp only at g1 g2 g3 g4
  simp only [partF, Bool.and_eq_true] at h'
  have v0 : ((0 : ℕ) : ℝ) ≤ 1024 * (th - 1) * k / (1000 - k) := by
    have : 0 ≤ th - 1 := by linarith
    push_cast; positivity
  have v1 : 1024 * (th - 1) * k / (1000 - k) < ((1025 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ d0]
    have : th * k ≤ 1000 := by linarith
    push_cast; nlinarith
  exact okF_sound h'.1 (by linarith) (by linarith) z0 z1 t0 hZ hX hX0 k0' k1' hd _ _ h'.2 ⟨g3, g4, g, hz, v0, v1⟩

theorem upNear_zero {kc d f k P0 P1 A0 A1 : ℕ} : UpNear kc d f k P0 P1 A0 A1 0 := by
  intro p a ze th X Z _ h0 _ _ _ _ _ _ _ _ h
  push_cast at h; linarith

theorem UpNear.step {kc d f k P0 P1 A0 A1 z z' : ℕ} (h : UpNear kc d f k P0 P1 A0 A1 z) (hk : Nat.blt 0 k && Nat.blt k 1000 && Nat.ble A1 1000000 = true) {q : PartW}
    (h' : partW kc d f k P0 P1 A0 A1 z z' q = true) : UpNear kc d f k P0 P1 A0 A1 z' := by
  intro p a ze th X Z hq z0 z1 t0 t1 hZ hX hX0 hd hf hz
  rcases lt_or_ge (1024 * ze) (z : ℝ) with g | g
  · exact h p a ze th X Z hq z0 z1 t0 t1 hZ hX hX0 hd hf g
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨k0, k1⟩, k4⟩ := hk
  have k0' : 0 < k := by simpa [Nat.blt_eq] using k0
  have k1' : k < 1000 := by simpa [Nat.blt_eq] using k1
  have k1 : (k : ℝ) < 1000 := by exact_mod_cast k1'
  have k4 : (A1 : ℝ) ≤ 1000000 := by exact_mod_cast Nat.le_of_ble_eq_true k4
  have d0 : (0 : ℝ) < 1000 - k := by linarith
  obtain ⟨g1, g2, g3, g4⟩ := hq
  simp only at g1 g2 g3 g4
  simp only [partW, Bool.and_eq_true] at h'
  have v0 : ((0 : ℕ) : ℝ) ≤ 1024 * (th - 1) * k / (1000 - k) := by
    have : 0 ≤ th - 1 := by linarith
    push_cast; positivity
  have v1 : 1024 * (th - 1) * k / (1000 - k) < ((1025 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ d0]
    have : th * k ≤ 1000 := by linarith
    push_cast; nlinarith
  exact okW_sound (h1p := ⟨kc, d, q.W⟩) h'.1 (by linarith) (by linarith) z0 z1 t0 hZ hX hX0 k0' k1' (by linarith) hd hf _ _ h'.2 ⟨g3, g4, g, hz, v0, v1⟩

/-! ## Several selections -/

/-- Further half planes do no harm. -/
theorem cert_mono {K σ δ γ p a kap X Z : ℝ} {h : ℝ × ℝ} {H : List (ℝ × ℝ)} (hh : h ∈ H) (hc : Cert K σ δ γ p a kap X Z [h]) : Cert K σ δ γ p a kap X Z H := by
  have key {τ : Fin 4 → ℕ} {c : Fin 4 → ℝ} (hp : Point a kap X Z H τ c) : Point a kap X Z [h] τ c :=
    ⟨hp.nonneg, hp.le, hp.sum, hp.sel, fun h' hh' => by rw [List.mem_singleton] at hh'; subst hh'; exact hp.extra _ hh, hp.inA, hp.inN⟩
  rcases hc with ⟨N, D, g, T, h1, h2, h3, h4, h5, h6⟩ | ⟨N, D, g, T, h1, h2, h3, h4, h5, h6⟩
  · exact Or.inl ⟨N, D, g, T, h1, h2, h3, ⟨h4.nu, h4.om, h4.edge, fun τ hτ c hp => h4.max τ hτ c (key hp)⟩, h5, h6⟩
  · exact Or.inr ⟨N, D, g, T, h1, h2, h3, ⟨h4.nu, h4.om, h4.edge, fun τ hτ c hp => h4.max τ hτ c (key hp)⟩, h5, h6⟩

/-- `m` selections for all pairs of a cell; the last half plane is `hpR kc d a`. -/
def Chain (m kc d P0 P1 A0 A1 : ℕ) : Prop :=
  ∀ p a : ℝ, (p, a) ∈ cellSet P0 P1 A0 A1 → ∀ H : List (ℝ × ℝ), Cover 11 (1 / 10 ^ 5) 1 (1 / 100) p a m (hpR kc d a :: H)

/-- The half plane for the positions with `a - X < f / 10 ^ 6`. -/
theorem hp_of_near {k f : ℕ} (hk1 : k < 1000) {a ze th X Z : ℝ} (ha : a ≤ 1) (z0 : 0 ≤ ze) (t0 : 1 ≤ th) (hZ : Z = ze * (1 - a)) (hX : X = a - th * Z)
    (hf : ¬ (f : ℝ) / 10 ^ 6 ≤ a - X) : (hpR k f a).1 * X + Z ≤ (hpR k f a).2 := by
  have k1 : (k : ℝ) < 1000 := by exact_mod_cast hk1
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hZ0 : 0 ≤ Z := by rw [hZ]; exact mul_nonneg z0 (by linarith)
  have h1 : Z ≤ th * Z := le_mul_of_one_le_left hZ0 t0
  have h2 : a - X = th * Z := by rw [hX]; ring
  rw [h2, not_le] at hf
  unfold hpR
  simp only
  have h3 : (k : ℝ) / 1000 * Z ≤ k / 1000 * (th * Z) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : 0 ≤ 1 - (k : ℝ) / 1000 := by rw [sub_nonneg, div_le_one (by norm_num)]; exact k1.le
  have h5 : (1 - (k : ℝ) / 1000) * Z ≤ (1 - k / 1000) * (f / 10 ^ 6) := mul_le_mul_of_nonneg_left (by linarith) h4
  rw [hX]; nlinarith

theorem chain_last {kc d k P0 P1 A0 A1 : ℕ} (hk : Nat.blt 0 k && Nat.blt k 1000 && Nat.ble A1 1000000 = true) (h : UpNear kc d 0 k P0 P1 A0 A1 1025) :
    Chain 1 kc d P0 P1 A0 A1 := by
  intro p a hq H
  simp only [Bool.and_eq_true] at hk
  have k0 : (0 : ℝ) < k := by exact_mod_cast (by simpa [Nat.blt_eq] using hk.1.1 : 0 < k)
  have k1 : (k : ℝ) < 1000 := by exact_mod_cast (by simpa [Nat.blt_eq] using hk.1.2 : k < 1000)
  refine ⟨k / 1000, by positivity, by linarith, fun ze th X Z z0 z1 t0 t1 hZ hX hX0 hH => Or.inl (cert_mono List.mem_cons_self
    (h p a ze th X Z hq z0 z1 t0 t1 hZ hX hX0 (hH _ List.mem_cons_self) ?_ (by push_cast; linarith)))⟩
  have ha : a ≤ 1 := by have k4 : (A1 : ℝ) ≤ 1000000 := by exact_mod_cast Nat.le_of_ble_eq_true hk.2
                        have := hq.2.2; simp only at this; linarith
  have : 0 ≤ th * Z := mul_nonneg (by linarith) (by rw [hZ]; exact mul_nonneg z0 (by linarith))
  rw [hX]; push_cast; linarith

theorem Chain.step {m kc d f k P0 P1 A0 A1 : ℕ} (h' : Chain m k f P0 P1 A0 A1) (hk : Nat.blt 0 k && Nat.blt k 1000 && Nat.ble A1 1000000 = true)
    (h : UpNear kc d f k P0 P1 A0 A1 1025) : Chain (m + 1) kc d P0 P1 A0 A1 := by
  intro p a hq H
  simp only [Bool.and_eq_true] at hk
  have k0 : (0 : ℝ) < k := by exact_mod_cast (by simpa [Nat.blt_eq] using hk.1.1 : 0 < k)
  have k1' : k < 1000 := by simpa [Nat.blt_eq] using hk.1.2
  have k1 : (k : ℝ) < 1000 := by exact_mod_cast k1'
  have ha : a ≤ 1 := by have k4 : (A1 : ℝ) ≤ 1000000 := by exact_mod_cast Nat.le_of_ble_eq_true hk.2
                        have := hq.2.2; simp only at this; linarith
  refine ⟨k / 1000, by positivity, by linarith, fun ze th X Z z0 z1 t0 t1 hZ hX hX0 hH => ?_⟩
  by_cases hf : (f : ℝ) / 10 ^ 6 ≤ a - X
  · exact Or.inl (cert_mono List.mem_cons_self (h p a ze th X Z hq z0 z1 t0 t1 hZ hX hX0 (hH _ List.mem_cons_self) hf (by push_cast; linarith)))
  · exact Or.inr ⟨_, hp_of_near k1' ha z0 t0 hZ hX hf, h' p a hq _⟩

/-- A cell with one selection. -/
theorem cell_single {k P0 P1 A0 A1 : ℕ} (hk : Nat.blt 0 k && Nat.blt k 1000 && Nat.ble 100 P0 && Nat.ble P1 600 && Nat.ble A1 1000000 = true)
    (h : UpFar 0 k P0 P1 A0 A1 1025) : RangeOn (cellSet P0 P1 A0 A1) := by
  refine cell_of hk fun p a ze th X Z hq z0 z1 t0 t1 hZ hX hX0 hz => h p a ze th X Z hq z0 z1 t0 t1 hZ hX hX0 ?_ hz
  have k4 : (A1 : ℝ) ≤ 1000000 := by
    simp only [Bool.and_eq_true] at hk
    exact_mod_cast Nat.le_of_ble_eq_true hk.2
  have ha : a ≤ 1 := by have := hq.2.2; simp only at this; linarith
  have : 0 ≤ th * Z := mul_nonneg (by linarith) (by rw [hZ]; exact mul_nonneg z0 (by linarith))
  rw [hX]; push_cast; linarith

/-- A cell from the first selection and a chain of further ones. -/
theorem cell_chain {m d k P0 P1 A0 A1 : ℕ} (hk : Nat.blt 0 k && Nat.blt k 1000 && Nat.ble 100 P0 && Nat.ble P1 600 && Nat.ble A1 1000000 = true)
    (h : UpFar d k P0 P1 A0 A1 1025) (h' : Chain m k d P0 P1 A0 A1) : RangeOn (cellSet P0 P1 A0 A1) := by
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩ := hk
  have k0 : (0 : ℝ) < k := by exact_mod_cast (by simpa [Nat.blt_eq] using k0 : 0 < k)
  have k1' : k < 1000 := by simpa [Nat.blt_eq] using k1
  have k1 : (k : ℝ) < 1000 := by exact_mod_cast k1'
  have k2 : (100 : ℝ) ≤ P0 := by exact_mod_cast Nat.le_of_ble_eq_true k2
  have k3 : (P1 : ℝ) ≤ 600 := by exact_mod_cast Nat.le_of_ble_eq_true k3
  have k4 : (A1 : ℝ) ≤ 1000000 := by exact_mod_cast Nat.le_of_ble_eq_true k4
  refine sound (m + 1) _ ⟨11, 1 / 10 ^ 5, 1, 1 / 100, by norm_num, one_pos, by norm_num, fun p a hq => ?_⟩
  have hq' := hq
  obtain ⟨g1, g2, g3, g4⟩ := hq'
  simp only at g1 g2 g3 g4
  have ha : a ≤ 1 := by linarith
  refine ⟨by linarith, by linarith, ha, k / 1000, by positivity, by linarith, fun ze th X Z z0 z1 t0 t1 hZ hX hX0 _ => ?_⟩
  by_cases hf : (d : ℝ) / 10 ^ 6 ≤ a - X
  · exact Or.inl (h p a ze th X Z hq z0 z1 t0 t1 hZ hX hX0 hf (by push_cast; linarith))
  · exact Or.inr ⟨_, hp_of_near k1' ha z0 t0 hZ hX hf, h' p a hq _⟩

end PowersFive.High
