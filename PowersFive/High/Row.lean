import PowersFive.High.Cell

/-!
# The same check with one more row: the number of edges

A second weighted edge bound, with all weights `1` and the multiplier `o / 10 ^ 5`. The matrix `Lam` of `Con` is the one of the certificate minus
`o / 10 ^ 5`, so the conditions for the maxima are literally the same as before. What changes is the edge identities (`edgeO`) and the final inequality
(`finO`). The proofs follow `End.lean`, `Cert.lean` and `Cell.lean`.
-/

namespace PowersFive.High

open Finset PowersFive.Dual Powers

/-! ## Computation -/

/-- The bound for the number of edges. -/
def cst (o : ℕ) (G : Geo) : T2 := sT (ml (40 * 10 ^ 60 * o * scal G) b10) bb

def finO (o : ℕ) (E : Bool) (C : Con) (G : Geo) (R : End) (rh1 rh2 c : ℕ) : Bool :=
  nnT (aT (aT (if E then lfE C G R else lfS C G R) (nT (cst o G))) (nT (aT (edg C G) (sm 81 (horner (u0 G) (u1 G) (u2 G) (u3 G) (Ms E C G R rh1 rh2 c))))))

def edgeO (o : ℕ) (C : Con) : Bool := etab.all fun l => decide (0 ≤ (l.map fun q => (q.1 : ℤ) * lamZ C q.2.1 q.2.2).sum + 5 * o)

def conO (o : ℕ) (E : Bool) (C : Con) : Bool :=
  Nat.ble C.wJ 1048576 && Nat.ble C.mu0 1048576 && Nat.ble C.mu1 1048576 && Nat.ble C.nu 16777216 && C.Lam.all (fun l => l.all fun x => Nat.ble x.natAbs 16777216) &&
    edgeO o C && (!E || (Nat.ble 100000 C.wJ && Nat.beq C.mu0 0 && Nat.beq C.mu1 0)) && Nat.ble o 1048576

def leafO (o : ℕ) (E : Bool) (C : Con) (k P0 P1 : ℕ) (B : Box) (d : LDat) (c0 c1 : ℕ) : Bool :=
  boxB k B && powB E P0 P1 B d && finO o E C (mkGeo k B) (mkEnd P0 d.E0) (lp d.E0.r1) (lp d.E0.r2) c0 &&
    finO o E C (mkGeo k B) (mkEnd P1 d.E1) (lp d.E0.r1) (lp d.E0.r2) c1

/-! ## The certificate -/

/-- The multipliers at one position; the second weight function is constant. -/
noncomputable def mkO (o : ℕ) (C : Con) (a : ℝ) (M : ℕ → ℝ) : Mult 2 where
  wJ := C.wJ / 10 ^ 5
  mu := ![C.mu0 / 10 ^ 5, C.mu1 / 10 ^ 5, 0, 0]
  nu := ![C.nu / 10 ^ 5, o / 10 ^ 5]
  om := ![![2 * (1 - a), 2 * (1 - a), a, a], fun _ => 1]
  Lam := fun τ i => lamR C (idx τ) i + o / 10 ^ 5
  M := fun τ => M (idx τ)

variable {a : ℝ}

theorem denO_eq (o : ℕ) (C : Con) (X Z p : ℝ) (M : ℕ → ℝ) :
    (mkO o C a M).den p a X Z = C.wJ / 10 ^ 5 + (4 + p) * (C.mu0 / 10 ^ 5 * X + C.mu1 / 10 ^ 5 * (a - X)) := den_eq C X Z p M

theorem rhsO_eq (o : ℕ) (C : Con) (X Z : ℝ) (M : ℕ → ℝ) :
    (mkO o C a M).rhs a X Z = hsum X (a - X) Z (1 - a - Z) M + 40 / 81 * (C.nu / 10 ^ 5 * (3 * (a * (1 - a))) ^ 5) + 40 / 81 * (o / 10 ^ 5) := by
  rw [← rhs_eq C X Z M]
  have hu : ∑ i, (1 : ℝ) * atoms a X Z i = 1 := by rw [Fin.sum_univ_four]; simp [atoms]
  unfold Mult.rhs
  rw [Fin.sum_univ_two, Fin.sum_univ_one]
  have e1 : (mkO o C a M).M = (mkD C a M).M := rfl
  have e2 : (mkO o C a M).nu 0 = (mkD C a M).nu 0 := rfl
  have e3 : (mkO o C a M).om 0 = (mkD C a M).om 0 := rfl
  have e4 : (mkO o C a M).nu 1 = o / 10 ^ 5 := rfl
  have e5 : (mkO o C a M).om 1 = fun _ => 1 := rfl
  rw [e1, e2, e3, e4, e5, hu]; ring

/-- The conditions for the maxima are the same. -/
theorem dom_mkO {o n : ℕ} (_hn : n < 35) {C : Con} {M : ℕ → ℝ} {p kap X Z γ : ℝ} {l : Piece} (h : Dom (mkD C a M) p a kap X Z γ [] l (tyF n)) :
    Dom (mkO o C a M) p a kap X Z γ [] l (tyF n) := by
  have e1 : (mkO o C a M).coef (tyF n) = (mkD C a M).coef (tyF n) := rfl
  have e2 : (mkO o C a M).M (tyF n) = (mkD C a M).M (tyF n) := rfl
  have e3 : ∀ i, (mkO o C a M).lin (tyF n) i = (mkD C a M).lin (tyF n) i := by
    intro i
    unfold Mult.lin
    rw [Fin.sum_univ_two, Fin.sum_univ_one]
    have f1 : (mkO o C a M).Lam (tyF n) i = (mkD C a M).Lam (tyF n) i + o / 10 ^ 5 := rfl
    have f2 : (mkO o C a M).nu 0 = (mkD C a M).nu 0 := rfl
    have f3 : (mkO o C a M).om 0 = (mkD C a M).om 0 := rfl
    have f4 : (mkO o C a M).nu 1 = o / 10 ^ 5 := rfl
    have f5 : (mkO o C a M).om 1 = fun _ => 1 := rfl
    rw [f1, f2, f3, f4, f5]; simp
  have e4 : ∀ i, PowersFive.Dual.slope (mkO o C a M) p γ l (tyF n) i = PowersFive.Dual.slope (mkD C a M) p γ l (tyF n) i := by
    intro i
    unfold PowersFive.Dual.slope
    rw [e1, e3]; rfl
  unfold Dom at h ⊢
  simp only [e1, e2, e4]
  exact h

theorem ety_sum : ∀ ε ∈ etys, ∑ i, ε i = 5 := by decide +kernel

theorem edgeO_sound {o : ℕ} {C : Con} (h : edgeO o C = true) : ∀ ε ∈ etys, 0 ≤ ∑ i, (ε i : ℝ) * (lamR C (idx (pred ε i)) i + o / 10 ^ 5) := by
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
  have h5 : ((List.finRange 4).map fun i => (ε i : ℤ) * lamZ C (idx (pred ε i)) i).sum = ∑ i, (ε i : ℤ) * lamZ C (idx (pred ε i)) i := by
    rw [← List.ofFn_eq_map, List.sum_ofFn]
  rw [h5] at h2
  have h6 : (0 : ℝ) ≤ ∑ i, (ε i : ℝ) * lamZ C (idx (pred ε i)) i + 5 * o := by exact_mod_cast h2
  have h7 : ∑ i, (ε i : ℝ) = 5 := by exact_mod_cast ety_sum ε hε
  have h4 : ∑ i, (ε i : ℝ) * (lamR C (idx (pred ε i)) i + o / 10 ^ 5) = (∑ i, (ε i : ℝ) * lamZ C (idx (pred ε i)) i + 5 * o) / 10 ^ 5 := by
    rw [← h7, sum_mul, ← sum_add_distrib, sum_div]
    exact sum_congr rfl fun i _ => by unfold lamR lamZ; ring
  rw [h4]
  exact div_nonneg h6 (by norm_num)

theorem linO_of_ends {C : Con} (hC : C.Ok) {o : ℕ} (he : edgeO o C = true) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {kap X Z v p P P' r1 m1 m2 r1' m1' m2' ρ1 ρ2 : ℝ} {E : Bool} {M M' : ℕ → ℝ}
    (h : ∀ n < 35, PD3 C kap X Z a E n P r1 m1 m2 ρ1 ρ2 (M n)) (h' : ∀ n < 35, PD3 C kap X Z a E n P' r1' m1' m2' ρ1 ρ2 (M' n)) (h0 : 0 ≤ v) (h1 : v ≤ 1)
    (hp : p = (1 - v) * P + v * P' ∨ (C.mu0 = 0 ∧ C.mu1 = 0)) :
    Lin (mkO o C a fun n => (1 - v) * M n + v * M' n) 11 p a kap X Z (if E then 1 / 100 else 0) []
      (pcs a ((1 - v) * r1 + v * r1') ((1 - v) * m1 + v * m1') ((1 - v) * m2 + v * m2') ρ1 ρ2) := by
  have hb {m : ℕ} (hm : m ≤ 2 ^ 20) : (m : ℝ) / 10 ^ 5 ≤ 11 := by
    have : (m : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hm
    rw [div_le_iff₀ (by norm_num)]; linarith
  refine ⟨by simp only [mkO]; positivity, hb hC.wJ, fun i => ?_, fun i => ?_, fun k => ?_, fun k i => ?_, edgeO_sound he, fun τ hτ l hl => ?_⟩
  · fin_cases i <;> simp [mkO] <;> positivity
  · fin_cases i
    exacts [hb hC.mu0, hb hC.mu1, by simp [mkO], by simp [mkO]]
  · fin_cases k <;> simp [mkO] <;> positivity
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
      refine dom_mkO hn (dom_of_PDn hn (M := fun n => (1 - v) * M n + v * M' n) this (e ρ1).1 (e ρ1).2)
    · have := p1.comb q1 h0 h1
      rw [show (1 - v) * ((r1 - m1) * (1 - a)) + v * ((r1' - m1') * (1 - a)) = ((1 - v) * r1 + v * r1' - ((1 - v) * m1 + v * m1')) * (1 - a) by ring] at this
      refine dom_mkO hn (dom_of_PDn hn (M := fun n => (1 - v) * M n + v * M' n) this (e ρ2).1 (e ρ2).2)
    · have := p2.comb q2 h0 h1
      rw [show (1 - v) * ((1 - m2) * a) + v * ((1 - m2') * a) = (1 - ((1 - v) * m2 + v * m2')) * a by ring] at this
      refine dom_mkO hn (dom_of_PDn hn (M := fun n => (1 - v) * M n + v * M' n) this (e 1).1 (e 1).2)

/-! ## The final inequality at one end -/

section

set_option exponentiation.threshold 600

attribute [local irreducible] Wm H H1 ml ng sb ps mx nn ln iz b1 b4 b5 b8 b10

variable {x y t : ℝ} {G : Geo} {ze th : ℝ}

theorem cst_sound (h : Env G x y t a ze th) {o : ℕ} (ho : o ≤ 2 ^ 20) : Qk x y t 475 10 (cst o G) (Fu G x y t * (40 / 81 * (o / 10 ^ 5))) := by
  have c2 : 40 * 10 ^ 60 * o * scal G ≤ 2 ^ 407 := by
    calc 40 * 10 ^ 60 * o * scal G ≤ 40 * 10 ^ 60 * 2 ^ 20 * 2 ^ 181 := Nat.mul_le_mul (Nat.mul_le_mul_left _ ho) (scal_le h)
      _ ≤ 2 ^ 407 := by norm_num
  refine ((Qk.smul (x := x) (y := y) ((Pk.const (t := t) c2).mul b10_Pk) bb_Qk).mono (by norm_num) (by norm_num)).eq ?_
  unfold Fu
  push_cast
  rw [scal_cast]
  generalize 1 + t = w; generalize 1 + x = X; generalize 1 + y = Y
  field_simp
  ring

theorem finO_sound (h : Env G x y t a ze th) {C : Con} (hC : C.Ok) {R : End} {r1 m1 m2 T ρ1 ρ2 : ℝ} (hR : EndOk t R r1 m1 m2 T) {rh1 rh2 : ℕ}
    (h1 : Pk t 23 1 rh1 (10 ^ 6 * (1 + t) * ρ1)) (h2 : Pk t 23 1 rh2 (10 ^ 6 * (1 + t) * ρ2)) {o : ℕ} (ho : o ≤ 2 ^ 20) (E : Bool) (c : ℕ) (hf : finO o E C G R rh1 rh2 c = true) :
    ∃ M : ℕ → ℝ, (∀ n < 35, PD3 C (G.k / 1000) (a - th * (ze * (1 - a))) (ze * (1 - a)) a E n (R.P / 100) r1 m1 m2 ρ1 ρ2 (M n)) ∧
      hsum (a - th * (ze * (1 - a))) (th * (ze * (1 - a))) (ze * (1 - a)) (1 - a - ze * (1 - a)) M + 40 / 81 * (C.nu / 10 ^ 5 * (3 * (a * (1 - a))) ^ 5) + 40 / 81 * (o / 10 ^ 5) ≤
        if E then Dual.Ftar a r1 * (C.wJ / 10 ^ 5) else
          T * (C.wJ / 10 ^ 5 + (4 + R.P / 100) * (C.mu0 / 10 ^ 5 * (a - th * (ze * (1 - a))) + C.mu1 / 10 ^ 5 * (th * (ze * (1 - a))))) - 1 / 10 ^ 5 := by
  have hM := fun (n : ℕ) (hn : n < 35) => Ms_sound h hC hR h1 h2 E c n hn
  have hFu : 0 < Fu G x y t := Fu_pos h
  choose! M hM1 hM2 using hM
  obtain ⟨e0, e1, e2, e3⟩ := u_sound h
  refine ⟨M, hM2, ?_⟩
  have hH := horner_sound e0 e1 e2 e3 hM1
  have hs : hsum (Su G x y t * (a - th * (ze * (1 - a)))) (Su G x y t * (th * (ze * (1 - a)))) (Su G x y t * (ze * (1 - a))) (Su G x y t * (1 - a - ze * (1 - a)))
      (fun n => K6 G x y t * M n) = Su G x y t ^ 4 * K6 G x y t *
        hsum (a - th * (ze * (1 - a))) (th * (ze * (1 - a))) (ze * (1 - a)) (1 - a - ze * (1 - a)) M := by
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
  generalize hsum (a - th * (ze * (1 - a))) (th * (ze * (1 - a))) (ze * (1 - a)) (1 - a - ze * (1 - a)) M = s0 at hF ⊢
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

theorem conO_ok {o : ℕ} {E : Bool} {C : Con} (h : conO o E C = true) :
    C.Ok ∧ edgeO o C = true ∧ (E = true → 100000 ≤ C.wJ ∧ C.mu0 = 0 ∧ C.mu1 = 0) ∧ o ≤ 2 ^ 20 := by
  simp only [conO, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h0⟩ := h
  refine ⟨⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3, Nat.le_of_ble_eq_true h4, fun n i => ?_⟩, h6, fun hE => ?_, Nat.le_of_ble_eq_true h0⟩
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

/-! ## Leaves, trees, cells -/

attribute [local irreducible] Wm H H1 ml ng sb ps mx nn ln iz b1 b4 b5 b8 b10 up1 up2 lin1 low1 tgtB finO

theorem leafO_ok {o : ℕ} {E : Bool} {C : Con} (hC : conO o E C = true) {k P0 P1 : ℕ} {B : Box} {d : LDat} {c0 c1 : ℕ} (hc : leafO o E C k P0 P1 B d c0 c1 = true)
    {p a ze th X Z : ℝ} (hp0 : (P0 : ℝ) / 100 ≤ p) (hp1 : p ≤ P1 / 100) (hM : B.Mem k a ze th) (hz0 : 0 ≤ ze) (hz1 : ze ≤ 1) (hth : 1 ≤ th) (hZ : Z = ze * (1 - a))
    (hX : X = a - th * Z) (hX0 : 0 ≤ X) : Cert 11 (1 / 10 ^ 5) 1 (1 / 100) p a (k / 1000) X Z [] := by
  obtain ⟨hOk, hedge, hE, ho⟩ := conO_ok hC
  simp only [leafO, Bool.and_eq_true] at hc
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
  obtain ⟨M, m1, m2⟩ := finO_sound env hOk W.e0 W.e0.r1 W.s0 ho E c0 b3
  obtain ⟨M', m1', m2'⟩ := finO_sound env hOk W.e1 W.e0.r1 W.s0 ho E c1 b4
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
    have L := linO_of_ends hOk hedge a0.le a1.le m1 m1' h0 h1 (Or.inl hv)
    have cov := covers_ok hp a12 a1 (r2 := (1 - v) * vl t d.E0.r2 + v * vl t d.E1.r2)
      (by rw [show p - 1 = (1 - v) * ((P0 : ℝ) / 100 - 1) + v * (P1 / 100 - 1) by rw [hv]; ring]; exact (pow_interp hx0 h0 h1).trans (interp_le h0 h1 W.u1 w1))
      (by rw [show p - 1 = (1 - v) * ((P0 : ℝ) / 100 - 1) + v * (P1 / 100 - 1) by rw [hv]; ring]; exact (pow_interp hy0 h0 h1).trans (interp_le h0 h1 W.u2 w2))
      (lines v h0 h1).1 (lines v h0 h1).2 hρ1 hρ2
    simp only [Bool.false_eq_true, ite_false] at L m2 m2'
    refine L.certS hg hp cov (T := (1 - v) * vl t d.E0.T + v * vl t d.E1.T + d.g.e / 10 ^ 6) ?_ hX0 hXa hZ0 hZb ?_
    · rw [hv]; exact w4 v h0 h1
    · rw [rhsO_eq, denO_eq, hsum_comb]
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
    have L := linO_of_ends hOk hedge a0.le a1.le m1 m1' h0 h1 (p := p) (Or.inr ⟨mu0, mu1⟩)
    have cov := covers_ok hp a12 a1 (r2 := (1 - v) * vl t d.E0.r2 + v * vl t d.E1.r2) (le_of_eq hv) (by rw [w2]; linarith)
      (lines v h0 h1).1 (lines v h0 h1).2 hρ1 hρ2
    simp only [ite_true] at L m2 m2'
    have hw : (1 : ℝ) ≤ C.wJ / 10 ^ 5 := by
      rw [le_div_iff₀ (by norm_num)]; have : (100000 : ℝ) ≤ C.wJ := by exact_mod_cast wJ
      linarith
    have hden : (mkO o C a fun n => (1 - v) * M n + v * M' n).den p a X Z = C.wJ / 10 ^ 5 := by rw [denO_eq, mu0, mu1]; simp
    refine L.certE hg hp cov (T := Ftar a (((1 - a) / a) ^ (p - 1))) ?_ (by rw [hden]; exact hw) ?_
    · refine targetE p a _ hp a0 a1.le (le_of_eq ?_)
      rw [← Real.mul_rpow hx0.le a0.le]; congr 1; field_simp
    · rw [hden, rhsO_eq, hsum_comb, hv]
      have g := interp_le h0 h1 m2 m2'
      have e : (1 - v) * (Ftar a (vl t d.E0.r1) * (C.wJ / 10 ^ 5)) + v * (Ftar a (vl t d.E1.r1) * (C.wJ / 10 ^ 5)) =
          Ftar a ((1 - v) * vl t d.E0.r1 + v * vl t d.E1.r1) * (C.wJ / 10 ^ 5) := by unfold Ftar; ring
      rw [e] at g
      linarith

/-! ## Trees -/

def okO (o : ℕ) (E : Bool) (C : Con) (k P0 P1 : ℕ) : Tree → Box → Bool
  | .leaf d c0 c1, B => leafO o E C k P0 P1 B d c0 c1
  | .sa m l r, B => okO o E C k P0 P1 l { B with A1 := m } && okO o E C k P0 P1 r { B with A0 := m }
  | .sz m l r, B => okO o E C k P0 P1 l { B with z1 := m } && okO o E C k P0 P1 r { B with z0 := m }
  | .sv m l r, B => okO o E C k P0 P1 l { B with v1 := m } && okO o E C k P0 P1 r { B with v0 := m }

theorem okO_sound {o : ℕ} {E : Bool} {C : Con} (hC : conO o E C = true) {k P0 P1 : ℕ} {p a ze th X Z : ℝ} (hp0 : (P0 : ℝ) / 100 ≤ p) (hp1 : p ≤ P1 / 100) (hz0 : 0 ≤ ze) (hz1 : ze ≤ 1)
    (hth : 1 ≤ th) (hZ : Z = ze * (1 - a)) (hX : X = a - th * Z) (hX0 : 0 ≤ X) :
    ∀ (T : Tree) (B : Box), okO o E C k P0 P1 T B = true → B.Mem k a ze th → Cert 11 (1 / 10 ^ 5) 1 (1 / 100) p a (k / 1000) X Z [] := by
  intro T
  induction T with
  | leaf d c0 c1 => exact fun B h hM => leafO_ok hC h hp0 hp1 hM hz0 hz1 hth hZ hX hX0
  | sa m l r hl hr =>
    intro B h hM
    simp only [okO, Bool.and_eq_true] at h
    rcases lt_or_ge (10 ^ 6 * a) (m : ℝ) with g | g
    · exact hl _ h.1 ⟨hM.a0, g, hM.z0, hM.z1, hM.v0, hM.v1⟩
    · exact hr _ h.2 ⟨g, hM.a1, hM.z0, hM.z1, hM.v0, hM.v1⟩
  | sz m l r hl hr =>
    intro B h hM
    simp only [okO, Bool.and_eq_true] at h
    rcases lt_or_ge (1024 * ze) (m : ℝ) with g | g
    · exact hl _ h.1 ⟨hM.a0, hM.a1, hM.z0, g, hM.v0, hM.v1⟩
    · exact hr _ h.2 ⟨hM.a0, hM.a1, g, hM.z1, hM.v0, hM.v1⟩
  | sv m l r hl hr =>
    intro B h hM
    simp only [okO, Bool.and_eq_true] at h
    rcases lt_or_ge (1024 * (th - 1) * k / (1000 - k)) (m : ℝ) with g | g
    · exact hl _ h.1 ⟨hM.a0, hM.a1, hM.z0, hM.z1, hM.v0, g⟩
    · exact hr _ h.2 ⟨hM.a0, hM.a1, hM.z0, hM.z1, g, hM.v1⟩

/-! ## Cells -/

/-- One part of a cell: `z0 ≤ 1024 ze < z1`; `o` is the multiplier of the additional row. -/
structure PartO where
  o : ℕ
  E : Bool
  C : Con
  T : Tree

/-- The check for the part `z0 ≤ 1024 ze < z1` of a cell. -/
def partO (k P0 P1 A0 A1 z0 z1 : ℕ) (q : PartO) : Bool := conO q.o q.E q.C && okO q.o q.E q.C k P0 P1 q.T ⟨A0, A1, z0, z1, 0, 1025⟩

/-- Certificates for the positions with `1024 ze < z`, for all pairs of a cell. -/
def UpTo (k P0 P1 A0 A1 z : ℕ) : Prop :=
  ∀ p a ze th X Z : ℝ, (p, a) ∈ cellSet P0 P1 A0 A1 → 0 ≤ ze → ze ≤ 1 → 1 ≤ th → th * (k / 1000) ≤ 1 → Z = ze * (1 - a) → X = a - th * Z → 0 ≤ X → 1024 * ze < z →
    Cert 11 (1 / 10 ^ 5) 1 (1 / 100) p a (k / 1000) X Z []

theorem upTo_zero {k P0 P1 A0 A1 : ℕ} : UpTo k P0 P1 A0 A1 0 := by
  intro p a ze th X Z _ h0 _ _ _ _ _ _ h
  push_cast at h; linarith

/-- One more part. -/
theorem UpTo.step {k P0 P1 A0 A1 z z' : ℕ} (h : UpTo k P0 P1 A0 A1 z) (hk : Nat.blt k 1000 = true) {q : PartO} (h' : partO k P0 P1 A0 A1 z z' q = true) :
    UpTo k P0 P1 A0 A1 z' := by
  intro p a ze th X Z hq z0 z1 t0 t1 hZ hX hX0 hz
  rcases lt_or_ge (1024 * ze) (z : ℝ) with g | g
  · exact h p a ze th X Z hq z0 z1 t0 t1 hZ hX hX0 g
  have k1 : (k : ℝ) < 1000 := by exact_mod_cast (by simpa [Nat.blt_eq] using hk : k < 1000)
  have d0 : (0 : ℝ) < 1000 - k := by linarith
  obtain ⟨g1, g2, g3, g4⟩ := hq
  simp only at g1 g2 g3 g4
  simp only [partO, Bool.and_eq_true] at h'
  have v0 : ((0 : ℕ) : ℝ) ≤ 1024 * (th - 1) * k / (1000 - k) := by
    have : 0 ≤ th - 1 := by linarith
    push_cast; positivity
  have v1 : 1024 * (th - 1) * k / (1000 - k) < ((1025 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ d0]
    have : th * k ≤ 1000 := by linarith
    push_cast; nlinarith
  exact okO_sound h'.1 (by linarith) (by linarith) z0 z1 t0 hZ hX hX0 _ _ h'.2 ⟨g3, g4, g, hz, v0, v1⟩

theorem cell_of {k P0 P1 A0 A1 : ℕ} (hk : Nat.blt 0 k && Nat.blt k 1000 && Nat.ble 100 P0 && Nat.ble P1 600 && Nat.ble A1 1000000 = true) (h : UpTo k P0 P1 A0 A1 1025) :
    RangeOn (cellSet P0 P1 A0 A1) := by
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩ := hk
  have k0 : (0 : ℝ) < k := by exact_mod_cast (by simpa [Nat.blt_eq] using k0 : 0 < k)
  have k1 : (k : ℝ) < 1000 := by exact_mod_cast (by simpa [Nat.blt_eq] using k1 : k < 1000)
  have k2 : (100 : ℝ) ≤ P0 := by exact_mod_cast Nat.le_of_ble_eq_true k2
  have k3 : (P1 : ℝ) ≤ 600 := by exact_mod_cast Nat.le_of_ble_eq_true k3
  have k4 : (A1 : ℝ) ≤ 1000000 := by exact_mod_cast Nat.le_of_ble_eq_true k4
  refine (special _).1 ⟨11, 1 / 10 ^ 5, 1, 1 / 100, by norm_num, one_pos, by norm_num, fun p a hq => ?_⟩
  have hq' := hq
  obtain ⟨g1, g2, g3, g4⟩ := hq'
  simp only at g1 g2 g3 g4
  exact ⟨by linarith, by linarith, by linarith, k / 1000, by positivity, by linarith, fun ze th X Z z0 z1 t0 t1 hZ hX hX0 =>
    h p a ze th X Z hq z0 z1 t0 t1 hZ hX hX0 (by push_cast; linarith)⟩

end PowersFive.High
