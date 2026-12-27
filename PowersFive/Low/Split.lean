import PowersFive.Low.Unpack

/-!
# The checker, unfolded

`chk_split`: if the checker accepts, then there are multipliers for all types, and `fin` accepts the accumulated sums over all types.
-/

namespace PowersFive.Low

open Finset PowersFive.Dual MvPolynomial Kron Turan5.Checker

namespace Leaf

variable (L : Leaf)

/-- The multipliers of the powers for `θ = 0` and `θ = 1`. -/
def Mw : Wm := ⟨L.w, L.m0, L.m1, L.m2, L.m3⟩
def Mw' : Wm := ⟨L.w', L.m0', L.m1', L.m2', L.m3'⟩

/-- The right sides of the cap for the atoms outside of `A` and in `A`, in units of `10 ^ (-6)`. -/
def nB : ℕ := Nat.mul (Nat.sub 1000 L.kc) L.d1
def nA : ℕ := Nat.add (Nat.mul 1000 L.kc) L.nB

theorem nB_eq : L.nB = (1000 - L.kc) * L.d1 := rfl
theorem nA_eq : L.nA = 1000 * L.kc + L.nB := by rw [nA, Nat.add_eq, Nat.mul_eq]

/-- The packed bounds. -/
def bN : Bds ℕ := ⟨pr L.m0 L.m0', pr L.m1 L.m1', pr L.m2 L.m2', pr L.m3 L.m3', L.A1.pk, L.B1.pk, L.A2.pk, L.B2.pk, L.A3.pk, L.B3.pk, L.A4.pk, L.B4.pk,
  L.k, L.kc, L.nA, L.nB⟩

/-- The bounds for `s ^ (p - 1)` and `p s ^ (p - 1)` of the class of `τ`. -/
def CP (τ : Fin 4 → ℕ) : Quad × Quad := if inA τ then (if inN τ then (L.V, L.PV) else (L.B, L.PB)) else if inN τ then (L.G, L.PG) else (L.A, L.PA)

theorem loopL_eq (C P : Quad) (l : List (Fin 4 → ℕ)) (r s : Rw) (U N R tot : ℕ) (K : Rw → Rw → ℕ → ℕ → ℕ → ℕ → Bool) :
    loopL L C P (TxOf l) r s U N R tot K = lp L.Mw L.Mw' L.bN C.pk P.pk l r s U N R tot K := by
  unfold loopL lp
  simp only [force_eq, Mw, Mw', bN, nA, nB]

/-- `Σ_k n_k Σ_ε multE ε om_k ^ ε`, in units of `2 ^ (-60)`. -/
noncomputable def f1 : ℕ := Nat.mul 1024 (Nat.add (Nat.mul (pr L.n1 L.n1') (wt L.al1 L.be1)) (Nat.mul (pr L.n2 L.n2') (wt L.al2 L.be2)))

theorem f1_eq : L.f1 = 1024 * (pr L.n1 L.n1' * wt L.al1 L.be1 + pr L.n2 L.n2' * wt L.al2 L.be2) := by
  unfold f1
  rw [Nat.mul_eq, Nat.mul_eq, Nat.mul_eq, Nat.add_eq]

/-- The accumulated sums. -/
def sU (f : (Fin 4 → ℕ) → Row ℕ × Row ℕ) : ℕ := (tys.map fun τ => sh τ (gU L.bN (L.CP τ).1.pk (L.CP τ).2.pk (Row.pr (f τ).1 (f τ).2))).sum
def sN (f : (Fin 4 → ℕ) → Row ℕ × Row ℕ) : ℕ := (tys.map fun τ => sh τ (gN L.bN (Row.pr (f τ).1 (f τ).2))).sum
def sR (f : (Fin 4 → ℕ) → Row ℕ × Row ℕ) : ℕ := (tys.map fun τ => sh τ (gR L.bN (Row.pr (f τ).1 (f τ).2))).sum

theorem nodup_cls : tyG.Nodup ∧ tyA.Nodup ∧ tyN.Nodup ∧ tyU.Nodup := by decide +kernel

theorem mem_cls : (∀ τ ∈ tyG, ¬ inA τ ∧ ¬ inN τ) ∧ (∀ τ ∈ tyA, inA τ ∧ ¬ inN τ) ∧ (∀ τ ∈ tyN, ¬ inA τ ∧ inN τ) ∧ (∀ τ ∈ tyU, inA τ ∧ inN τ) := by
  decide +kernel

theorem mem_tys {τ : Fin 4 → ℕ} (h : τ ∈ tys) : τ ∈ tyG ∨ τ ∈ tyA ∨ τ ∈ tyN ∨ τ ∈ tyU := by
  have := perm_tys.mem_iff.2 h
  simpa only [List.mem_append] using this

theorem pos_ex {a b : ℕ} {k : ℕ → Bool} (h : pos' a b k = true) : ∃ S, k S = true := by
  unfold pos' at h
  simp only [force_eq] at h
  exact ⟨_, h⟩

theorem chk_split (h : chk L = true) : L.small = true ∧ ∃ (f : (Fin 4 → ℕ) → Row ℕ × Row ℕ) (S : ℕ),
    (∀ τ ∈ tys, RowOk L.Mw τ (f τ).1 ∧ RowOk L.Mw' τ (f τ).2 ∧ Row.tot (f τ).1 (f τ).2 ≤ 2 ^ 44) ∧ fin L L.f1 (L.sU f) (L.sN f) (L.sR f) S = true := by
  unfold chk at h
  obtain ⟨h0, h⟩ := bool_and h
  refine ⟨h0, ?_⟩
  obtain ⟨nG, nA, nN, nU⟩ := nodup_cls
  obtain ⟨mG, mA, mN, mU⟩ := mem_cls
  rw [txG_eq, loopL_eq] at h
  obtain ⟨fG, r1, s1, oG, h⟩ := lp_sound _ _ _ _ _ _ _ nG _ _ _ _ _ _ h
  rw [txA_eq, loopL_eq] at h
  obtain ⟨fA, r2, s2, oA, h⟩ := lp_sound _ _ _ _ _ _ _ nA _ _ _ _ _ _ h
  rw [txN_eq, loopL_eq] at h
  obtain ⟨fN, r3, s3, oN, h⟩ := lp_sound _ _ _ _ _ _ _ nN _ _ _ _ _ _ h
  rw [txU_eq, loopL_eq] at h
  obtain ⟨fU, r4, s4, oU, h⟩ := lp_sound _ _ _ _ _ _ _ nU _ _ _ _ _ _ h
  obtain ⟨h1, h⟩ := bool_and h
  have h1 := Nat.le_of_ble_eq_true h1
  let f : (Fin 4 → ℕ) → Row ℕ × Row ℕ := fun τ => if inA τ then (if inN τ then fU τ else fA τ) else if inN τ then fN τ else fG τ
  have eG : ∀ τ ∈ tyG, f τ = fG τ ∧ L.CP τ = (L.A, L.PA) := fun τ hτ => by simp [f, CP, mG τ hτ]
  have eA : ∀ τ ∈ tyA, f τ = fA τ ∧ L.CP τ = (L.B, L.PB) := fun τ hτ => by simp [f, CP, mA τ hτ]
  have eN : ∀ τ ∈ tyN, f τ = fN τ ∧ L.CP τ = (L.G, L.PG) := fun τ hτ => by simp [f, CP, mN τ hτ]
  have eU : ∀ τ ∈ tyU, f τ = fU τ ∧ L.CP τ = (L.V, L.PV) := fun τ hτ => by simp [f, CP, mU τ hτ]
  have key : ∀ g : (Fin 4 → ℕ) → Row ℕ × Row ℕ → Quad × Quad → ℕ, 0 + (tyG.map fun τ => g τ (fG τ) (L.A, L.PA)).sum + (tyA.map fun τ => g τ (fA τ) (L.B, L.PB)).sum +
      (tyN.map fun τ => g τ (fN τ) (L.G, L.PG)).sum + (tyU.map fun τ => g τ (fU τ) (L.V, L.PV)).sum = (tys.map fun τ => g τ (f τ) (L.CP τ)).sum := by
    intro g
    rw [← (perm_tys.map _).sum_eq]
    simp only [List.map_append, List.sum_append, zero_add, add_assoc]
    have hG : (tyG.map fun τ => g τ (fG τ) (L.A, L.PA)) = tyG.map fun τ => g τ (f τ) (L.CP τ) := List.map_congr_left fun τ h => by rw [(eG τ h).1, (eG τ h).2]
    have hA : (tyA.map fun τ => g τ (fA τ) (L.B, L.PB)) = tyA.map fun τ => g τ (f τ) (L.CP τ) := List.map_congr_left fun τ h => by rw [(eA τ h).1, (eA τ h).2]
    have hN : (tyN.map fun τ => g τ (fN τ) (L.G, L.PG)) = tyN.map fun τ => g τ (f τ) (L.CP τ) := List.map_congr_left fun τ h => by rw [(eN τ h).1, (eN τ h).2]
    have hU : (tyU.map fun τ => g τ (fU τ) (L.V, L.PV)) = tyU.map fun τ => g τ (f τ) (L.CP τ) := List.map_congr_left fun τ h => by rw [(eU τ h).1, (eU τ h).2]
    rw [hG, hA, hN, hU]
  rw [key fun _ ρ _ => Row.tot ρ.1 ρ.2] at h1
  rw [key fun τ ρ q => sh τ (gU L.bN q.1.pk q.2.pk (Row.pr ρ.1 ρ.2)), key fun τ ρ _ => sh τ (gN L.bN (Row.pr ρ.1 ρ.2)),
    key fun τ ρ _ => sh τ (gR L.bN (Row.pr ρ.1 ρ.2))] at h
  rw [force_eq] at h
  obtain ⟨S, hS⟩ := pos_ex h
  refine ⟨f, S, fun τ hτ => ?_, by unfold f1 sU sN sR; exact hS⟩
  have h2 : Row.tot (f τ).1 (f τ).2 ≤ 2 ^ 44 := by
    have h4 := List.single_le_sum (l := tys.map fun τ => Row.tot (f τ).1 (f τ).2) (fun _ _ => Nat.zero_le _) (Row.tot (f τ).1 (f τ).2) (List.mem_map.2 ⟨τ, hτ, rfl⟩)
    refine h4.trans (h1.trans ?_)
    norm_num
  have h3 : RowOk L.Mw τ (f τ).1 ∧ RowOk L.Mw' τ (f τ).2 := by
    rcases mem_tys hτ with h | h | h | h
    · rw [(eG τ h).1]; exact oG τ h
    · rw [(eA τ h).1]; exact oA τ h
    · rw [(eN τ h).1]; exact oN τ h
    · rw [(eU τ h).1]; exact oU τ h
  exact ⟨h3.1, h3.2, h2⟩

end Leaf

end PowersFive.Low
