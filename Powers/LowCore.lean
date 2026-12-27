import Powers.LowCount
import Powers.LowFinal

/-!
# The two estimates for a system of neighbourhoods
-/

namespace Powers.Low

open Finset Powers.Hinges

variable {V : Type*} [Fintype V] [DecidableEq V] {N : V → V → V → Finset V} {A : Finset V}

/-- The contribution of a vertex of `N(S) ∩ A` to the sum of the powers is small if `κ x(S) + y(S) ≥ b`. -/
theorem contrib (h : Nb N A) {p a c τ q n : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 8 / 5) (hw : Pw p a c τ q) (hn : 0 < n) (hA : (A.card : ℝ) = a * n)
    (hB : (Aᶜ.card : ℝ) = (1 - c) / 2 * n) {α β γ w : V} (hwN : w ∈ N α β γ) (hwA : w ∈ A)
    (hS : (1 - c) / 2 * n ≤ kk c * (N α β γ ∩ A).card + (N α β γ ∩ Aᶜ).card) :
    3 * ∑ y, ∑ z, (((N w y z).card : ℝ) / n) ^ p + p / n * ∑ x, ∑ y, ∑ z, (if w ∈ N x y z then (((N x y z).card : ℝ) / n) ^ (p - 1) else 0) ≤
      q * ((3 + p) * (Fn c τ - 1 / 1000)) * n ^ 2 := by
  have hn' := hn.ne'
  have q0 : 0 < q := by linarith [hw.q0]
  have hac := hw.ac
  obtain ⟨e₁, e₂, e₃, p1, p2, p3, d1, d2, d3, g1, g2, g3⟩ := degree h hwN hwA
  obtain ⟨X, hX⟩ : ∃ X : ℝ, ((N α β γ ∩ A).card : ℝ) = X * n := ⟨_, (div_mul_cancel₀ _ hn').symm⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, ((N α β γ ∩ Aᶜ).card : ℝ) = Z * n := ⟨_, (div_mul_cancel₀ _ hn').symm⟩
  have top : ∀ x y z, ((N x y z).card : ℝ) / n ≤ a := fun x y z => by
    rw [div_le_iff₀ hn, ← hA]; exact_mod_cast h.top x y z
  have nn : ∀ x y z, 0 ≤ ((N x y z).card : ℝ) / n := fun x y z => div_nonneg (Nat.cast_nonneg _) hn.le
  have hX0 : 0 ≤ X := by
    have : (0 : ℝ) ≤ X * n := by rw [← hX]; exact Nat.cast_nonneg _
    exact nonneg_of_mul_nonneg_left this hn
  have hZb : Z ≤ (1 - c) / 2 := by
    have : Z * n ≤ (1 - c) / 2 * n := by rw [← hZ, ← hB]; exact_mod_cast card_le_card inter_subset_right
    exact le_of_mul_le_mul_right this hn
  have hXZ : X + Z ≤ (1 + c) / 2 := by
    have h1 : ((N α β γ).card : ℝ) ≤ A.card := by exact_mod_cast h.top α β γ
    rw [card_split (A := A), hX, hZ, hA, hac] at h1
    exact le_of_mul_le_mul_right (by linarith) hn
  have hS' : (1 - c) / 2 ≤ kk c * X + Z := by
    rw [hX, hZ] at hS
    exact le_of_mul_le_mul_right (by linarith) hn
  -- the three parts of the first sum
  have a1 : ∑ y ∈ A, ∑ z ∈ A, (((N w y z).card : ℝ) / n) ^ p ≤ q * ((1 - c * τ) * (e₁ / n)) := by
    rw [← d1, sum_div, mul_sum, mul_sum]
    refine sum_le_sum fun y hy => ?_
    rw [sum_div, mul_sum, mul_sum]
    refine sum_le_sum fun z hz => hw.le_b _ (nn _ _ _) ?_
    rw [div_le_iff₀ hn, ← hB, card_split (A := A), disjoint_iff_inter_eq_empty.1 (h.inA hwA hy hz), card_empty, Nat.cast_zero, zero_add]
    exact_mod_cast card_le_card inter_subset_right
  have aux : ∀ P Q : Finset V, ∑ y ∈ P, ∑ z ∈ Q, (((N w y z).card : ℝ) / n) ^ p ≤ q * ((∑ y ∈ P, ∑ z ∈ Q, ((N w y z).card : ℝ)) / n) := fun P Q => by
    rw [sum_div, mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [sum_div, mul_sum]
    exact sum_le_sum fun z _ => hw.le_a _ (nn _ _ _) (top _ _ _)
  have a2 := aux A Aᶜ
  have a3 := aux Aᶜ Aᶜ
  rw [d2] at a2
  rw [d3] at a3
  have b1 := split2 A (fun y z => (((N w y z).card : ℝ) / n) ^ p) fun y z => by rw [h.s23]
  -- the second sum
  have b2 : ∑ x, ∑ y, ∑ z, (if w ∈ N x y z then (((N x y z).card : ℝ) / n) ^ (p - 1) else 0) ≤ q * ∑ y, ∑ z, ((N w y z).card : ℝ) := by
    have e : ∑ y, ∑ z, ((N w y z).card : ℝ) = ∑ x, ∑ y, ∑ z, if w ∈ N x y z then (1 : ℝ) else 0 := by
      symm
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      symm
      have : (N w y z).card = (N w y z ∩ univ).card := by rw [inter_univ]
      rw [this, card_inter_sum]
      refine sum_congr rfl fun x _ => ?_
      have : x ∈ N w y z ↔ w ∈ N x y z := ⟨fun hx => h.sw hx, fun hx => h.sw hx⟩
      simp only [this]
    rw [e, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    split_ifs
    · rw [mul_one]; exact hw.le_a' _ (nn _ _ _) (top _ _ _)
    · rw [mul_zero]
  have b3 := split2 A (fun y z => ((N w y z).card : ℝ)) fun y z => by rw [h.s23]
  rw [d1, d2, d3] at b3
  rw [b3] at b2
  -- normalisation
  obtain ⟨ε₁, h1⟩ : ∃ ε₁, e₁ = ε₁ * n ^ 3 := ⟨_, (div_mul_cancel₀ _ (pow_ne_zero 3 hn')).symm⟩
  obtain ⟨ε₂, h2⟩ : ∃ ε₂, e₂ = ε₂ * n ^ 3 := ⟨_, (div_mul_cancel₀ _ (pow_ne_zero 3 hn')).symm⟩
  obtain ⟨ε₃, h3⟩ : ∃ ε₃, e₃ = ε₃ * n ^ 3 := ⟨_, (div_mul_cancel₀ _ (pow_ne_zero 3 hn')).symm⟩
  have n3 : 0 < n ^ 3 := pow_pos hn 3
  rw [h1, h2, hX, hZ, hA, hB, hac] at g1
  rw [h2, hX, hZ, hA, hB, hac] at g2
  rw [h3, hZ, hB] at g3
  have key := first_real (ε₁ := ε₁) (ε₂ := ε₂) (ε₃ := ε₃) hp hp2 hw.c0 hw.c1 hw.t0 hw.t1 hw.r0.le hX0 hZb hXZ hS'
    (le_of_mul_le_mul_right (by linarith) n3) (le_of_mul_le_mul_right (by linarith) n3) (le_of_mul_le_mul_right (by linarith) n3)
  have key2 := mul_le_mul_of_nonneg_left key (mul_nonneg q0.le (sq_nonneg n))
  have b4 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ p / n from div_nonneg (by linarith) hn.le)
  have r1 : e₁ / n = ε₁ * n ^ 2 := by rw [h1]; field_simp
  have r2 : (e₁ + e₂) / n = (ε₁ + ε₂) * n ^ 2 := by rw [h1, h2]; field_simp
  have r3 : (e₂ + e₃) / n = (ε₂ + ε₃) * n ^ 2 := by rw [h2, h3]; field_simp
  have r4 : p / n * (q * (e₁ + 2 * (e₁ + e₂) + (e₂ + e₃))) = p * q * (3 * ε₁ + 3 * ε₂ + ε₃) * n ^ 2 := by rw [h1, h2, h3]; field_simp; ring
  rw [r1] at a1
  rw [r2] at a2
  rw [r3] at a3
  rw [r4] at b4
  rw [b1]
  linarith

/-- The power of a small codegree. -/
theorem Pw.inside {p a c τ q s u : ℝ} (hw : Pw p a c τ q) (h0 : 0 ≤ s) (h1 : s ≤ a) (hu : 0 ≤ u) (h2 : s ≤ (1 - c) / 2 + u) :
    s ^ p ≤ q * ((1 - c * τ) * ((1 - c) / 2) + (1 + (1 - c) / 2 * τ) * u) := by
  have q0 : 0 ≤ q := by linarith [hw.q0]
  have hb : 0 ≤ (1 - c) / 2 := by linarith [hw.c1]
  have w0 : 0 ≤ 1 + (1 - c) / 2 * τ := by have := mul_nonneg hb hw.t0; linarith
  rcases le_total s ((1 - c) / 2) with h | h
  · refine (hw.le_b s h0 h).trans (mul_le_mul_of_nonneg_left ?_ q0)
    have := mul_le_mul_of_nonneg_left h hw.r0.le
    have := mul_nonneg w0 hu
    linarith
  · refine (hw.chord s h h1).trans (mul_le_mul_of_nonneg_left ?_ q0)
    have := mul_le_mul_of_nonneg_left (show s - (1 - c) / 2 ≤ u by linarith) w0
    linarith

/-- A triple of `T₂` inside `N(S)`. -/
theorem Pw.inside_two {p a c τ q x y u Z μ : ℝ} (hw : Pw p a c τ q) (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : x + y ≤ a) (hu : 0 ≤ u) (hZ : 0 ≤ Z)
    (h2 : y ≤ (1 - c) / 2 - Z) (h3 : x ≤ Z + u) (m0 : 0 ≤ μ) (m1 : μ ≤ 1 - c * τ) (m2 : μ ≤ l2 c τ) :
    (x + y) ^ p ≤ q * ((1 - c * τ) * ((1 - c) / 2) - μ * Z + kk c * (1 + (1 - c) / 2 * τ) * u + l2 c τ * x) := by
  have q0 : 0 ≤ q := by linarith [hw.q0]
  have hb : 0 ≤ (1 - c) / 2 := by linarith [hw.c1]
  have w0 : 0 ≤ 1 + (1 - c) / 2 * τ := by have := mul_nonneg hb hw.t0; linarith
  have k0 := kk_pos hw.c1
  have t1 := mul_nonneg (mul_nonneg k0.le w0) hu
  rcases le_total (x + y) ((1 - c) / 2) with h | h
  · refine (hw.le_b _ (add_nonneg hx hy) h).trans (mul_le_mul_of_nonneg_left ?_ q0)
    have e1 := mul_le_mul_of_nonneg_left h (sub_nonneg.2 m1)
    have e2 := mul_le_mul_of_nonneg_left h2 m0
    have e3 := mul_le_mul_of_nonneg_right m2 hx
    linarith
  · refine (hw.chord _ h h1).trans (mul_le_mul_of_nonneg_left ?_ q0)
    have e1 := mul_le_mul_of_nonneg_left (show kk c * x + y - (1 - c) / 2 ≤ kk c * u - (1 - kk c) * Z by
      have := mul_le_mul_of_nonneg_left h3 k0.le
      linarith) w0
    have e2 := mul_le_mul_of_nonneg_right m2 hZ
    have e3 : l2 c τ = (1 + (1 - c) / 2 * τ) * (1 - kk c) := rfl
    rw [e3] at e2 ⊢
    linarith

/-- The sum of the powers, if the triples with two vertices in `B` satisfy the bound of the second step. -/
theorem total (h : Nb N A) {p a c τ q n η : ℝ} (hw : Pw p a c τ q) (hn : 0 < n) (hA : (A.card : ℝ) = a * n)
    (hB : (Aᶜ.card : ℝ) = (1 - c) / 2 * n) (hAn : A.Nonempty) (hBn : Aᶜ.Nonempty) (hη : 0 ≤ η)
    (hT : ∀ x ∈ A, ∀ y ∈ Aᶜ, ∀ z ∈ Aᶜ, (((N x y z).card : ℝ) / n) ^ p ≤
      q * ((1 - c * τ) * ((1 - c) / 2) + l2 c τ * (((N x y z ∩ A).card : ℝ) / n) + η)) :
    ∑ x, ∑ y, ∑ z, (((N x y z).card : ℝ) / n) ^ p +
        q * ((1 - c * τ) / 1000) * ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, ((1 - c) / 2 - ((N x y z ∩ Aᶜ).card : ℝ) / n) ≤
      q * (Fn c τ + 3 * ((1 + c) / 2 * ((1 - c) / 2) ^ 2) * η) * n ^ 3 := by
  have hn' := hn.ne'
  have q0 : 0 < q := by linarith [hw.q0]
  have hac := hw.ac
  have hb : 0 ≤ (1 - c) / 2 := by linarith [hw.c1]
  have w0 : 0 ≤ 1 + (1 - c) / 2 * τ := by have := mul_nonneg hb hw.t0; linarith
  have r0 := hw.r0
  have l10 : 0 ≤ l1 c τ := by unfold l1; linarith
  have l20 : 0 ≤ l2 c τ := mul_nonneg w0 (kk_lt hw.c0).le
  have top : ∀ x y z, ((N x y z).card : ℝ) / n ≤ a := fun x y z => by
    rw [div_le_iff₀ hn, ← hA]; exact_mod_cast h.top x y z
  have nn : ∀ x y z, 0 ≤ ((N x y z).card : ℝ) / n := fun x y z => div_nonneg (Nat.cast_nonneg _) hn.le
  have nnA : ∀ x y z, 0 ≤ ((N x y z ∩ A).card : ℝ) / n := fun x y z => div_nonneg (Nat.cast_nonneg _) hn.le
  have nnB : ∀ x y z, 0 ≤ ((N x y z ∩ Aᶜ).card : ℝ) / n := fun x y z => div_nonneg (Nat.cast_nonneg _) hn.le
  have sp : ∀ x y z, ((N x y z).card : ℝ) / n = ((N x y z ∩ A).card : ℝ) / n + ((N x y z ∩ Aᶜ).card : ℝ) / n := fun x y z => by
    rw [← add_div, ← card_split]
  have hyb : ∀ x y z, ((N x y z ∩ Aᶜ).card : ℝ) / n ≤ (1 - c) / 2 := fun x y z => by
    rw [div_le_iff₀ hn, ← hB]; exact_mod_cast card_le_card inter_subset_right
  -- the edge identities
  have E1 : ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, ((N x y z ∩ Aᶜ).card : ℝ) / n = ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ Aᶜ, ((N x y z ∩ A).card : ℝ) / n := by
    simp only [← sum_div]; rw [edges_one h]
  have E2 : ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ Aᶜ, ((N x y z ∩ Aᶜ).card : ℝ) / n = ∑ x ∈ A, ∑ y ∈ Aᶜ, ∑ z ∈ Aᶜ, ((N x y z ∩ A).card : ℝ) / n := by
    simp only [← sum_div]; rw [edges_two h]
  -- the triples in `A`
  have T0 : ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, (((N x y z).card : ℝ) / n) ^ p +
      q * ((1 - c * τ) / 1000) * ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, ((1 - c) / 2 - ((N x y z ∩ Aᶜ).card : ℝ) / n) ≤
      3 * (q * l1 c τ) * ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, ((N x y z ∩ Aᶜ).card : ℝ) / n + (a * n) ^ 3 * (q * ((1 - c * τ) / 1000 * ((1 - c) / 2))) := by
    have e : (a * n) ^ 3 * (q * ((1 - c * τ) / 1000 * ((1 - c) / 2))) = ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, q * ((1 - c * τ) / 1000 * ((1 - c) / 2)) := by
      simp only [sum_const, nsmul_eq_mul]; rw [hA]; ring
    rw [e]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x hx => sum_le_sum fun y hy => sum_le_sum fun z hz => ?_
    have e1 : ((N x y z ∩ A).card : ℝ) / n = 0 := by
      rw [disjoint_iff_inter_eq_empty.1 (h.inA hx hy hz), card_empty, Nat.cast_zero, zero_div]
    rw [sp, e1, zero_add]
    have := hw.le_b _ (nnB x y z) (hyb x y z)
    unfold l1
    linarith
  -- the best triple with one vertex in `B`
  obtain ⟨⟨α, β, γ⟩, hS, hmax⟩ := exists_max_image (A ×ˢ A ×ˢ Aᶜ)
    (fun t => (((N t.1 t.2.1 t.2.2).card : ℝ) / n) ^ p + q * l1 c τ * (((N t.1 t.2.1 t.2.2 ∩ A).card : ℝ) / n) +
      q * l2 c τ * (((N t.1 t.2.1 t.2.2 ∩ Aᶜ).card : ℝ) / n)) (hAn.product (hAn.product hBn))
  dsimp only at hmax
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((N α β γ ∩ A).card : ℝ) / n := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = ((N α β γ ∩ Aᶜ).card : ℝ) / n := ⟨_, rfl⟩
  have hXn : ((N α β γ ∩ A).card : ℝ) = X * n := by rw [hX, div_mul_cancel₀ _ hn']
  have hZn : ((N α β γ ∩ Aᶜ).card : ℝ) = Z * n := by rw [hZ, div_mul_cancel₀ _ hn']
  have hX0 : 0 ≤ X := by rw [hX]; exact nnA _ _ _
  have hZ0 : 0 ≤ Z := by rw [hZ]; exact nnB _ _ _
  have hZb : Z ≤ (1 - c) / 2 := by rw [hZ]; exact hyb _ _ _
  have hXZ : X + Z ≤ a := by rw [hX, hZ, ← sp]; exact top _ _ _
  obtain ⟨u, hu⟩ : ∃ u, u = a - X - Z := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by linarith
  obtain ⟨G, hG⟩ : ∃ G, (((N α β γ).card : ℝ) / n) ^ p + q * l1 c τ * X + q * l2 c τ * Z = q * (a + l1 c τ * a + G) :=
    ⟨((((N α β γ).card : ℝ) / n) ^ p + q * l1 c τ * X + q * l2 c τ * Z) / q - (a + l1 c τ * a), by field_simp; ring⟩
  have hG2 : G ≤ (l2 c τ - l1 c τ) * Z - (1 + l1 c τ) * u := by
    have e1 := hw.le_a _ (nn α β γ) (top α β γ)
    rw [sp α β γ, ← hX, ← hZ] at e1 hG
    have e2 : q * (a + l1 c τ * a + G) ≤ q * (X + Z + l1 c τ * X + l2 c τ * Z) := by linarith
    have e3 := le_of_mul_le_mul_left e2 q0
    rw [hu]
    linarith
  have hM : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ Aᶜ, (((N x y z).card : ℝ) / n) ^ p + q * l1 c τ * (((N x y z ∩ A).card : ℝ) / n) +
      q * l2 c τ * (((N x y z ∩ Aᶜ).card : ℝ) / n) ≤ q * (a + l1 c τ * a + G) := fun x hx y hy z hz => by
    rw [← hG, hX, hZ]
    exact hmax (x, y, z) (mk_mem_product hx (mk_mem_product hy hz))
  -- triples inside `N(S)`
  have ins : ∀ {x y z}, x ∈ N α β γ → y ∈ N α β γ → z ∈ N α β γ →
      ((N x y z ∩ A).card : ℝ) / n ≤ a - X ∧ ((N x y z ∩ Aᶜ).card : ℝ) / n ≤ (1 - c) / 2 - Z := fun {x y z} hx hy hz => by
    have := inside h hx hy hz
    rw [hXn, hZn, hA, hB] at this
    exact ⟨by rw [div_le_iff₀ hn]; linarith [this.1], by rw [div_le_iff₀ hn]; linarith [this.2]⟩
  have hU : N α β γ ∩ A ⊆ A := inter_subset_right
  have hW : N α β γ ∩ Aᶜ ⊆ Aᶜ := inter_subset_right
  have s0 := split3 A (fun x y z => (((N x y z).card : ℝ) / n) ^ p) (fun x y z => by rw [h.s12]) (fun x y z => by rw [h.s23])
  have n3 : 0 ≤ n ^ 3 := by positivity
  have T1e : ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ Aᶜ, ((((N x y z).card : ℝ) / n) ^ p + q * l1 c τ * (((N x y z ∩ A).card : ℝ) / n) +
      q * l2 c τ * (((N x y z ∩ Aᶜ).card : ℝ) / n)) = ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ Aᶜ, (((N x y z).card : ℝ) / n) ^ p +
      q * l1 c τ * ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ Aᶜ, ((N x y z ∩ A).card : ℝ) / n + q * l2 c τ * ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ Aᶜ, ((N x y z ∩ Aᶜ).card : ℝ) / n := by
    simp only [sum_add_distrib, ← mul_sum]
  have T2e : ∑ x ∈ A, ∑ y ∈ Aᶜ, ∑ z ∈ Aᶜ, ((((N x y z).card : ℝ) / n) ^ p - q * l2 c τ * (((N x y z ∩ A).card : ℝ) / n)) =
      ∑ x ∈ A, ∑ y ∈ Aᶜ, ∑ z ∈ Aᶜ, (((N x y z).card : ℝ) / n) ^ p - q * l2 c τ * ∑ x ∈ A, ∑ y ∈ Aᶜ, ∑ z ∈ Aᶜ, ((N x y z ∩ A).card : ℝ) / n := by
    simp only [sum_sub_distrib, ← mul_sum]
  have hT' : ∀ x ∈ A, ∀ y ∈ Aᶜ, ∀ z ∈ Aᶜ, (((N x y z).card : ℝ) / n) ^ p - q * l2 c τ * (((N x y z ∩ A).card : ℝ) / n) ≤
      q * ((1 - c * τ) * ((1 - c) / 2) + η) := fun x hx y hy z hz => by
    linarith [hT x hx y hy z hz]
  have hT3 : ∀ x ∈ Aᶜ, ∀ y ∈ Aᶜ, ∀ z ∈ Aᶜ, (((N x y z).card : ℝ) / n) ^ p ≤ q * a := fun x _ y _ z _ =>
    (hw.le_a _ (nn _ _ _) (top _ _ _)).trans (mul_le_mul_of_nonneg_left (top _ _ _) q0.le)
  have e1 : l1 c τ = 333 / 1000 * (1 - c * τ) := rfl
  rcases le_or_gt G 0 with g0 | g0
  · -- no gain
    have L1 := level3 (P := A) (Q := A) (R := Aᶜ) (empty_subset _) (empty_subset _) (empty_subset _) (M := q * (a + l1 c τ * a)) (M' := 0)
      (fun x hx y hy z hz => (hM x hx y hy z hz).trans (mul_le_mul_of_nonneg_left (by linarith) q0.le)) (fun x hx => absurd hx (notMem_empty _))
    have L2 := level3 (P := A) (Q := Aᶜ) (R := Aᶜ) (empty_subset _) (empty_subset _) (empty_subset _) (M' := 0) hT' (fun x hx => absurd hx (notMem_empty _))
    have L3 := level3 (P := Aᶜ) (Q := Aᶜ) (R := Aᶜ) (empty_subset _) (empty_subset _) (empty_subset _) (M' := 0) hT3 (fun x hx => absurd hx (notMem_empty _))
    rw [T1e, card_empty, Nat.cast_zero, hA, hB] at L1
    rw [T2e, card_empty, Nat.cast_zero, hA, hB] at L2
    rw [card_empty, Nat.cast_zero, hB] at L3
    rw [s0]
    rw [E1] at T0
    rw [E2] at L1
    unfold Fn
    rw [e1] at T0 L1
    rw [hac] at T0 L1 L2 L3
    linarith
  · have key : ∀ μ, 0 ≤ μ → μ ≤ 1 - c * τ → μ ≤ l2 c τ → (μ = 1 - c * τ ∨ μ = l2 c τ) → ∑ x, ∑ y, ∑ z, (((N x y z).card : ℝ) / n) ^ p +
        q * ((1 - c * τ) / 1000) * ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, ((1 - c) / 2 - ((N x y z ∩ Aᶜ).card : ℝ) / n) ≤
        q * (Fn c τ + 3 * ((1 + c) / 2 * ((1 - c) / 2) ^ 2) * η) * n ^ 3 := by
      intro μ m0 m1 m2 m3
      have L1 := level3 (P := A) (Q := A) (R := Aᶜ) hU hU hW hM (M' := q * ((1 - c * τ) * ((1 - c) / 2) + (1 + (1 - c) / 2 * τ) * u +
        l1 c τ * (a - X) + l2 c τ * ((1 - c) / 2 - Z))) (fun x hx y hy z hz => by
          have hi := ins (mem_inter.1 hx).1 (mem_inter.1 hy).1 (mem_inter.1 hz).1
          have i1 := hw.inside (nn x y z) (top x y z) hu0 (by rw [sp]; linarith [hi.1, hi.2])
          have i2 := mul_le_mul_of_nonneg_left hi.1 (mul_nonneg q0.le l10)
          have i3 := mul_le_mul_of_nonneg_left hi.2 (mul_nonneg q0.le l20)
          linarith)
      have L2 := level3 (P := A) (Q := Aᶜ) (R := Aᶜ) hU hW hW hT' (M' := q * ((1 - c * τ) * ((1 - c) / 2) - μ * Z + kk c * (1 + (1 - c) / 2 * τ) * u))
        (fun x hx y hy z hz => by
          have hi := ins (mem_inter.1 hx).1 (mem_inter.1 hy).1 (mem_inter.1 hz).1
          have i1 := hw.inside_two (nnA x y z) (nnB x y z) (by rw [← sp]; exact top x y z) hu0 hZ0 hi.2 (by linarith [hi.1]) m0 m1 m2
          rw [← sp] at i1
          linarith)
      have L3 := level3 (P := Aᶜ) (Q := Aᶜ) (R := Aᶜ) hW hW hW hT3 (M' := q * ((1 - c * τ) * ((1 - c) / 2) + (1 + (1 - c) / 2 * τ) * u))
        (fun x hx y hy z hz => by
          have hi := ins (mem_inter.1 hx).1 (mem_inter.1 hy).1 (mem_inter.1 hz).1
          exact hw.inside (nn x y z) (top x y z) hu0 (by rw [sp]; linarith [hi.1, hi.2]))
      have R := mul_le_mul_of_nonneg_left (second_real hw.c0 hw.c1 hw.t0 hw.t1 r0.le m3 hX0 hZ0 hZb hu0 hη (by linarith) g0 hG2) (mul_nonneg q0.le n3)
      rw [T1e, hA, hB, hXn, hZn] at L1
      rw [T2e, hA, hB, hXn, hZn] at L2
      rw [hB, hZn] at L3
      rw [s0]
      rw [E1] at T0
      rw [E2] at L1
      rw [hac] at T0 L1 L2 L3
      linarith
    rcases le_total (1 - c * τ) (l2 c τ) with hm | hm
    · exact key _ r0.le le_rfl hm (Or.inl rfl)
    · exact key _ l20 hm le_rfl (Or.inr rfl)

end Powers.Low
