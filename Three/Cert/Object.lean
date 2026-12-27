import Three.Steps
import Three.Cert.Bound

/-!
# From the certificates to the sums `S_(c)`

`tight_hinge`, `tight_density`, `strict_hinge`, `strict_density` turn a successful check of a box, together with a polynomial
inequality for the bounds `cs` and inequalities for the majorants, into a bound for the weighted `3`-graph.
-/

set_option linter.unusedSectionVars false

namespace Three.Cert
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `A` is a set of weight `a` without edges inside, and `a` is an upper bound for all codegree weights. -/
structure Setup (G : ThreeGraph V) (x : V → ℝ) (A : Finset V) (a : ℝ) : Prop where
  free : G.Free
  weight : IsWeight x
  indep : ∀ e ∈ G.edges, ¬ e ⊆ A
  sum_A : ∑ i ∈ A, x i = a
  le : ∀ i j, G.w x i j ≤ a

theorem Setup.of_max {G : ThreeGraph V} {x : V → ℝ} {a : ℝ} (hG : G.Free) (hx : IsWeight x) (ha : G.MaxWeight x a) {u v : V}
    (huv : u ≠ v) (h : G.w x u v = a) : Setup G x (G.nbhd u v) a where
  free := hG
  weight := hx
  indep := hG u v huv
  sum_A := h
  le := fun i j => by
    by_cases hij : i = j
    · subst hij
      rw [w_diag, ← h, w_eq]
      exact Finset.sum_nonneg fun v _ => mul_nonneg (hx.nonneg v) (Nat.cast_nonneg _)
    · exact ha.1 i j hij

variable {G : ThreeGraph V} {x : V → ℝ} {A : Finset V} {a : ℝ}

theorem Setup.w_nonneg (S : Setup G x A a) (i j : V) : 0 ≤ G.w x i j :=
  Finset.sum_nonneg fun v _ => S.weight.nonneg v

/-- Two vertices of `A` have no common neighbour in `A`. -/
theorem Setup.w_AA (S : Setup G x A a) {i j : V} (hi : i ∈ A) (hj : j ∈ A) : G.w x i j ≤ 1 - a := by
  have h1 : ∑ v ∈ Aᶜ, x v = 1 - a := by
    rw [← S.weight.sum_one, ← S.sum_A, ← Finset.sum_add_sum_compl A]; ring
  rw [← h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => S.weight.nonneg v
  rw [Finset.mem_compl]
  intro hvA
  refine S.indep _ (Finset.mem_filter.1 hv).2 ?_
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl <;> assumption

/-! ### The objective function as a sum over pairs -/

theorem sum_ind (G : ThreeGraph V) (x : V → ℝ) (i j : V) (c d : ℝ) (hx : ∑ v, x v = 1) :
    ∑ v, x v * (c + ind G i j v * d) = c + G.w x i j * d := by
  have : ∀ v, x v * (c + ind G i j v * d) = x v * c + x v * ind G i j v * d := fun v => by ring
  simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, hx, w_eq, one_mul]

/-- The expectation of an objective function that depends on `i, j` and the number of edges `ijk, ijl, ijp`. -/
theorem E_moments (hx : IsWeight x) (c0 c1 c2 c3 : V → V → ℝ) :
    E x (fun i j k l p => c0 i j + ind G i j k * (c1 i j + ind G i j l * (c2 i j + ind G i j p * c3 i j))) =
      ∑ i, ∑ j, x i * x j * (c0 i j + G.w x i j * (c1 i j + G.w x i j * (c2 i j + G.w x i j * c3 i j))) := by
  unfold E
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e1 : ∀ k l, ∑ p, x p * (c0 i j + ind G i j k * (c1 i j + ind G i j l * (c2 i j + ind G i j p * c3 i j))) =
      c0 i j + ind G i j k * (c1 i j + ind G i j l * (c2 i j + G.w x i j * c3 i j)) := by
    intro k l
    have := sum_ind G x i j (c0 i j + ind G i j k * (c1 i j + ind G i j l * c2 i j)) (ind G i j k * (ind G i j l * c3 i j)) hx.sum_one
    refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) (this.trans ?_) <;> ring
  have e2 : ∀ k, ∑ l, x l * (c0 i j + ind G i j k * (c1 i j + ind G i j l * (c2 i j + G.w x i j * c3 i j))) =
      c0 i j + ind G i j k * (c1 i j + G.w x i j * (c2 i j + G.w x i j * c3 i j)) := by
    intro k
    have := sum_ind G x i j (c0 i j + ind G i j k * c1 i j) (ind G i j k * (c2 i j + G.w x i j * c3 i j)) hx.sum_one
    refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) (this.trans ?_) <;> ring
  have e3 := sum_ind G x i j (c0 i j) (c1 i j + G.w x i j * (c2 i j + G.w x i j * c3 i j)) hx.sum_one
  simp only [mul_assoc, ← Finset.mul_sum, e1, e2, e3]

/-- A majorant of `t ↦ max (t - c) 0` at all codegree weights bounds `S_(c)`. -/
theorem hinge_le (S : Setup G x A a) {c M : ℝ} (hM : 0 ≤ M) (c0 c1 c2 c3 : V → V → ℝ)
    (h : ∀ i j, M * max (G.w x i j - c) 0 ≤ c0 i j + G.w x i j * (c1 i j + G.w x i j * (c2 i j + G.w x i j * c3 i j))) :
    M * G.hinge x c ≤ E x (fun i j k l p => c0 i j + ind G i j k * (c1 i j + ind G i j l * (c2 i j + ind G i j p * c3 i j))) := by
  rw [E_moments S.weight]
  unfold ThreeGraph.hinge ThreeGraph.S
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h0 : 0 ≤ x i * x j := mul_nonneg (S.weight.nonneg i) (S.weight.nonneg j)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i j) h0)
  have h1 : 0 ≤ x i * x j * (M * max (G.w x i j - c) 0) := mul_nonneg h0 (mul_nonneg hM (le_max_right _ _))
  split_ifs
  · simpa using h1
  · exact le_of_eq (by ring)

/-! ### Bounds -/

/-- `∑ C(5, s) a^s (1 - a)^(5 - s) c_s(P, Q)` -/
noncomputable def bin (a P Q : ℝ) (cs : List (List ℤ)) : ℝ :=
  (1 - a) ^ 5 * ev P Q (nthZ (nth cs 0)) + 5 * a * (1 - a) ^ 4 * ev P Q (nthZ (nth cs 1))
    + 10 * a ^ 2 * (1 - a) ^ 3 * ev P Q (nthZ (nth cs 2)) + 10 * a ^ 3 * (1 - a) ^ 2 * ev P Q (nthZ (nth cs 3))
    + 5 * a ^ 4 * (1 - a) * ev P Q (nthZ (nth cs 4)) + a ^ 5 * ev P Q (nthZ (nth cs 5))

theorem bin_lit (a P Q : ℝ) (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 e0 e1 e2 e3 f0 f1 f2 f3 : ℤ) :
    bin a P Q [[a0, a1, a2, a3], [b0, b1, b2, b3], [c0, c1, c2, c3], [d0, d1, d2, d3], [e0, e1, e2, e3], [f0, f1, f2, f3]] =
      (1 - a) ^ 5 * (a0 * P ^ 3 + a1 * P ^ 2 * Q + a2 * P * Q ^ 2 + a3 * Q ^ 3)
      + 5 * a * (1 - a) ^ 4 * (b0 * P ^ 3 + b1 * P ^ 2 * Q + b2 * P * Q ^ 2 + b3 * Q ^ 3)
      + 10 * a ^ 2 * (1 - a) ^ 3 * (c0 * P ^ 3 + c1 * P ^ 2 * Q + c2 * P * Q ^ 2 + c3 * Q ^ 3)
      + 10 * a ^ 3 * (1 - a) ^ 2 * (d0 * P ^ 3 + d1 * P ^ 2 * Q + d2 * P * Q ^ 2 + d3 * Q ^ 3)
      + 5 * a ^ 4 * (1 - a) * (e0 * P ^ 3 + e1 * P ^ 2 * Q + e2 * P * Q ^ 2 + e3 * Q ^ 3)
      + a ^ 5 * (f0 * P ^ 3 + f1 * P ^ 2 * Q + f2 * P * Q ^ 2 + f3 * Q ^ 3) := rfl

/-- Coordinates in an interval. -/
theorem exists_PQ {lo hi : ℕ} (h : lo < hi) {a : ℝ} (h1 : (lo : ℝ) / 8192 ≤ a) (h2 : a ≤ (hi : ℝ) / 8192) :
    ∃ P Q : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧ P + Q = 1 ∧ 8192 * a = lo * P + hi * Q := by
  have h' : (0 : ℝ) < hi - lo := sub_pos.2 (by exact_mod_cast h)
  refine ⟨(hi - 8192 * a) / (hi - lo), (8192 * a - lo) / (hi - lo), div_nonneg (by linarith) h'.le, div_nonneg (by linarith) h'.le, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring

/-! ### The objective functions -/

theorem ev_one {P Q : ℝ} (h : P + Q = 1) : ev P Q one = 1 := by
  have h0 : one 0 = 1 := rfl
  have h1 : one 1 = 3 := rfl
  have h2 : one 2 = 3 := rfl
  have h3 : one 3 = 1 := rfl
  obtain rfl : Q = 1 - P := by linarith
  rw [ev, h0, h1, h2, h3]; push_cast; ring

theorem ev_mul_one {P Q : ℝ} (h : P + Q = 1) (m : ℤ) : (ev P Q fun c => one c * m) = m := by
  have : (ev P Q fun c => one c * m) = m * ev P Q one := by simp only [ev]; push_cast; ring
  rw [this, ev_one h, mul_one]

/-- The code of the colours of a pair, from the code of a triple. -/
theorem chi_code {a b c l : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hl : l < 4) :
    chi (4 * (a + (2 * b + 4 * c)) + l) = a + b ∧ (4 * (a + (2 * b + 4 * c)) + l) % 4 = l := by
  have : chi (4 * (a + (2 * b + 4 * c)) + l) = (4 * (a + (2 * b + 4 * c)) + l) / 4 % 2 + (4 * (a + (2 * b + 4 * c)) + l) / 8 % 2 := rfl
  rw [this]; constructor <;> omega

theorem gS_ev {P Q : ℝ} (h : P + Q = 1) (g : List (List ℤ)) {a b c l : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hl : l < 4) :
    ev P Q (gS g (4 * (a + (2 * b + 4 * c)) + l)) = 2 ^ 58 * (nthZ (nth g (a + b)) l / 2 ^ 20) := by
  obtain ⟨e1, e2⟩ := chi_code (c := c) ha hb hl
  have : gS g (4 * (a + (2 * b + 4 * c)) + l) = fun k => one k * (274877906944 * nthZ (nth g (chi (4 * (a + (2 * b + 4 * c)) + l)))
    ((4 * (a + (2 * b + 4 * c)) + l) % 4)) := rfl
  rw [this, e1, e2, ev_mul_one h]
  push_cast; ring

/-- `(g₀ + g₁ t + g₂ t² + g₃ t³) / 2 ^ 20` -/
noncomputable def cubic (l : List ℤ) (t : ℝ) : ℝ := (nthZ l 0 + nthZ l 1 * t + nthZ l 2 * t ^ 2 + nthZ l 3 * t ^ 3) / 2 ^ 20

theorem cubic_lit (a b c d : ℤ) (t : ℝ) : cubic [a, b, c, d] t = (a + b * t + c * t ^ 2 + d * t ^ 3) / 2 ^ 20 := rfl

/-- A sum of nonnegative terms on `[0, h]`. -/
theorem cub {t h t0 al be de rho sig : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ h) (h2 : 0 ≤ be) (h3 : 0 ≤ al * h + be) (h4 : 0 ≤ de) (h5 : 0 ≤ rho)
    (h6 : 0 ≤ rho + sig * h) : 0 ≤ (t - t0) ^ 2 * (al * t + be) + de * (t * (h - t)) + (rho + sig * t) := by
  have lin : ∀ u v : ℝ, 0 ≤ v → 0 ≤ u * h + v → 0 ≤ u * t + v := by
    intro u v hv hu
    rcases le_or_gt 0 u with h | h
    · positivity
    · nlinarith
  have a1 := mul_nonneg (sq_nonneg (t - t0)) (lin al be h2 h3)
  have a2 := mul_nonneg h4 (mul_nonneg h0 (sub_nonneg.2 h1))
  have a3 := lin sig rho h5 (by linarith)
  linarith

/-- The certificates for `S_(c)` with constant majorants. -/
theorem strict_hinge {B : Box} (hB : check B cls = true) {g : List (List ℤ)} (hg : B.g = gS g) (S : Setup G x A a)
    (hlt : B.lo < B.hi) (h1 : (B.lo : ℝ) / 8192 ≤ a) (h2 : a ≤ (B.hi : ℝ) / 8192) {c T : ℝ}
    (hA : ∀ t : ℝ, 0 ≤ t → t ≤ 1 - (B.lo : ℝ) / 8192 → max (t - c) 0 ≤ cubic (nth g 0) t)
    (hAB : ∀ t : ℝ, 0 ≤ t → t ≤ (B.hi : ℝ) / 8192 → max (t - c) 0 ≤ cubic (nth g 1) t)
    (hBB : ∀ t : ℝ, 0 ≤ t → t ≤ (B.hi : ℝ) / 8192 → max (t - c) 0 ≤ cubic (nth g 2) t)
    (hT : ∀ P Q : ℝ, 0 ≤ P → 0 ≤ Q → P + Q = 1 → 8192 * a = B.lo * P + B.hi * Q → bin a P Q B.cs < 120 * 2 ^ 58 * T) :
    G.hinge x c < T := by
  obtain ⟨P, Q, hP, hQ, hPQ, ha⟩ := exists_PQ hlt h1 h2
  have b1 := box_bound hB S.free S.weight S.indep hP hQ hPQ ha S.sum_A S.le
  have b2 := lt_of_le_of_lt b1 (hT P Q hP hQ hPQ ha)
  have b3 := hinge_le S (c := c) (M := 2 ^ 58) (by norm_num)
    (fun i j => 2 ^ 58 * (nthZ (nth g (kap A i + kap A j)) 0 / 2 ^ 20)) (fun i j => 2 ^ 58 * (nthZ (nth g (kap A i + kap A j)) 1 / 2 ^ 20))
    (fun i j => 2 ^ 58 * (nthZ (nth g (kap A i + kap A j)) 2 / 2 ^ 20)) (fun i j => 2 ^ 58 * (nthZ (nth g (kap A i + kap A j)) 3 / 2 ^ 20)) ?_
  · have e : ∀ i j k l p, ev P Q (FO B.g (iO (kap A) (ind G) i j k l p)) =
        2 ^ 58 * (nthZ (nth g (kap A i + kap A j)) 0 / 2 ^ 20) + ind G i j k * (2 ^ 58 * (nthZ (nth g (kap A i + kap A j)) 1 / 2 ^ 20)
          + ind G i j l * (2 ^ 58 * (nthZ (nth g (kap A i + kap A j)) 2 / 2 ^ 20)
          + ind G i j p * (2 ^ 58 * (nthZ (nth g (kap A i + kap A j)) 3 / 2 ^ 20)))) := by
      intro i j k l p
      have := gS_ev hPQ g (c := kap A k) (kap_le A i) (kap_le A j) (show 0 < 4 by norm_num)
      rw [Nat.add_zero] at this
      rw [ev_FO P Q _ (kap_le A) (ind_good S.free).le_one, hg, this, gS_ev hPQ g (kap_le A i) (kap_le A j) (by norm_num),
        gS_ev hPQ g (kap_le A i) (kap_le A j) (by norm_num), gS_ev hPQ g (kap_le A i) (kap_le A j) (by norm_num)]
    simp only [e] at b2
    have : (2 : ℝ) ^ 58 * G.hinge x c < 2 ^ 58 * T := by linarith
    exact lt_of_mul_lt_mul_left this (by norm_num)
  · intro i j
    have key : max (G.w x i j - c) 0 ≤ cubic (nth g (kap A i + kap A j)) (G.w x i j) := by
      have w0 := S.w_nonneg i j
      have w1 := S.le i j
      have k0 : ∀ {v}, v ∈ A → kap A v = 0 := fun h => by simp [kap, h]
      have k1 : ∀ {v}, v ∉ A → kap A v = 1 := fun h => by simp [kap, h]
      by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
      · have := hA (G.w x i j) w0 (by have := S.w_AA hi hj; linarith)
        rw [k0 hi, k0 hj]; exact this
      · have := hAB (G.w x i j) w0 (by linarith)
        rw [k0 hi, k1 hj]; exact this
      · have := hAB (G.w x i j) w0 (by linarith)
        rw [k1 hi, k0 hj]; exact this
      · have := hBB (G.w x i j) w0 (by linarith)
        rw [k1 hi, k1 hj]; exact this
    calc (2 : ℝ) ^ 58 * max (G.w x i j - c) 0 ≤ 2 ^ 58 * cubic (nth g (kap A i + kap A j)) (G.w x i j) := by gcongr
      _ = _ := by unfold cubic; ring

/-! ### The majorants that depend on `a` -/

/-- `g_AB(t) = t - (1 - a) + (a - t) r(a - t)`, where `r(s) = (r₀ + r₁ s + r₂ s²) / 2 ^ 19`. -/
noncomputable def gAB (r0 r1 r2 : ℤ) (a t : ℝ) : ℝ := t - (1 - a) + (a - t) * ((r0 + r1 * (a - t) + r2 * (a - t) ^ 2) / 2 ^ 19)

/-- `g_BB(t) = t q(t)`, where `q(t) = (q₀ + q₁ t + q₂ t²) / 2 ^ 19`. -/
noncomputable def gBB (q0 q1 q2 : ℤ) (t : ℝ) : ℝ := t * ((q0 + q1 * t + q2 * t ^ 2) / 2 ^ 19)

/-- The coefficients of the majorants. -/
noncomputable def gc (r0 r1 r2 q0 q1 q2 : ℤ) (a : ℝ) : ℕ → ℕ → ℝ
  | 1, 0 => -(1 - a) + (r0 * a + r1 * a ^ 2 + r2 * a ^ 3) / 2 ^ 19
  | 1, 1 => 1 - (r0 + 2 * r1 * a + 3 * r2 * a ^ 2) / 2 ^ 19
  | 1, 2 => (r1 + 3 * r2 * a) / 2 ^ 19
  | 1, 3 => -r2 / 2 ^ 19
  | 2, 1 => q0 / 2 ^ 19
  | 2, 2 => q1 / 2 ^ 19
  | 2, 3 => q2 / 2 ^ 19
  | _, _ => 0

theorem gT_ev {P Q : ℝ} (h : P + Q = 1) {lo hi : ℤ} (ha : 8192 * a = lo * P + hi * Q) (r0 r1 r2 q0 q1 q2 : ℤ) {u v c l : ℕ}
    (hu : u ≤ 1) (hv : v ≤ 1) (hl : l < 4) :
    ev P Q (gT lo hi r0 r1 r2 q0 q1 q2 (4 * (u + (2 * v + 4 * c)) + l)) = 2 ^ 58 * gc r0 r1 r2 q0 q1 q2 a (u + v) l := by
  obtain ⟨e1, e2⟩ := chi_code (c := c) hu hv hl
  obtain rfl : Q = 1 - P := by linarith
  obtain rfl : a = (lo * P + hi * (1 - P)) / 8192 := by linarith
  have huv : u + v ≤ 2 := by omega
  have e' : ∀ x k, gT lo hi r0 r1 r2 q0 q1 q2 x k = nthZ (nth
      [[],
       [524288 * (8192 * 8192) * (el2 lo (lo + hi) hi k - 8192 * one k) + r0 * (8192 * 8192) * el2 lo (lo + hi) hi k
          + (r1 * 8192 * el2 (lo * lo) (2 * (lo * hi)) (hi * hi) k
            + r2 * w3 (lo * (lo * lo)) (3 * (lo * (lo * hi))) (3 * (lo * (hi * hi))) (hi * (hi * hi)) k),
        (524288 - r0) * (8192 * (8192 * 8192)) * one k - 2 * (r1 * (8192 * 8192)) * el2 lo (lo + hi) hi k
          - 3 * (r2 * 8192) * el2 (lo * lo) (2 * (lo * hi)) (hi * hi) k,
        r1 * (8192 * (8192 * 8192)) * one k + 3 * (r2 * (8192 * 8192)) * el2 lo (lo + hi) hi k,
        -(r2 * (8192 * (8192 * 8192)) * one k)],
       [0, q0 * (8192 * (8192 * 8192)) * one k, q1 * (8192 * (8192 * 8192)) * one k, q2 * (8192 * (8192 * 8192)) * one k]]
      (chi x)) (x % 4) := fun _ _ => rfl
  have e := fun k => e' (4 * (u + (2 * v + 4 * c)) + l) k
  rw [e1, e2] at e
  simp only [ev, e]
  have w0 : ∀ a b c d : ℤ, w3 a b c d 0 = a := fun _ _ _ _ => rfl
  have w1 : ∀ a b c d : ℤ, w3 a b c d 1 = b := fun _ _ _ _ => rfl
  have w2 : ∀ a b c d : ℤ, w3 a b c d 2 = c := fun _ _ _ _ => rfl
  have w3' : ∀ a b c d : ℤ, w3 a b c d 3 = d := fun _ _ _ _ => rfl
  have l0 : ∀ a b c : ℤ, el2 a b c 0 = a := fun _ _ _ => rfl
  have l1 : ∀ a b c : ℤ, el2 a b c 1 = a + b := fun _ _ _ => rfl
  have l2 : ∀ a b c : ℤ, el2 a b c 2 = b + c := fun _ _ _ => rfl
  have l3 : ∀ a b c : ℤ, el2 a b c 3 = c := fun _ _ _ => rfl
  have o0 : one 0 = 1 := rfl
  have o1 : one 1 = 3 := rfl
  have o2 : one 2 = 3 := rfl
  have o3 : one 3 = 1 := rfl
  have n0 : ∀ (a b c : List ℤ), nth [a, b, c] 0 = a := fun _ _ _ => rfl
  have n1 : ∀ (a b c : List ℤ), nth [a, b, c] 1 = b := fun _ _ _ => rfl
  have n2 : ∀ (a b c : List ℤ), nth [a, b, c] 2 = c := fun _ _ _ => rfl
  have m0 : ∀ (a b c d : ℤ), nthZ [a, b, c, d] 0 = a := fun _ _ _ _ => rfl
  have m1 : ∀ (a b c d : ℤ), nthZ [a, b, c, d] 1 = b := fun _ _ _ _ => rfl
  have m2 : ∀ (a b c d : ℤ), nthZ [a, b, c, d] 2 = c := fun _ _ _ _ => rfl
  have m3 : ∀ (a b c d : ℤ), nthZ [a, b, c, d] 3 = d := fun _ _ _ _ => rfl
  generalize u + v = m at huv ⊢
  interval_cases m <;> interval_cases l <;>
    simp only [n0, n1, n2, m0, m1, m2, m3, w0, w1, w2, w3', l0, l1, l2, l3, o0, o1, o2, o3, gc, nthZ_nil] <;> push_cast <;> ring

/-- The certificates for `S_(1 - a)`. -/
theorem tight_hinge {B : Box} (hB : check B cls = true) {r0 r1 r2 q0 q1 q2 : ℤ} (hg : B.g = gT B.lo B.hi r0 r1 r2 q0 q1 q2)
    (S : Setup G x A a) (hlt : B.lo < B.hi) (h1 : (B.lo : ℝ) / 8192 ≤ a) (h2 : a ≤ (B.hi : ℝ) / 8192) {T : ℝ}
    (hAB : ∀ t : ℝ, 0 ≤ t → t ≤ a → max (t - (1 - a)) 0 ≤ gAB r0 r1 r2 a t)
    (hBB : ∀ t : ℝ, 0 ≤ t → t ≤ a → max (t - (1 - a)) 0 ≤ gBB q0 q1 q2 t)
    (hT : ∀ P Q : ℝ, P + Q = 1 → 8192 * a = B.lo * P + B.hi * Q → bin a P Q B.cs = 120 * 2 ^ 58 * T) :
    G.hinge x (1 - a) ≤ T := by
  obtain ⟨P, Q, hP, hQ, hPQ, ha⟩ := exists_PQ hlt h1 h2
  have b2 : 120 * E x (fun i j k l p => ev P Q (FO B.g (iO (kap A) (ind G) i j k l p))) ≤ 120 * 2 ^ 58 * T := by
    rw [← hT P Q hPQ ha]; exact box_bound hB S.free S.weight S.indep hP hQ hPQ ha S.sum_A S.le
  have ha' : 8192 * a = ((B.lo : ℤ) : ℝ) * P + ((B.hi : ℤ) : ℝ) * Q := by push_cast; exact ha
  have b3 := hinge_le S (c := 1 - a) (M := 2 ^ 58) (by norm_num)
    (fun i j => 2 ^ 58 * gc r0 r1 r2 q0 q1 q2 a (kap A i + kap A j) 0) (fun i j => 2 ^ 58 * gc r0 r1 r2 q0 q1 q2 a (kap A i + kap A j) 1)
    (fun i j => 2 ^ 58 * gc r0 r1 r2 q0 q1 q2 a (kap A i + kap A j) 2) (fun i j => 2 ^ 58 * gc r0 r1 r2 q0 q1 q2 a (kap A i + kap A j) 3) ?_
  · have e : ∀ i j k l p, ev P Q (FO B.g (iO (kap A) (ind G) i j k l p)) =
        2 ^ 58 * gc r0 r1 r2 q0 q1 q2 a (kap A i + kap A j) 0 + ind G i j k * (2 ^ 58 * gc r0 r1 r2 q0 q1 q2 a (kap A i + kap A j) 1
          + ind G i j l * (2 ^ 58 * gc r0 r1 r2 q0 q1 q2 a (kap A i + kap A j) 2
          + ind G i j p * (2 ^ 58 * gc r0 r1 r2 q0 q1 q2 a (kap A i + kap A j) 3))) := by
      intro i j k l p
      have := gT_ev hPQ ha' r0 r1 r2 q0 q1 q2 (c := kap A k) (kap_le A i) (kap_le A j) (show 0 < 4 by norm_num)
      rw [Nat.add_zero] at this
      rw [ev_FO P Q _ (kap_le A) (ind_good S.free).le_one, hg, this, gT_ev hPQ ha' r0 r1 r2 q0 q1 q2 (kap_le A i) (kap_le A j) (by norm_num),
        gT_ev hPQ ha' r0 r1 r2 q0 q1 q2 (kap_le A i) (kap_le A j) (by norm_num), gT_ev hPQ ha' r0 r1 r2 q0 q1 q2 (kap_le A i) (kap_le A j) (by norm_num)]
    simp only [e] at b2
    have : (2 : ℝ) ^ 58 * G.hinge x (1 - a) ≤ 2 ^ 58 * T := by linarith
    exact le_of_mul_le_mul_left this (by norm_num)
  · intro i j
    have w0 := S.w_nonneg i j
    have w1 := S.le i j
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp only [kap, hi, hj, ↓reduceIte, gc]
    · have := S.w_AA hi hj
      rw [max_eq_right (by linarith)]; simp
    · refine le_trans (mul_le_mul_of_nonneg_left (hAB _ w0 w1) (by norm_num)) (le_of_eq ?_)
      unfold gAB; ring
    · refine le_trans (mul_le_mul_of_nonneg_left (hAB _ w0 w1) (by norm_num)) (le_of_eq ?_)
      unfold gAB; ring
    · refine le_trans (mul_le_mul_of_nonneg_left (hBB _ w0 w1) (by norm_num)) (le_of_eq ?_)
      unfold gBB; ring

end Three.Cert
