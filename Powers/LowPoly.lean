import Powers.LowCert.One
import Powers.LowCert.TwoA
import Powers.LowCert.TwoB
import Powers.LowCert.TwoC
import Powers.LowCert.Uni

/-!
# The two polynomial inequalities for `1 ≤ p ≤ 8/5`, for all `τ`

Both functions are affine in `τ`, so the certificates for `τ = 0` and for `τ = tm c` are enough.
-/

namespace Powers.Low

theorem tm_pos {c : ℝ} (h2 : c ≤ 1 / 2) : 0 < tm c := by unfold tm; nlinarith [sq_nonneg c]

theorem kk_lt {c : ℝ} (h1 : 0 ≤ c) : 0 < 1 - kk c := by unfold kk; linarith

theorem kk_pos {c : ℝ} (h2 : c ≤ 1 / 2) : 0 < kk c := by unfold kk; linarith

/-- The first inequality. -/
theorem P_ge {c τ X : ℝ} (h1 : 0 ≤ c) (h2 : c ≤ 1 / 2) (t1 : 0 ≤ τ) (t2 : τ ≤ tm c) (x1 : 0 ≤ X) (x2 : (1 - kk c) * X ≤ c) : 1 / 1000 ≤ P c τ X := by
  have ht := tm_pos h2
  have hk := kk_lt h1
  obtain ⟨r, r1, r2, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ (1 - kk c) * X = c * r := by
    rcases h1.eq_or_lt with h0 | h0
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩
      have := mul_nonneg hk.le x1
      rw [← h0] at x2 this ⊢
      linarith
    · refine ⟨(1 - kk c) * X / c, div_nonneg (mul_nonneg hk.le x1) h1, (div_le_one h0).2 x2, ?_⟩
      field_simp
  have k3 : 0 < (1 - kk c) ^ 3 := pow_pos hk 3
  have a1 : 0 ≤ P c (tm c) X - 1 / 1000 := by
    refine nonneg_of_mul_nonneg_right ?_ k3
    rw [qMax_eq hr]
    exact qMax_nonneg h1 h2 r1 r2
  have a0 : 0 ≤ P c 0 X - 1 / 1000 := by
    refine nonneg_of_mul_nonneg_right ?_ k3
    rw [qZero_eq hr]
    exact qZero_nonneg h1 h2 r1 r2
  have e : tm c * (P c τ X - 1 / 1000) = (tm c - τ) * (P c 0 X - 1 / 1000) + τ * (P c (tm c) X - 1 / 1000) := by
    generalize tm c = t
    simp only [P]
    ring
  have h3 : 0 ≤ tm c * (P c τ X - 1 / 1000) := by
    rw [e]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 t2) a0) (mul_nonneg t1 a1)
  linarith [nonneg_of_mul_nonneg_right h3 ht]

/-- The range of `u`. -/
theorem u_le {c τ Z u : ℝ} (h1 : 0 ≤ c) (h2 : c ≤ 1 / 2) (t1 : 0 ≤ τ) (t2 : τ ≤ tm c) (z1 : 0 ≤ Z)
    (hu : (1 + l1 c τ) * u ≤ (l2 c τ - l1 c τ) * Z) (hl : 0 ≤ l1 c τ) : u ≤ zt c * Z := by
  have ht := tm_pos h2
  have e : tm c * (zt c * (1 + l1 c τ) - (l2 c τ - l1 c τ)) =
      (tm c - τ) * (zt c * (1 + l1 c 0) - (l2 c 0 - l1 c 0)) + τ * (zt c * (1 + l1 c (tm c)) - (l2 c (tm c) - l1 c (tm c))) := by
    generalize tm c = t
    simp only [l1, l2]
    ring
  have h3 : 0 ≤ tm c * (zt c * (1 + l1 c τ) - (l2 c τ - l1 c τ)) := by
    rw [e]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 t2) (sub_nonneg.2 (zt_zero h1 h2))) (mul_nonneg t1 (sub_nonneg.2 (zt_max h1 h2)))
  have h4 := mul_nonneg (nonneg_of_mul_nonneg_right h3 ht) z1
  exact le_of_mul_le_mul_left (by linarith) (show 0 < 1 + l1 c τ by linarith)

/-- The second inequality. -/
theorem H_ge {c τ μ Z u : ℝ} (h1 : 0 ≤ c) (h2 : c ≤ 1 / 2) (t1 : 0 ≤ τ) (t2 : τ ≤ tm c) (hμ : μ = 1 - c * τ ∨ μ = l2 c τ) (z1 : 0 ≤ Z)
    (z2 : Z ≤ (1 - c) / 2) (u1 : 0 ≤ u) (hu : (1 + l1 c τ) * u ≤ (l2 c τ - l1 c τ) * Z) (hl : 0 ≤ l1 c τ) (hG : 0 < Z) : 0 ≤ H c τ μ Z u := by
  have ht := tm_pos h2
  have hb : 0 < (1 - c) / 2 := by linarith
  have hu' := u_le h1 h2 t1 t2 z1 hu hl
  obtain ⟨z, z3, z4, hz⟩ : ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ Z = (1 - c) / 2 * z :=
    ⟨Z / ((1 - c) / 2), div_nonneg z1 hb.le, (div_le_one hb).2 z2, by rw [mul_comm, div_mul_cancel₀ _ hb.ne']⟩
  obtain ⟨v, v1, v2, hv⟩ : ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ u = zt c * Z * v := by
    rcases (u1.trans hu').eq_or_lt with h0 | h0
    · exact ⟨0, le_rfl, zero_le_one, by rw [mul_zero]; exact le_antisymm (hu'.trans h0.symm.le) u1⟩
    · exact ⟨u / (zt c * Z), div_nonneg u1 h0.le, (div_le_one h0).2 hu', by rw [mul_comm, div_mul_cancel₀ _ h0.ne']⟩
  have key : ∀ m₀ m₁ m : ℝ, tm c * m = (tm c - τ) * m₀ + τ * m₁ → 0 ≤ H c 0 m₀ Z u → 0 ≤ H c (tm c) m₁ Z u → 0 ≤ H c τ m Z u := by
    intro m₀ m₁ m hm a0 a1
    have e : tm c * H c τ m Z u = (tm c - τ) * H c 0 m₀ Z u + τ * H c (tm c) m₁ Z u := by
      have e1 : tm c * H c τ m Z u = tm c * H c τ 0 Z u + 3 * ((1 + c) / 2 - Z - u) * Z ^ 2 * (tm c * m) := by simp only [H]; ring
      rw [e1, hm]
      generalize tm c = t
      simp only [H, l1, l2]
      ring
    refine nonneg_of_mul_nonneg_right ?_ ht
    rw [e]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 t2) a0) (mul_nonneg t1 a1)
  rcases hμ with rfl | rfl
  · refine key (1 - c * 0) (1 - c * tm c) _ (by ring) ?_ ?_
    · rw [hv, hz]; exact hRhoZero_nonneg h1 h2 z3 z4 v1 v2
    · rw [hv, hz]; exact hRhoMax_nonneg h1 h2 z3 z4 v1 v2
  · refine key (l2 c 0) (l2 c (tm c)) _ (by simp only [l2]; ring) ?_ ?_
    · rw [hv, hz]; exact hLZero_nonneg h1 h2 z3 z4 v1 v2
    · rw [hv, hz]; exact hLMax_nonneg h1 h2 z3 z4 v1 v2

end Powers.Low
