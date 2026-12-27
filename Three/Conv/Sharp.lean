import Three.Conv.Basic

/-! # Theorem 1.1 is asymptotically sharp -/

namespace Three.Conv

open Finset Filter Topology

/-- An admissible function is continuous inside `[0, 1]` (it may jump at `1`). -/
theorem adm_continuousAt {φ : ℝ → ℝ} (h : Admissible φ) {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : ContinuousAt φ a := by
  have := h.convex.continuousOn_interior
  rw [interior_Icc] at this
  exact this.continuousAt (Ioo_mem_nhds h0 h1)

/-- `2 f(⌊a n⌋) / n²` tends to `F φ a`. -/
theorem tendsto_f {φ : ℝ → ℝ} (h : Admissible φ) {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    Tendsto (fun n : ℕ => f φ n ⌊a * n⌋₊ / ((n : ℝ) ^ 2 / 2)) atTop (𝓝 (F φ a)) := by
  have hu : Tendsto (fun n : ℕ => (⌊a * n⌋₊ : ℝ) / n) atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop h0.le).comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hv : Tendsto (fun n : ℕ => (⌊a * n⌋₊ : ℝ) / n - 1 / n) atTop (𝓝 a) := by simpa using hu.sub hi
  have hw : Tendsto (fun n : ℕ => 1 - (⌊a * n⌋₊ : ℝ) / n) atTop (𝓝 (1 - a)) := hu.const_sub 1
  have e1 := (adm_continuousAt h h0 h1).tendsto.comp hv
  have e2 := (adm_continuousAt h (sub_pos.2 h1) (by linarith)).tendsto.comp hw
  have e3 := ((hu.mul hv).mul e2).add (((hu.const_mul 2).mul hw).mul e1)
  have e4 : a * a * φ (1 - a) + 2 * a * (1 - a) * φ a = F φ a := by unfold F; ring
  rw [e4] at e3
  refine e3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e5 : ((n : ℝ) - ⌊a * n⌋₊) / n = 1 - (⌊a * n⌋₊ : ℝ) / n := by field_simp
  have e6 : ((⌊a * n⌋₊ : ℝ) - 1) / n = (⌊a * n⌋₊ : ℝ) / n - 1 / n := by ring
  unfold f
  rw [e5, e6, Nat.cast_choose_two]
  simp only [Function.comp_apply]
  field_simp

/-- The bound of Theorem 1.1 is asymptotically best possible. -/
theorem sharp_of (hs : SumOdd) : Sharp := by
  intro φ h ε hε
  obtain ⟨_, ⟨a, ha, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup ((Set.nonempty_Icc.2 zero_le_one).image (F φ)) (sub_lt_self (M φ) hε)
  change M φ - ε < F φ a at hlt
  by_cases h01 : 0 < a ∧ a < 1
  · obtain ⟨h0, h1⟩ := h01
    have e1 := (tendsto_f h h0 h1).eventually (lt_mem_nhds hlt)
    have e2 : ∀ᶠ n : ℕ in atTop, 1 ≤ a * n :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop h0).eventually_ge_atTop 1
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((e1.and e2).and (eventually_gt_atTop 0))
    refine ⟨n₀, fun n hn => ?_⟩
    obtain ⟨⟨h2, h3⟩, h4⟩ := hn₀ n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h4
    have hm : ⌊a * n⌋₊ ≤ (univ : Finset (Fin n)).card := by
      rw [card_univ, Fintype.card_fin]
      exact Nat.floor_le_of_le (by nlinarith)
    obtain ⟨A, -, hA⟩ := exists_subset_card_eq hm
    refine ⟨odd A, Exact.odd_free A, ?_⟩
    rw [hs φ n A (by rw [hA]; exact (Nat.one_le_floor_iff _).2 h3) h.zero, hA]
    rw [lt_div_iff₀ (by positivity)] at h2
    linarith
  · -- `F φ` vanishes at `0` and `1`
    have hF : F φ a = 0 := by
      have : a = 0 ∨ a = 1 := by
        by_contra hc
        push Not at hc
        exact h01 ⟨lt_of_le_of_ne ha.1 (Ne.symm hc.1), lt_of_le_of_ne ha.2 hc.2⟩
      rcases this with rfl | rfl <;> simp [F, h.zero]
    refine ⟨0, fun n _ => ⟨odd ∅, Exact.odd_free ∅, ?_⟩⟩
    have h2 : 0 ≤ (odd (∅ : Finset (Fin n))).sum φ := by
      unfold ThreeGraph.sum
      refine mul_nonneg (by norm_num) (sum_nonneg fun i _ => sum_nonneg fun j _ => ?_)
      split_ifs
      · exact le_rfl
      · exact adm_nonneg h (by positivity) (div_le_one_of_le₀ (Exact.codeg_le_card _ i j) (by positivity))
    refine le_trans ?_ h2
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

/-- The same without the hypothesis, from the value of the sum for `odd A` in `Three/Exact/Basic.lean`. -/
theorem sharp : Sharp := sharp_of fun φ n A _ h0 => by simpa using Exact.sum_odd_eq A h0

end Three.Conv
