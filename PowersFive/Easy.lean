import PowersFive.Easy.Table

/-!
# Part Easy: small `a` and large `a`

* `rangeLo : RangeLo`, `rangeHi : RangeHi`: the regions `a ≤ loA p` and `a ≥ hiA p` for all `p ≤ 511/100`.
* `loStrip : LoStrip`, `hiStrip : HiStrip`: the same for a strip `P₀ ≤ p ≤ P` and one number `v`.
* `lo_node`, `hi_node`: the same with the entries of the tables; `values`, `mono`: `loA` and `hiA` at the nodes, monotonicity.
* `lo_of`, `hi_of` (`Easy/Criteria.lean`): the criteria for other nodes.
-/

namespace PowersFive.Easy

open Finset Powers

theorem values : Values := by
  intro i
  have h : 100 * (1 + (i : ℝ) / 100 - 1) = i := by ring
  unfold loA hiA
  rw [h, Nat.floor_natCast, Nat.ceil_natCast]
  exact ⟨rfl, rfl⟩

theorem step_mono {f : ℕ → ℕ} {m : ℕ} (h : ∀ i < m, f i ≤ f (i + 1)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) : f i ≤ f j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h j (by omega))

theorem loN_step : ∀ i < 411, loN.getD i 0 ≤ loN.getD (i + 1) 0 := by decide +kernel

theorem hiN_step : ∀ i < 411, hiN.getD i 1001 ≤ hiN.getD (i + 1) 1001 := by decide +kernel

theorem floor_le {p : ℝ} (hp : p ≤ 511 / 100) : ⌊100 * (p - 1)⌋₊ ≤ 411 := by
  refine Nat.floor_le_of_le ?_
  push_cast; linarith

theorem ceil_le {p : ℝ} (hp : p ≤ 511 / 100) : ⌈100 * (p - 1)⌉₊ ≤ 411 := by
  refine Nat.ceil_le.2 ?_
  push_cast; linarith

theorem mono : Mono := by
  constructor
  · intro p _ q hq hpq
    have h1 : ⌊100 * (p - 1)⌋₊ ≤ ⌊100 * (q - 1)⌋₊ := Nat.floor_mono (by linarith)
    have h2 := step_mono (f := fun i => loN.getD i 0) loN_step h1 (floor_le hq.2)
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 h2) (by norm_num)
  · intro p _ q hq hpq
    have h1 : ⌈100 * (p - 1)⌉₊ ≤ ⌈100 * (q - 1)⌉₊ := Nat.ceil_mono (by linarith)
    have h2 := step_mono (f := fun i => hiN.getD i 1001) hiN_step h1 (ceil_le hq.2)
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 h2) (by norm_num)

/-- Small `a`. -/
theorem rangeLo : RangeLo := by
  intro P₀ hP
  let Q : ℕ → Set (ℝ × ℝ) := fun i => if i = 0 then {q | P₀ ≤ q.1 ∧ q.1 ≤ 6 ∧ 0 < q.2 ∧ q.2 ≤ 529 / 1000} else
    {q | 1 + (i : ℝ) / 100 ≤ q.1 ∧ q.1 ≤ 6 ∧ 0 < q.2 ∧ q.2 ≤ ((loN.getD i 0 : ℕ) : ℝ) / 1000}
  have h : RangeOn (⋃ i ∈ range 412, Q i) := by
    refine RangeOn.biUnion _ Q fun i hi => ?_
    by_cases h0 : i = 0
    · simp only [Q, h0, ite_true]; exact lo_near_one hP
    · simp only [Q, h0, ite_false]; exact lo_node h0 (mem_range.1 hi)
  refine h.mono fun q hq => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have hi : ⌊100 * (q.1 - 1)⌋₊ < 412 := Nat.lt_succ_of_le (floor_le h2)
  refine Set.mem_iUnion₂.2 ⟨_, mem_range.2 hi, ?_⟩
  unfold loA at h4
  have h5 : (⌊100 * (q.1 - 1)⌋₊ : ℝ) ≤ 100 * (q.1 - 1) := Nat.floor_le (by linarith)
  generalize ⌊100 * (q.1 - 1)⌋₊ = i at h4 h5 ⊢
  by_cases h0 : i = 0
  · simp only [Q, h0, ite_true]
    rw [h0] at h4
    refine ⟨h1, by linarith, h3, h4.trans (le_of_eq ?_)⟩
    have : loN.getD 0 0 = 529 := rfl
    rw [this]; norm_num
  · simp only [Q, h0, ite_false]
    exact ⟨by linarith, by linarith, h3, h4⟩

/-- Large `a`. -/
theorem rangeHi : RangeHi := by
  have h : RangeOn (⋃ i ∈ range 412, {q : ℝ × ℝ | 1 ≤ q.1 ∧ q.1 ≤ 1 + (i : ℝ) / 100 ∧ ((hiN.getD i 1001 : ℕ) : ℝ) / 1000 ≤ q.2 ∧ q.2 ≤ 1}) :=
    RangeOn.biUnion _ _ fun i hi => hi_node (mem_range.1 hi)
  refine h.mono fun q hq => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hq
  refine Set.mem_iUnion₂.2 ⟨⌈100 * (q.1 - 1)⌉₊, mem_range.2 (Nat.lt_succ_of_le (ceil_le h2)), h1, ?_, h3, h4⟩
  have h5 := Nat.le_ceil (100 * (q.1 - 1))
  linarith

/-- Small `a` in a strip. -/
theorem loStrip : LoStrip := by
  intro P₀ P v hP₀ hP hv
  refine (rangeLo P₀ hP₀).mono fun q hq => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have h5 := mono.1 ⟨hP₀.le, by linarith⟩ ⟨by linarith, by linarith⟩ h1
  exact ⟨h1, by linarith, h3, h4.trans (hv.trans h5)⟩

/-- Large `a` in a strip. -/
theorem hiStrip : HiStrip := by
  intro P₀ P v hP₀ hP hv
  refine rangeHi.mono fun q hq => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have h5 := mono.2 ⟨by linarith, by linarith⟩ ⟨by linarith, hP⟩ h2
  exact ⟨by linarith, by linarith, (h5.trans hv).trans h3, h4⟩

end PowersFive.Easy
