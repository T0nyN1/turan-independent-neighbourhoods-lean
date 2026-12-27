import PowersFive.Steps

/-!
# Points where `F_{k,p}` is close to its maximum are close to the maximiser, uniformly for `1 ≤ P₀ ≤ p ≤ P`

Only the uniqueness of the maximiser is used; its continuity in `p` is not needed.
-/

namespace PowersFive.Tr

open Finset Powers

/-- `F_{k,p}(a)` is continuous in `(p, a)`. -/
theorem F_joint_cont (k : ℕ) : ContinuousOn (fun x : ℝ × ℝ => F k x.1 x.2) (Set.Ici 1 ×ˢ Set.univ) := by
  have hg : ∀ j : ℕ, Continuous fun a : ℝ => g k j a := fun j => by
    by_cases h1 : Odd j
    · simp only [g, h1, ite_true]; exact continuous_id
    · by_cases h2 : j + 1 < k
      · simp only [g, h1, h2, ite_true, ite_false]; exact continuous_const.sub continuous_id
      · simp only [g, h1, h2, ite_false]; exact continuous_const
  have hc : ∀ j : ℕ, Continuous fun x : ℝ × ℝ => x.2 ^ (k - 1 - j) * (1 - x.2) ^ j / (((k - 1 - j).factorial : ℝ) * (j.factorial : ℝ)) := fun j =>
    ((continuous_snd.pow _).mul ((continuous_const.sub continuous_snd).pow _)).div_const _
  have ht : ∀ j : ℕ, ContinuousOn (fun x : ℝ × ℝ => g k j x.2 ^ x.1) (Set.Ici 1 ×ˢ Set.univ) := fun j =>
    ContinuousOn.rpow ((hg j).comp continuous_snd).continuousOn continuousOn_fst fun x hx => Or.inr (zero_lt_one.trans_le hx.1)
  exact continuousOn_finsetSum _ fun j _ => (hc j).continuousOn.mul (ht j)

/-- The maximiser of `F_{5,p}` is unique for `p` in `[P₀, P]`. -/
def UniqueOn (P₀ P : ℝ) : Prop :=
  ∀ p : ℝ, P₀ ≤ p → p ≤ P → ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ a' ∈ Set.Icc (0 : ℝ) 1, F 5 p a = lam 5 p → F 5 p a' = lam 5 p → a = a'

theorem uniqueOn_of (h : SplitFive) {P₀ P : ℝ} (hP₀ : 1 ≤ P₀) : UniqueOn P₀ P := by
  intro p hp _ a ha a' ha' h1 h2
  have hp1 : 1 ≤ p := hP₀.trans hp
  exact (h.1 p hp1).unique ⟨ha, fun b hb => by rw [h1]; exact F_le_lam (by linarith) hb⟩
    ⟨ha', fun b hb => by rw [h2]; exact F_le_lam (by linarith) hb⟩

theorem near_max {P₀ P : ℝ} (hP₀ : 1 ≤ P₀) (hU : UniqueOn P₀ P) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : ℝ, P₀ ≤ p → p ≤ P → ∀ a ∈ Set.Icc (0 : ℝ) 1, lam 5 p - F 5 p a ≤ η →
      ∀ α ∈ Set.Icc (0 : ℝ) 1, F 5 p α = lam 5 p → |a - α| ≤ ζ := by
  obtain ⟨B, hB⟩ : ∃ B : Set (ℝ × ℝ × ℝ), B = Set.Icc P₀ P ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := ⟨_, rfl⟩
  have hBc : IsCompact B := by rw [hB]; exact isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hmem : ∀ x ∈ B, (P₀ ≤ x.1 ∧ x.1 ≤ P) ∧ x.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧ x.2.2 ∈ Set.Icc (0 : ℝ) 1 := fun x hx => by
    rw [hB] at hx; exact ⟨hx.1, hx.2.1, hx.2.2⟩
  have c1 : ContinuousOn (fun x : ℝ × ℝ × ℝ => F 5 x.1 x.2.1) B :=
    (F_joint_cont 5).comp (f := fun x : ℝ × ℝ × ℝ => (x.1, x.2.1)) (by fun_prop) fun x hx => ⟨hP₀.trans (hmem x hx).1.1, Set.mem_univ _⟩
  have c2 : ContinuousOn (fun x : ℝ × ℝ × ℝ => F 5 x.1 x.2.2) B :=
    (F_joint_cont 5).comp (f := fun x : ℝ × ℝ × ℝ => (x.1, x.2.2)) (by fun_prop) fun x hx => ⟨hP₀.trans (hmem x hx).1.1, Set.mem_univ _⟩
  have c3 : ∀ b : ℝ, ContinuousOn (fun x : ℝ × ℝ × ℝ => F 5 x.1 b) B := fun b =>
    (F_joint_cont 5).comp (f := fun x : ℝ × ℝ × ℝ => (x.1, b)) (by fun_prop) fun x hx => ⟨hP₀.trans (hmem x hx).1.1, Set.mem_univ _⟩
  -- the triples `(p, a, α)` where `α` is a maximiser at distance at least `ζ` from `a`
  obtain ⟨K, hK⟩ : ∃ K : Set (ℝ × ℝ × ℝ), K = (B ∩ {x | ζ ≤ |x.2.1 - x.2.2|}) ∩ ⋂ b : Set.Icc (0 : ℝ) 1, (B ∩ {x | F 5 x.1 b ≤ F 5 x.1 x.2.2}) :=
    ⟨_, rfl⟩
  have hKc : IsCompact K := by
    rw [hK]
    refine (hBc.inter_right ?_).inter_right (isClosed_iInter fun b => ?_)
    · exact isClosed_le continuous_const (by fun_prop)
    · have : B ∩ {x : ℝ × ℝ × ℝ | F 5 x.1 b ≤ F 5 x.1 x.2.2} = B ∩ (fun x : ℝ × ℝ × ℝ => F 5 x.1 x.2.2 - F 5 x.1 b) ⁻¹' Set.Ici 0 := by
        ext x; simp
      rw [this]
      exact (c2.sub (c3 b)).preimage_isClosed_of_isClosed hBc.isClosed isClosed_Ici
  have hKmem : ∀ p a α : ℝ, P₀ ≤ p → p ≤ P → a ∈ Set.Icc (0 : ℝ) 1 → α ∈ Set.Icc (0 : ℝ) 1 → F 5 p α = lam 5 p → ζ ≤ |a - α| → (p, a, α) ∈ K := by
    intro p a α h1 h2 h3 h4 h5 h6
    have hx : (p, a, α) ∈ B := by rw [hB]; exact ⟨⟨h1, h2⟩, h3, h4⟩
    rw [hK]
    refine ⟨⟨hx, h6⟩, Set.mem_iInter.2 fun b => ⟨hx, ?_⟩⟩
    change F 5 p b ≤ F 5 p α
    rw [h5]; exact F_le_lam (by linarith) b.2
  rcases K.eq_empty_or_nonempty with h0 | hne
  · refine ⟨1, one_pos, fun p h1 h2 a ha _ α hα h => ?_⟩
    by_contra hc
    exact Set.notMem_empty _ (h0 ▸ hKmem p a α h1 h2 ha hα h (not_le.1 hc).le)
  · have hKB : K ⊆ B := by rw [hK]; exact fun x hx => hx.1.1
    obtain ⟨x, hx, hmin⟩ := hKc.exists_isMinOn hne ((c2.sub c1).mono hKB)
    obtain ⟨⟨hx1, hx2⟩, hx3, hx4⟩ := hmem x (hKB hx)
    have hx5 : F 5 x.1 x.2.2 = lam 5 x.1 := by
      refine le_antisymm (F_le_lam (by linarith) hx4) (lam_le_of fun b hb => ?_)
      rw [hK] at hx
      exact (Set.mem_iInter.1 hx.2 ⟨b, hb⟩).2
    have hx6 : ζ ≤ |x.2.1 - x.2.2| := by rw [hK] at hx; exact hx.1.2
    refine ⟨(F 5 x.1 x.2.2 - F 5 x.1 x.2.1) / 2, ?_, fun p h1 h2 a ha hle α hα h => ?_⟩
    · have h7 := F_le_lam (k := 5) (show 0 < x.1 by linarith) hx3
      have h8 : F 5 x.1 x.2.1 ≠ lam 5 x.1 := fun h => by
        rw [hU x.1 hx1 hx2 _ hx3 _ hx4 h hx5, sub_self, abs_zero] at hx6
        linarith
      have := lt_of_le_of_ne h7 h8
      rw [hx5]; linarith
    · by_contra hc
      have h9 : F 5 x.1 x.2.2 - F 5 x.1 x.2.1 ≤ F 5 p α - F 5 p a :=
        isMinOn_iff.1 hmin (p, a, α) (hKmem p a α h1 h2 ha hα h (not_le.1 hc).le)
      have h10 := F_le_lam (k := 5) (show 0 < x.1 by linarith) hx3
      have h8 : F 5 x.1 x.2.1 ≠ lam 5 x.1 := fun h => by
        rw [hU x.1 hx1 hx2 _ hx3 _ hx4 h hx5, sub_self, abs_zero] at hx6
        linarith
      have := lt_of_le_of_ne h10 h8
      rw [h] at h9
      linarith

end PowersFive.Tr
