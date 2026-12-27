import PowersFive.Steps
import PowersFive.Sizes.Rate
import Powers.Sizes.Unique

/-!
# The number of extremal 5-graphs up to isomorphism (Corollary 7.3)
-/

namespace PowersFive.Sz

open Finset Powers
open Powers.Sz (Nearest card_compl' card_le' exists_card nbhd_map iso_symm iso_of_card nearest_close unif count_half two_nearest_iff)

/-- The largest codegree of `O(A, B)` is at most `|A| - 1` if `|B| < |A|`. -/
lemma codeg_le {n : ℕ} {A : Finset (Fin n)} (h : n < 2 * A.card) {T : Finset (Fin n)} (hT : T.card = 4) :
    ((odd 5 A).nbhd T).card ≤ A.card - 1 := by
  rw [card_nbhd_odd A (by omega), card_compl']
  have h3 : ¬ Odd 4 := by decide
  have h4 : typ A T ≤ 4 := hT ▸ Base.typ_le_card A T
  unfold oddCodeg
  split_ifs with h1 h2
  · have : typ A T ≠ 4 := fun h' => h3 (h' ▸ h1)
    omega
  · omega
  · omega

/-- The value `|A| - 1` is attained by the 4-sets with three vertices in `B`. -/
lemma exists_codeg {n : ℕ} {A : Finset (Fin n)} (h : A.card + 3 ≤ n) (h0 : 0 < A.card) :
    ∃ T : Finset (Fin n), T.card = 4 ∧ ((odd 5 A).nbhd T).card = A.card - 1 := by
  obtain ⟨T, hT, hT3⟩ := exists_subset_card_eq (s := univ \ A) (n := 3) (by rw [card_compl']; omega)
  obtain ⟨v, hv⟩ := card_pos.1 h0
  have hvT : v ∉ T := fun h' => (mem_sdiff.1 (hT h')).2 hv
  have h4 : (insert v T).card = 4 := by rw [card_insert_of_notMem hvT, hT3]
  refine ⟨insert v T, h4, ?_⟩
  have h1 : typ A (insert v T) = 3 := by
    rw [Base.typ_insert_mem hv]
    unfold typ
    rw [sdiff_eq_self_of_disjoint, hT3]
    exact disjoint_of_subset_left hT sdiff_disjoint
  rw [card_nbhd_odd A (by omega), h1]
  simp [oddCodeg, show Odd 3 by decide]

lemma card_le_of_iso {n : ℕ} {A A' : Finset (Fin n)} (h : Iso (odd 5 A) (odd 5 A')) (h1 : A.card + 3 ≤ n) (h2 : n < 2 * A'.card) :
    A.card ≤ A'.card := by
  rcases Nat.eq_zero_or_pos A.card with h0 | h0
  · omega
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨T, hT, hTA⟩ := exists_codeg h1 h0
  have h3 := codeg_le h2 (T := T.map σ.toEmbedding) (by rw [card_map, hT])
  rw [nbhd_map hσ, hTA] at h3
  omega

/-- For large `n` the best sizes lie between `n/2` and `n - 3`, uniformly for `p` in `[1, P]`. -/
lemma window {α : ℝ → ℝ} (hα : IsSplit α) {P : ℝ} {η : ℝ × ℝ → ℝ} (ha : AnalyticOnNhd ℝ η (Set.Icc 1 P ×ˢ {0}))
    (h0 : ∀ p ∈ Set.Icc 1 P, η (p, 0) = α p) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧ (∀ p ∈ Set.Icc 1 P, AnalyticAt ℝ η (p, 1 / n) ∧ 1 / 2 ≤ n * η (p, 1 / n)) ∧
      ∀ p ∈ Set.Icc 1 P, ∀ m : ℕ, Nearest m (n * η (p, 1 / n)) → n < 2 * m ∧ m + 3 ≤ n := by
  rcases lt_or_ge P 1 with hP | hP
  · exact ⟨1, fun n hn => ⟨hn, fun p hp => absurd (hp.1.trans hp.2) (not_le.2 hP), fun p hp => absurd (hp.1.trans hp.2) (not_le.2 hP)⟩⟩
  obtain ⟨β, hβ⟩ := exists_ext hα
  have hαP := (spec hα hP).2.1
  set c : ℝ := (1 + α P) / 2 with hc
  have hc1 : c < 1 := by linarith
  have hu := unif isCompact_Icc (K := Set.Icc 1 P) (P := fun p h => AnalyticAt ℝ η (p, h) ∧ 3 / 5 < η (p, h) ∧ η (p, h) < c) fun p hp => by
    have han := ha (p, 0) ⟨hp, rfl⟩
    have hle : α p ≤ α P := hβ.strictMono.monotoneOn (Set.mem_Ici.2 hp.1) (Set.mem_Ici.2 hP) hp.2
    have hge := (spec hα hp.1).1
    exact han.eventually_analyticAt.and ((han.continuousAt.eventually (lt_mem_nhds (by rw [h0 p hp]; linarith))).and
      (han.continuousAt.eventually (gt_mem_nhds (by rw [h0 p hp]; linarith))))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually hu)
  obtain ⟨N', hN'⟩ := exists_nat_gt (4 / (1 - c))
  refine ⟨max N (max N' 6), fun n hn => ?_⟩
  have hn6 : 6 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have h6 : (6 : ℝ) ≤ n := by exact_mod_cast hn6
  have h3 : (N' : ℝ) ≤ n := by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  rw [div_lt_iff₀ (by linarith)] at hN'
  have h4 : 4 < (n : ℝ) * (1 - c) := hN'.trans_le (by gcongr)
  have key := hN n (le_trans (le_max_left _ _) hn)
  refine ⟨by omega, fun p hp => ⟨(key p hp).1, ?_⟩, fun p hp m hm => ?_⟩
  · nlinarith [(key p hp).2.1]
  · obtain ⟨-, k1, k2⟩ := key p hp
    have h5 : (n : ℝ) * η (p, 1 / n) ≤ n * c := by gcongr
    have h7 : (n : ℝ) * (3 / 5) ≤ n * η (p, 1 / n) := by gcongr
    unfold Nearest at hm
    have h8 := abs_le.1 hm
    constructor
    · have : (n : ℝ) < 2 * m := by linarith [h8.1]
      exact_mod_cast this
    · have : (m : ℝ) + 3 ≤ n := by linarith [h8.2]
      exact_mod_cast this

end PowersFive.Sz

namespace PowersFive

open Finset Powers Sz
open Powers.Sz (Nearest exists_card iso_symm iso_of_card nearest_close count_half two_nearest_iff)

/-- Corollary 7.3. -/
theorem uniqueFive_of : UniqueOf := by
  intro hE _ hS α hα P hP
  obtain ⟨n₁, C, η, hana, h0, hrule, hexp, hmono⟩ := hS α hα P hP.le
  obtain ⟨n₂, _, hex⟩ := hE P hP.le
  obtain ⟨n₃, hwin⟩ := window hα hana h0
  have hL : (1 : ℝ) ∈ Set.Icc 1 P := Set.left_mem_Icc.2 hP.le
  have hR : P ∈ Set.Icc 1 P := Set.right_mem_Icc.2 hP.le
  refine ⟨max n₁ (max n₂ n₃), 1 + 2 * |C| + |gam 1 (α 1)| + |gam P (α P)|, fun n hn => ?_⟩
  have hn1 : n ≥ n₁ := le_trans (le_max_left _ _) hn
  have hn2 : n ≥ n₂ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : n ≥ n₃ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  obtain ⟨hn0, hg, hw⟩ := hwin n hn3
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have best : ∀ p ∈ Set.Icc 1 P, ∀ G : KGraph 5 (Fin n), G.Best p ↔ ∃ A : Finset (Fin n), G = odd 5 A ∧ BestSize p n A.card := by
    intro p hp G
    rw [(hex n hn2 p hp.1 hp.2).1 G]
    refine exists_congr fun A => and_congr_right fun _ => ?_
    rw [isMax_iff hn0 A hp.1, bestSize_iff hn0 hp.1]
    exact ⟨fun h => ⟨Powers.Sz.card_le' A, h⟩, fun h => h.2⟩
  have r : ∀ p ∈ Set.Icc 1 P, ∀ m, BestSize p n m ↔ Nearest m (n * η (p, 1 / n)) := fun p hp m => hrule n hn1 p hp m
  have hcont : ContinuousOn (fun p => n * η (p, 1 / n)) (Set.Icc 1 P) := fun p hp => by
    have h1 : ContinuousAt (fun q : ℝ => η (q, 1 / (n : ℝ))) p :=
      ContinuousAt.comp (g := η) (f := fun q : ℝ => (q, 1 / (n : ℝ))) (hg p hp).1.continuousAt (by fun_prop)
    exact (continuousAt_const.mul h1).continuousWithinAt
  obtain ⟨hfin, hcard⟩ := count_half hP (hmono n hn1) hcont (hg 1 hL).2
  have hX : ∀ p, p ∈ hfin.toFinset ↔ p ∈ Set.Icc 1 P ∧ ∃ m₁ m₂, m₁ ≠ m₂ ∧ BestSize p n m₁ ∧ BestSize p n m₂ := by
    intro p
    rw [Set.Finite.mem_toFinset hfin]
    refine and_congr_right fun hp => ?_
    rw [← two_nearest_iff _ (by linarith [(hg p hp).2])]
    simp only [r p hp]
  refine ⟨hfin.toFinset, fun p hp => ((hX p).1 hp).1, ?_, fun p hp hpX => ?_, fun p hpX => ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin]
    have x1 : |n * η (1, 1 / n) - (α 1 * n + gam 1 (α 1))| ≤ C / n := hexp n hn1 1 hL
    have x2 : |n * η (P, 1 / n) - (α P * n + gam P (α P))| ≤ C / n := hexp n hn1 P hR
    have x3 : C / n ≤ |C| := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [le_abs_self C, abs_nonneg C]
    have y1 := abs_le.1 (x1.trans x3)
    have y2 := abs_le.1 (x2.trans x3)
    have y3 := abs_le.1 hcard
    have z1 := abs_le.1 (le_refl |gam 1 (α 1)|)
    have z2 := abs_le.1 (le_refl |gam P (α P)|)
    rw [alpha_one hα] at y1 z1 ⊢
    rw [abs_le]
    constructor
    · linarith [y1.1, y1.2, y2.1, y2.2, y3.1, y3.2, z1.1, z1.2, z2.1, z2.2]
    · linarith [y1.1, y1.2, y2.1, y2.2, y3.1, y3.2, z1.1, z1.2, z2.1, z2.2]
  · obtain ⟨m, hm⟩ := Sz.exists_best hn0 hp.1
    obtain ⟨A, hA⟩ := exists_card ((bestSize_iff hn0 hp.1).1 hm).1
    refine ⟨odd 5 A, (best p hp _).2 ⟨A, rfl, by rw [hA]; exact hm⟩, fun H hH => ?_⟩
    obtain ⟨A', rfl, hA'⟩ := (best p hp H).1 hH
    refine iso_of_card ?_
    by_contra hne
    exact hpX ((hX p).2 ⟨hp, _, _, hne, by rw [hA]; exact hm, hA'⟩)
  · obtain ⟨hp, m₁, m₂, hne, hm₁, hm₂⟩ := (hX p).1 hpX
    obtain ⟨A₁, rfl⟩ := exists_card ((bestSize_iff hn0 hp.1).1 hm₁).1
    obtain ⟨A₂, rfl⟩ := exists_card ((bestSize_iff hn0 hp.1).1 hm₂).1
    have w₁ := hw p hp _ ((r p hp _).1 hm₁)
    have w₂ := hw p hp _ ((r p hp _).1 hm₂)
    refine ⟨odd 5 A₁, odd 5 A₂, (best p hp _).2 ⟨A₁, rfl, hm₁⟩, (best p hp _).2 ⟨A₂, rfl, hm₂⟩, fun h => hne ?_, fun H hH => ?_⟩
    · exact le_antisymm (card_le_of_iso h w₁.2 w₂.1) (card_le_of_iso (iso_symm h) w₂.2 w₁.1)
    · obtain ⟨A, rfl, hA⟩ := (best p hp H).1 hH
      have c1 := nearest_close ((r p hp _).1 hA) ((r p hp _).1 hm₁)
      have c2 := nearest_close ((r p hp _).1 hm₁) ((r p hp _).1 hA)
      have c3 := nearest_close ((r p hp _).1 hA) ((r p hp _).1 hm₂)
      have c4 := nearest_close ((r p hp _).1 hm₂) ((r p hp _).1 hA)
      have c5 := nearest_close ((r p hp _).1 hm₁) ((r p hp _).1 hm₂)
      have c6 := nearest_close ((r p hp _).1 hm₂) ((r p hp _).1 hm₁)
      rcases (by omega : A₁.card = A.card ∨ A₂.card = A.card) with h | h
      · exact Or.inl (iso_of_card h)
      · exact Or.inr (iso_of_card h)

end PowersFive
