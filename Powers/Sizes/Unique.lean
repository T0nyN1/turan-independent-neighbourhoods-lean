import Powers.More
import Powers.Sizes.Squares
import Powers.Sizes.Rate

/-!
# The number of extremal 4-graphs up to isomorphism
-/

namespace Powers.Sz

open Finset

section iso

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma iso_symm {G H : KGraph k V} (h : Iso G H) : Iso H G := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ.symm, fun e => ?_⟩
  rw [hσ]
  have : (e.map σ.symm.toEmbedding).map σ.toEmbedding = e := by
    rw [map_map]
    convert map_refl
    ext x
    simp
  rw [this]

lemma nbhd_map {G H : KGraph k V} {σ : Equiv.Perm V} (hσ : ∀ e : Finset V, e ∈ G.edges ↔ e.map σ.toEmbedding ∈ H.edges) (T : Finset V) :
    (H.nbhd (T.map σ.toEmbedding)).card = (G.nbhd T).card := by
  have : H.nbhd (T.map σ.toEmbedding) = (G.nbhd T).map σ.toEmbedding := by
    ext w
    obtain ⟨v, rfl⟩ := σ.surjective w
    have h2 : σ v ∈ (G.nbhd T).map σ.toEmbedding ↔ v ∈ G.nbhd T := mem_map' σ.toEmbedding
    rw [h2, mem_nbhd, mem_nbhd, hσ, map_insert]
    rfl
  rw [this, card_map]

/-- Odd `k`-graphs with parts of the same size are isomorphic. -/
lemma iso_of_card {A A' : Finset V} (h : A.card = A'.card) : Iso (odd k A) (odd k A') := by
  have e : {x // x ∈ A} ≃ {x // x ∈ A'} := Fintype.equivOfCardEq (by simpa using h)
  refine ⟨e.extendSubtype, fun E => ?_⟩
  have h1 : E.map e.extendSubtype.toEmbedding \ A' = (E \ A).map e.extendSubtype.toEmbedding := by
    ext w
    obtain ⟨v, rfl⟩ := e.extendSubtype.surjective w
    have h2 : ∀ F : Finset V, e.extendSubtype v ∈ F.map e.extendSubtype.toEmbedding ↔ v ∈ F :=
      fun F => mem_map' e.extendSubtype.toEmbedding
    have h3 : e.extendSubtype v ∈ A' ↔ v ∈ A :=
      ⟨fun hv => by_contra fun hc => e.extendSubtype_not_mem v hc hv, fun hv => e.extendSubtype_mem v hv⟩
    rw [mem_sdiff, h2, h2, mem_sdiff, h3]
  simp only [odd, mem_filter, mem_powersetCard, h1, card_map, subset_univ, true_and]

end iso

/-- The largest codegree of `O(A, B)` is at most `|A|` if `|B| ≤ |A|`. -/
lemma codeg_le {n : ℕ} {A : Finset (Fin n)} (h : n ≤ 2 * A.card) {T : Finset (Fin n)} (hT : T.card = 3) :
    ((odd 4 A).nbhd T).card ≤ A.card := by
  rw [card_nbhd_odd A (by omega), card_compl']
  unfold oddCodeg
  split_ifs <;> omega

/-- The value `|A|` is attained by the triples in `B`. -/
lemma exists_codeg {n : ℕ} {A : Finset (Fin n)} (h : A.card + 3 ≤ n) :
    ∃ T : Finset (Fin n), T.card = 3 ∧ ((odd 4 A).nbhd T).card = A.card := by
  obtain ⟨T, hT, hT3⟩ := exists_subset_card_eq (s := univ \ A) (n := 3) (by rw [card_compl']; omega)
  refine ⟨T, hT3, ?_⟩
  have h1 : typ A T = 3 := by
    unfold typ
    rw [sdiff_eq_self_of_disjoint, hT3]
    exact disjoint_of_subset_left hT sdiff_disjoint
  rw [card_nbhd_odd A (by omega), h1]
  simp [oddCodeg, show Odd 3 by decide]

lemma card_le_of_iso {n : ℕ} {A A' : Finset (Fin n)} (h : Iso (odd 4 A) (odd 4 A')) (h1 : A.card + 3 ≤ n) (h2 : n ≤ 2 * A'.card) :
    A.card ≤ A'.card := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨T, hT, hTA⟩ := exists_codeg h1
  rw [← hTA, ← nbhd_map hσ]
  exact codeg_le h2 (by rw [card_map, hT])

/-- An extremal odd 4-graph is one whose larger part has a best size. -/
lemma exists_size {n : ℕ} {p : ℝ} {A : Finset (Fin n)} (h : ∀ A' : Finset (Fin n), (odd 4 A').S p ≤ (odd 4 A).S p) :
    ∃ A₁ : Finset (Fin n), odd 4 A = odd 4 A₁ ∧ BestSize p n A₁.card := by
  have hle := card_le' A
  rcases le_total n (2 * A.card) with h2 | h2
  · exact ⟨A, rfl, h2, hle, A, rfl, h⟩
  · refine ⟨univ \ A, (odd_compl A).symm, ?_, ?_, univ \ A, rfl, ?_⟩
    · rw [card_compl']; omega
    · rw [card_compl']; omega
    · rw [odd_compl]; exact h

lemma nearest_close {a b : ℕ} {x : ℝ} (ha : Nearest a x) (hb : Nearest b x) : a ≤ b + 1 := by
  unfold Nearest at ha hb
  rw [abs_le] at ha hb
  have : (a : ℝ) ≤ b + 1 := by linarith [ha.2, hb.1]
  exact_mod_cast this

/-- For large `n` the smaller part has at least three vertices, uniformly for `p` in `[P₀, P]`. -/
lemma small_part {α : ℝ → ℝ} (hα : IsSplit α) {P₀ P : ℝ} (h1 : 1 < P₀) {αh : ℝ × ℝ → ℝ}
    (ha : AnalyticOnNhd ℝ αh (Set.Icc P₀ P ×ˢ {0})) (h0 : ∀ p ∈ Set.Icc P₀ P, αh (p, 0) = α p) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ Set.Icc P₀ P, ∀ m : ℕ, Nearest m (n * αh (p, 1 / n)) → m + 3 ≤ n := by
  rcases lt_or_ge P P₀ with hP | hP
  · exact ⟨0, fun n _ p hp => absurd (hp.1.trans hp.2) (not_le.2 hP)⟩
  have hP1 : 1 < P := h1.trans_le hP
  have hαP := (spec hα hP1).2.1
  set c : ℝ := (1 + α P) / 2 with hc
  have hc1 : c < 1 := by linarith
  have hu := unif isCompact_Icc (K := Set.Icc P₀ P) (P := fun p h => αh (p, h) < c) fun p hp => by
    have hcont : ContinuousAt αh (p, 0) := (ha (p, 0) ⟨hp, rfl⟩).continuousAt
    have hle : α p ≤ α P := (alpha_strictMono hα).monotoneOn (Set.mem_Ici.2 (h1.le.trans hp.1)) (Set.mem_Ici.2 hP1.le) hp.2
    exact hcont.eventually (gt_mem_nhds (by rw [h0 p hp]; linarith))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually hu)
  obtain ⟨N', hN'⟩ := exists_nat_gt (4 / (1 - c))
  refine ⟨max N N', fun n hn p hp m hm => ?_⟩
  have h2 := hN n (le_trans (le_max_left _ _) hn) p hp
  have h3 : (N' : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  rw [div_lt_iff₀ (by linarith)] at hN'
  have h4 : 4 < (n : ℝ) * (1 - c) := hN'.trans_le (by gcongr)
  have h5 : (n : ℝ) * αh (p, 1 / n) ≤ n * c := by gcongr
  unfold Nearest at hm
  have h6 := (abs_le.1 hm).2
  have : (m : ℝ) + 3 ≤ n := by linarith
  exact_mod_cast this

end Powers.Sz

namespace Powers

open Finset Sz

/-- Corollary 8.14 (`cor:unique`). -/
theorem uniqueFour_of (hE : FourExact) (hS : Sizes) : UniqueFour := by
  intro α hα P₀ P h1 hP
  obtain ⟨n₁, C, αh, hana, h0, hrule, -, hcount⟩ := hS α hα P₀ P h1 hP
  obtain ⟨n₂, _, hex⟩ := hE P (h1.le.trans hP.le)
  obtain ⟨n₃, hsmall⟩ := small_part hα h1 hana h0
  refine ⟨max (max n₁ n₂) (max n₃ 1), C, fun n hn => ?_⟩
  have hn1 : n ≥ n₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n ≥ n₂ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : n ≥ n₃ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn0 : 0 < n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  obtain ⟨hfin, hcard⟩ := hcount n hn1
  have best : ∀ p ∈ Set.Icc P₀ P, ∀ G : KGraph 4 (Fin n), G.Best p ↔ ∃ A : Finset (Fin n), G = odd 4 A ∧ BestSize p n A.card := by
    intro p hp G
    rw [(hex n hn2 p (h1.le.trans hp.1) hp.2).1 G]
    constructor
    · rintro ⟨A, rfl, hA⟩
      exact exists_size hA
    · rintro ⟨A, rfl, -, -, A', hA', h⟩
      refine ⟨A, rfl, (isMax_iff hn0 A p).2 ?_⟩
      rw [← hA']
      exact (isMax_iff hn0 A' p).1 h
  refine ⟨hfin.toFinset, fun p hp => ((Set.Finite.mem_toFinset hfin).1 hp).1, ?_, fun p hp hpX => ?_, fun p hpX => ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact hcard
  · obtain ⟨m, hm⟩ := Sz.exists_best p hn0
    obtain ⟨A, hA⟩ := exists_card hm.2.1
    refine ⟨odd 4 A, (best p hp _).2 ⟨A, rfl, by rw [hA]; exact hm⟩, fun H hH => ?_⟩
    obtain ⟨A', rfl, hA'⟩ := (best p hp H).1 hH
    refine iso_of_card ?_
    by_contra hne
    exact hpX ((Set.Finite.mem_toFinset hfin).2 ⟨hp, _, _, hne, by rw [hA]; exact hm, hA'⟩)
  · obtain ⟨hp, m₁, m₂, hne, hm₁, hm₂⟩ := (Set.Finite.mem_toFinset hfin).1 hpX
    obtain ⟨A₁, rfl⟩ := exists_card hm₁.2.1
    obtain ⟨A₂, rfl⟩ := exists_card hm₂.2.1
    have r : ∀ m, BestSize p n m → Nearest m (n * αh (p, 1 / n)) := fun m => (hrule n hn1 p hp m).1
    refine ⟨odd 4 A₁, odd 4 A₂, (best p hp _).2 ⟨A₁, rfl, hm₁⟩, (best p hp _).2 ⟨A₂, rfl, hm₂⟩, fun h => hne ?_, fun H hH => ?_⟩
    · exact le_antisymm (card_le_of_iso h (hsmall n hn3 p hp _ (r _ hm₁)) hm₂.1)
        (card_le_of_iso (iso_symm h) (hsmall n hn3 p hp _ (r _ hm₂)) hm₁.1)
    · obtain ⟨A, rfl, hA⟩ := (best p hp H).1 hH
      have c1 := nearest_close (r _ hA) (r _ hm₁)
      have c2 := nearest_close (r _ hm₁) (r _ hA)
      have c3 := nearest_close (r _ hA) (r _ hm₂)
      have c4 := nearest_close (r _ hm₂) (r _ hA)
      have c5 := nearest_close (r _ hm₁) (r _ hm₂)
      have c6 := nearest_close (r _ hm₂) (r _ hm₁)
      rcases (by omega : A₁.card = A.card ∨ A₂.card = A.card) with h | h
      · exact Or.inl (iso_of_card h)
      · exact Or.inr (iso_of_card h)

end Powers
