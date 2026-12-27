import Three.Exact.Partition

/-! # Step 4: no other edges -/

set_option linter.unusedSectionVars false

namespace Three.Exact

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {φ : ℝ → ℝ} {ρ Λ : ℝ}

local notation "n" => (Fintype.card V : ℝ)

/-- If each of three sets misses few elements of `K`, they have a common element in `K`. -/
theorem exists_common {α : Type*} [DecidableEq α] (K L1 L2 L3 : Finset α) (m : ℝ)
    (h1 : ((symmDiff L1 K).card : ℝ) ≤ m) (h2 : ((symmDiff L2 K).card : ℝ) ≤ m)
    (h3 : ((symmDiff L3 K).card : ℝ) ≤ m) (hK : 3 * m < (K.card : ℝ)) :
    ∃ p ∈ K, p ∈ L1 ∧ p ∈ L2 ∧ p ∈ L3 := by
  by_contra hcon
  push Not at hcon
  have hsub : K ⊆ symmDiff L1 K ∪ symmDiff L2 K ∪ symmDiff L3 K := by
    intro p hp
    by_cases p1 : p ∈ L1
    · by_cases p2 : p ∈ L2
      · exact mem_union_right _ (mem_symmDiff.2 (Or.inr ⟨hp, hcon p hp p1 p2⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_symmDiff.2 (Or.inr ⟨hp, p2⟩)))
    · exact mem_union_left _ (mem_union_left _ (mem_symmDiff.2 (Or.inr ⟨hp, p1⟩)))
  have hc : K.card ≤ (symmDiff L1 K).card + (symmDiff L2 K).card + (symmDiff L3 K).card :=
    le_trans (Finset.card_le_card hsub)
      (le_trans (card_union_le _ _) (Nat.add_le_add_right (card_union_le _ _) _))
  have hc' : (K.card : ℝ)
      ≤ (symmDiff L1 K).card + (symmDiff L2 K).card + (symmDiff L3 K).card := by
    exact_mod_cast hc
  linarith

/-- (3.13) of Füredi, Pikhurko and Simonovits: the links of the vertices of an edge have no
common pair. So three vertices whose links all miss few pairs of `K` do not form an edge. -/
theorem no_edge_of_common {G : ThreeGraph V} (hG : G.Free) (K : Finset (V × V)) (m : ℝ)
    {x y z : V} (hx : ((symmDiff (link G x) K).card : ℝ) ≤ m)
    (hy : ((symmDiff (link G y) K).card : ℝ) ≤ m)
    (hz : ((symmDiff (link G z) K).card : ℝ) ≤ m) (hK : 3 * m < (K.card : ℝ)) :
    ¬ Adj G x y z := by
  intro h
  obtain ⟨p, -, p1, p2, p3⟩ := exists_common K (link G x) (link G y) (link G z) m hx hy hz hK
  rw [mem_link] at p1 p2 p3
  exact indep hG ((adj_rot G).1 p1) ((adj_rot G).1 p2) ((adj_rot G).1 p3) h

/-- `W_x`: the vertices `b ∉ W` that lie in an edge `x b b'` with `b' ∉ W`. -/
def Wx (G : ThreeGraph V) (W : Finset V) (x : V) : Finset V :=
  univ.filter fun b => b ∉ W ∧ ∃ b', b' ∉ W ∧ Adj G x b b'

theorem mem_Wx {G : ThreeGraph V} {W : Finset V} {x b : V} :
    b ∈ Wx G W x ↔ b ∉ W ∧ ∃ b', b' ∉ W ∧ Adj G x b b' := by
  simp [Wx]

theorem Wx_subset_compl (G : ThreeGraph V) (W : Finset V) (x : V) : Wx G W x ⊆ Wᶜ :=
  fun _ hb => mem_compl.2 (mem_Wx.1 hb).1

/-- Without edges inside `W`, inside its complement, and without bad edges, `G` is a
subgraph of `odd W`. -/
theorem adj_odd {G : ThreeGraph V} {W : Finset V}
    (hin : ∀ x y z, x ∈ W → y ∈ W → z ∈ W → ¬ Adj G x y z)
    (hout : ∀ x y z, x ∉ W → y ∉ W → z ∉ W → ¬ Adj G x y z)
    (hW : ∀ x ∈ W, Wx G W x = ∅) {x y z : V} (h : Adj G x y z) : Adj (odd W) x y z := by
  rw [odd_adj]
  refine ⟨h.ne, ?_⟩
  by_cases hx : x ∈ W <;> by_cases hy : y ∈ W <;> by_cases hz : z ∈ W
  · exact absurd h (hin x y z hx hy hz)
  · exact Or.inl ⟨hx, hy, hz⟩
  · exact Or.inr (Or.inl ⟨hx, hy, hz⟩)
  · have : y ∈ Wx G W x := mem_Wx.2 ⟨hy, z, hz, h⟩
    rw [hW x hx] at this
    exact absurd this (notMem_empty _)
  · exact Or.inr (Or.inr ⟨hx, hy, hz⟩)
  · have : x ∈ Wx G W y := mem_Wx.2 ⟨hx, z, hz, h.swap12⟩
    rw [hW y hy] at this
    exact absurd this (notMem_empty _)
  · have : x ∈ Wx G W z := mem_Wx.2 ⟨hx, y, hy, (adj_rot G).1 ((adj_rot G).1 h)⟩
    rw [hW z hz] at this
    exact absurd this (notMem_empty _)
  · exact absurd h (hout x y z hx hy hz)

/-- `S = N(x, b) ∩ W`. -/
def Sset (G : ThreeGraph V) (W : Finset V) (x b : V) : Finset V := W.filter fun s => Adj G x b s

/-- Claim 3.8 of Füredi, Pikhurko and Simonovits: `N(x, b)` is independent and contains a
vertex `b' ∉ W`, so no pair inside `S` is in the link of `b'`. -/
theorem card_Sset_mul_le {G : ThreeGraph V} (hG : G.Free) (W : Finset V) {x b : V}
    (hb : b ∈ Wx G W x) :
    ∃ b', b' ∉ W ∧ ((Sset G W x b).card : ℝ) * ((Sset G W x b).card - 1)
      ≤ ((symmDiff (link G b') (KA W)).card : ℝ) := by
  obtain ⟨-, b', hb', hadj⟩ := mem_Wx.1 hb
  refine ⟨b', hb', ?_⟩
  have hsub : (Sset G W x b).offDiag ⊆ symmDiff (link G b') (KA W) := by
    rintro ⟨s, s'⟩ hp
    obtain ⟨hs, hs', hne⟩ := mem_offDiag.1 hp
    simp only [Sset, mem_filter] at hs hs'
    refine mem_symmDiff.2 (Or.inr ⟨?_, ?_⟩)
    · simp only [KA, mem_filter, mem_univ, true_and]
      exact ⟨hs.1, hs'.1, hne⟩
    · rw [mem_link]
      intro h
      exact indep hG hs.2 hs'.2 hadj ((adj_rot G).1 h)
  have hc := Finset.card_le_card hsub
  rw [offDiag_card] at hc
  have hc' : (((Sset G W x b).card * (Sset G W x b).card - (Sset G W x b).card : ℕ) : ℝ)
      ≤ ((symmDiff (link G b') (KA W)).card : ℝ) := by exact_mod_cast hc
  rw [Nat.cast_sub (Nat.le_mul_self _)] at hc'
  push_cast at hc'
  linarith

/-- Every `b ∈ W_x` misses many `s ∈ W` in the link of `x`, so `W_x` is small. -/
theorem two_mul_card_Wx_mul_le (G : ThreeGraph V) (W : Finset V) (x : V) (c : ℝ)
    (hS : ∀ b ∈ Wx G W x, ((Sset G W x b).card : ℝ) ≤ c) :
    2 * (((Wx G W x).card : ℝ) * ((W.card : ℝ) - c))
      ≤ ((symmDiff (link G x) (KAB W)).card : ℝ) := by
  set T := symmDiff (link G x) (KAB W) with hT
  -- the missing pairs
  let R : V → Finset V := fun b => W.filter fun s => ¬ Adj G x b s
  have hR : ∀ b ∈ Wx G W x, (W.card : ℝ) - c ≤ ((R b).card : ℝ) := by
    intro b hb
    have h := Finset.card_filter_add_card_filter_not (s := W) (fun s => Adj G x b s)
    have h' : ((Sset G W x b).card : ℝ) + ((R b).card : ℝ) = W.card := by exact_mod_cast h
    have := hS b hb
    linarith
  have hsum : ((Wx G W x).card : ℝ) * ((W.card : ℝ) - c)
      ≤ (((Wx G W x).sigma R).card : ℝ) := by
    rw [Finset.card_sigma, Nat.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hR
  have h1 : ((Wx G W x).sigma R).card ≤ (T.filter fun p => p.1 ∈ W).card := by
    refine Finset.card_le_card_of_injOn (fun q => (q.2, q.1)) ?_ ?_
    · rintro ⟨b, s⟩ hq
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, R, mem_filter] at hq
      obtain ⟨hb, hs, hns⟩ := hq
      simp only [coe_filter, Set.mem_ofPred_eq, hT, mem_symmDiff, mem_link, KAB, mem_filter,
        mem_univ, true_and]
      exact ⟨Or.inr ⟨Or.inl ⟨hs, (mem_Wx.1 hb).1⟩, fun h => hns h.swap23⟩, hs⟩
    · rintro ⟨b, s⟩ - ⟨b', s'⟩ - h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  have h2 : ((Wx G W x).sigma R).card ≤ (T.filter fun p => ¬ p.1 ∈ W).card := by
    refine Finset.card_le_card_of_injOn (fun q => (q.1, q.2)) ?_ ?_
    · rintro ⟨b, s⟩ hq
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, R, mem_filter] at hq
      obtain ⟨hb, hs, hns⟩ := hq
      simp only [coe_filter, Set.mem_ofPred_eq, hT, mem_symmDiff, mem_link, KAB, mem_filter,
        mem_univ, true_and]
      exact ⟨Or.inr ⟨Or.inr ⟨(mem_Wx.1 hb).1, hs⟩, hns⟩, (mem_Wx.1 hb).1⟩
    · rintro ⟨b, s⟩ - ⟨b', s'⟩ - h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  have h3 := Finset.card_filter_add_card_filter_not (s := T) (fun p : V × V => p.1 ∈ W)
  have h4 : 2 * (((Wx G W x).sigma R).card : ℝ) ≤ (T.card : ℝ) := by
    have : 2 * ((Wx G W x).sigma R).card ≤ T.card := by omega
    exact_mod_cast this
  linarith

/-- `N(x, b) ⊆ S ∪ W_x` for `b ∈ W_x`. -/
theorem d_le_of_mem_Wx {G : ThreeGraph V} (W : Finset V) {x b : V} (hb : b ∈ Wx G W x) :
    G.codeg x b ≤ (Sset G W x b).card + (Wx G W x).card := by
  unfold ThreeGraph.codeg
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro z hz
  have hz' := (mem_nbhd G).1 hz
  by_cases hzW : z ∈ W
  · exact mem_union_left _ (mem_filter.2 ⟨hzW, hz'⟩)
  · exact mem_union_right _ (mem_Wx.2 ⟨hzW, b, (mem_Wx.1 hb).1, hz'.swap23⟩)

/-- Deleting an edge lowers the sum. -/
theorem eq_of_adj_imp {G H : ThreeGraph V} (h : StrictAdmissible φ) (hn : 0 < n)
    (hsub : ∀ x y z, Adj G x y z → Adj H x y z) (hS : G.sum φ = H.sum φ) : G = H := by
  have hnb : ∀ x y, G.nbhd x y ⊆ H.nbhd x y := fun x y z hz =>
    (mem_nbhd H).2 (hsub x y z ((mem_nbhd G).1 hz))
  have hd : ∀ x y, G.codeg x y ≤ H.codeg x y := fun x y => Finset.card_le_card (hnb x y)
  have hI : ∀ (K : ThreeGraph V) x y, (K.codeg x y : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 := fun K x y =>
    ⟨by positivity, (div_le_one hn).2 (codeg_le_card K x y)⟩
  have hs : ∑ p : V × V, φ ((G.codeg p.1 p.2 : ℝ) / n) = ∑ p : V × V, φ ((H.codeg p.1 p.2 : ℝ) / n) := by
    rw [sum_eq G h.zero, sum_eq H h.zero] at hS
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    linarith
  have heq := (Finset.sum_eq_sum_iff_of_le (fun p _ =>
    (strictMono h).monotoneOn (hI G p.1 p.2) (hI H p.1 p.2)
      (div_le_div_of_nonneg_right (by exact_mod_cast hd p.1 p.2) hn.le))).1 hs
  apply ext_adj
  intro x y z
  refine ⟨hsub x y z, fun h1 => ?_⟩
  have h2 : φ ((G.codeg x y : ℝ) / n) = φ ((H.codeg x y : ℝ) / n) := heq (x, y) (mem_univ _)
  have h3 : (G.codeg x y : ℝ) / n = (H.codeg x y : ℝ) / n := (strictMono h).injOn (hI G x y) (hI H x y) h2
  have h3' : G.codeg x y = H.codeg x y := by
    have := (div_left_inj₀ hn.ne').1 h3
    exact_mod_cast this
  have h4 : G.nbhd x y = H.nbhd x y := Finset.eq_of_subset_of_card_le (hnb x y) h3'.ge
  have h5 : z ∈ H.nbhd x y := (mem_nbhd H).2 h1
  rw [← h4] at h5
  exact (mem_nbhd G).1 h5

section Count

variable (G : ThreeGraph V) (W : Finset V)

/-- Pairs inside `W`: the codegree is at most `|Wᶜ|`. -/
theorem sum_in_in (h : StrictAdmissible φ) (hn : 0 < n)
    (hin : ∀ x y z, x ∈ W → y ∈ W → z ∈ W → ¬ Adj G x y z) {x : V} (hx : x ∈ W) :
    ∑ y ∈ W, φ ((G.codeg x y : ℝ) / n) ≤ ((W.card : ℝ) - 1) * φ ((Wᶜ.card : ℝ) / n) := by
  rw [← Finset.add_sum_erase W _ hx, codeg_self]
  simp only [Nat.cast_zero, zero_div, h.zero, zero_add]
  rw [← card_erase_real hx, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun y hy => ?_
  have hyW := mem_of_mem_erase hy
  have : G.codeg x y ≤ Wᶜ.card := Finset.card_le_card fun z hz =>
    mem_compl.2 fun hzW => hin x y z hx hyW hzW ((mem_nbhd G).1 hz)
  exact mono h (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast this) hn.le)
    ((div_le_one hn).2 (by exact_mod_cast Finset.card_le_univ _))

/-- Pairs `x ∈ W`, `y ∉ W`: the codegree is at most `|W| - 1` if `y ∉ W_x`. -/
theorem sum_in_out (h : StrictAdmissible φ) (hn : 0 < n) {x : V} (hx : x ∈ W) {c : ℝ} (hc : c ≤ 1)
    (hd : ∀ b ∈ Wx G W x, (G.codeg x b : ℝ) / n ≤ c) :
    ∑ y ∈ Wᶜ, φ ((G.codeg x y : ℝ) / n)
      ≤ ((Wᶜ.card : ℝ) - (Wx G W x).card) * φ (((W.card : ℝ) - 1) / n) + (Wx G W x).card * φ c := by
  rw [← Finset.sum_sdiff (Wx_subset_compl G W x)]
  have h1 : ∑ y ∈ Wᶜ \ Wx G W x, φ ((G.codeg x y : ℝ) / n)
      ≤ ∑ _y ∈ Wᶜ \ Wx G W x, φ (((W.card : ℝ) - 1) / n) := by
    refine Finset.sum_le_sum fun y hy => ?_
    obtain ⟨hyW, hyWx⟩ := mem_sdiff.1 hy
    have hyW' := mem_compl.1 hyW
    have h1 : G.codeg x y ≤ (W.erase x).card := Finset.card_le_card fun z hz => by
      have hz' := (mem_nbhd G).1 hz
      refine mem_erase.2 ⟨hz'.ne.2.1.symm, ?_⟩
      by_contra hzW
      exact hyWx (mem_Wx.2 ⟨hyW', z, hzW, hz'⟩)
    rw [← card_erase_real hx]
    exact mono h (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast h1) hn.le)
      ((div_le_one hn).2 (by exact_mod_cast Finset.card_le_univ _))
  have h2 : ∑ y ∈ Wx G W x, φ ((G.codeg x y : ℝ) / n) ≤ ∑ _y ∈ Wx G W x, φ c :=
    Finset.sum_le_sum fun y hy => mono h (by positivity) (hd y hy) hc
  rw [Finset.sum_const, nsmul_eq_mul] at h1 h2
  rw [Finset.card_sdiff_of_subset (Wx_subset_compl G W x),
    Nat.cast_sub (Finset.card_le_card (Wx_subset_compl G W x))] at h1
  linarith

/-- Pairs outside `W`: every common neighbour `z` is in `W`, and both vertices are in `W_z`. -/
theorem sum_codeg_out_out (hout : ∀ x y z, x ∉ W → y ∉ W → z ∉ W → ¬ Adj G x y z) :
    ∑ x ∈ Wᶜ, ∑ y ∈ Wᶜ, G.codeg x y ≤ ∑ z ∈ W, (Wx G W z).card ^ 2 := by
  have h1 : ∀ x ∈ Wᶜ, ∀ y ∈ Wᶜ,
      G.codeg x y ≤ ∑ z ∈ W, (if x ∈ Wx G W z ∧ y ∈ Wx G W z then 1 else 0) := by
    intro x hx y hy
    rw [← Finset.card_filter]
    refine Finset.card_le_card fun z hz => ?_
    have hz' := (mem_nbhd G).1 hz
    have hxW := mem_compl.1 hx
    have hyW := mem_compl.1 hy
    have hzW : z ∈ W := by
      by_contra hzW
      exact hout x y z hxW hyW hzW hz'
    have hzxy : Adj G z x y := (adj_rot G).1 ((adj_rot G).1 hz')
    exact mem_filter.2 ⟨hzW, mem_Wx.2 ⟨hxW, y, hyW, hzxy⟩, mem_Wx.2 ⟨hyW, x, hxW, hzxy.swap23⟩⟩
  calc ∑ x ∈ Wᶜ, ∑ y ∈ Wᶜ, G.codeg x y
      ≤ ∑ x ∈ Wᶜ, ∑ y ∈ Wᶜ, ∑ z ∈ W, (if x ∈ Wx G W z ∧ y ∈ Wx G W z then 1 else 0) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => h1 x hx y hy
    _ = ∑ x ∈ Wᶜ, ∑ z ∈ W, ∑ y ∈ Wᶜ, (if x ∈ Wx G W z ∧ y ∈ Wx G W z then 1 else 0) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ z ∈ W, ∑ x ∈ Wᶜ, ∑ y ∈ Wᶜ, (if x ∈ Wx G W z ∧ y ∈ Wx G W z then 1 else 0) :=
        Finset.sum_comm
    _ ≤ ∑ z ∈ W, (Wx G W z).card ^ 2 := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [← Finset.sum_product' Wᶜ Wᶜ
          (fun x y => if x ∈ Wx G W z ∧ y ∈ Wx G W z then 1 else 0), ← Finset.card_filter, sq,
          ← Finset.card_product]
        refine Finset.card_le_card fun p hp => ?_
        obtain ⟨-, hp1, hp2⟩ := mem_filter.1 hp
        exact mem_product.2 ⟨hp1, hp2⟩

/-- The count: the sum for `G` against `f φ n |W|`. -/
theorem two_mul_sum_add_le (h : StrictAdmissible φ) (hn : 0 < n) (hs : Slope φ ρ Λ) (hΛ : 0 ≤ Λ)
    (hρ : ∀ x y, (G.codeg x y : ℝ) ≤ ρ * n)
    (hin : ∀ x y z, x ∈ W → y ∈ W → z ∈ W → ¬ Adj G x y z)
    (hout : ∀ x y z, x ∉ W → y ∉ W → z ∉ W → ¬ Adj G x y z) {c c' : ℝ} (hc : c ≤ 1)
    (hd : ∀ x ∈ W, ∀ b ∈ Wx G W x, (G.codeg x b : ℝ) / n ≤ c)
    (hw : ∀ x ∈ W, ((Wx G W x).card : ℝ) / n ≤ c') :
    2 * G.sum φ + (∑ x ∈ W, ((Wx G W x).card : ℝ))
        * (2 * (φ (((W.card : ℝ) - 1) / n) - φ c) - Λ * c')
      ≤ 2 * f φ (Fintype.card V) W.card := by
  have e1 : ∀ x, ∑ y, φ ((G.codeg x y : ℝ) / n)
      = ∑ y ∈ W, φ ((G.codeg x y : ℝ) / n) + ∑ y ∈ Wᶜ, φ ((G.codeg x y : ℝ) / n) :=
    fun x => (Finset.sum_add_sum_compl W _).symm
  -- the four blocks
  have hA : ∑ x ∈ W, ∑ y ∈ W, φ ((G.codeg x y : ℝ) / n)
      ≤ (W.card : ℝ) * (((W.card : ℝ) - 1) * φ ((Wᶜ.card : ℝ) / n)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x hx => sum_in_in G W h hn hin hx
  have hB : ∑ x ∈ W, ∑ y ∈ Wᶜ, φ ((G.codeg x y : ℝ) / n)
      ≤ (W.card : ℝ) * ((Wᶜ.card : ℝ) * φ (((W.card : ℝ) - 1) / n))
        - (φ (((W.card : ℝ) - 1) / n) - φ c) * ∑ x ∈ W, ((Wx G W x).card : ℝ) := by
    refine le_trans (Finset.sum_le_sum fun x hx => sum_in_out G W h hn hx hc (hd x hx)) ?_
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    exact le_of_eq (Finset.sum_congr rfl fun x _ => by ring)
  have hC : ∑ x ∈ Wᶜ, ∑ y ∈ W, φ ((G.codeg x y : ℝ) / n)
      = ∑ x ∈ W, ∑ y ∈ Wᶜ, φ ((G.codeg x y : ℝ) / n) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [codeg_comm]
  have hD : ∑ x ∈ Wᶜ, ∑ y ∈ Wᶜ, φ ((G.codeg x y : ℝ) / n)
      ≤ Λ * (c' * ∑ x ∈ W, ((Wx G W x).card : ℝ)) := by
    have h1 : ∀ x y, φ ((G.codeg x y : ℝ) / n) ≤ Λ / n * G.codeg x y := fun x y => by
      have := hs 0 ((G.codeg x y : ℝ) / n) le_rfl (by positivity) ((div_le_iff₀ hn).2 (hρ x y))
      rw [h.zero, sub_zero, sub_zero] at this
      calc _ ≤ _ := this
        _ = _ := by ring
    have h2 : (∑ x ∈ Wᶜ, ∑ y ∈ Wᶜ, (G.codeg x y : ℝ)) ≤ ∑ z ∈ W, ((Wx G W z).card : ℝ) ^ 2 := by
      exact_mod_cast sum_codeg_out_out G W hout
    calc _ ≤ ∑ x ∈ Wᶜ, ∑ y ∈ Wᶜ, Λ / n * (G.codeg x y : ℝ) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h1 x y
      _ = Λ / n * ∑ x ∈ Wᶜ, ∑ y ∈ Wᶜ, (G.codeg x y : ℝ) := by simp only [Finset.mul_sum]
      _ ≤ Λ / n * ∑ z ∈ W, ((Wx G W z).card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Λ * ∑ z ∈ W, ((Wx G W z).card : ℝ) / n * (Wx G W z).card := by
          rw [div_mul_eq_mul_div, mul_div_assoc, Finset.sum_div]
          congr 1
          exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hΛ
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun z hz =>
            mul_le_mul_of_nonneg_right (hw z hz) (Nat.cast_nonneg _)
  rw [sum_eq G h.zero, ← Finset.sum_add_sum_compl W]
  simp only [e1, Finset.sum_add_distrib]
  rw [hC]
  rw [card_compl_real] at hA hB
  unfold f
  rw [Nat.cast_choose_two]
  linarith

end Count

/-- Step 4. -/
theorem final_count {G : ThreeGraph V} (h : StrictAdmissible φ) (hG : G.Free) (hn : 0 < n)
    (hs : Slope φ ρ Λ) (hΛ : 0 ≤ Λ) (hρ : ∀ x y, (G.codeg x y : ℝ) ≤ ρ * n) (W : Finset V)
    {ω ηA ηB u y : ℝ} (hω : (W.card : ℝ) = ω * n) (hω0 : 0 < ω)
    (h1 : ∀ v ∈ W, ((symmDiff (link G v) (KAB W)).card : ℝ) ≤ ηA * n ^ 2)
    (h2 : ∀ v ∉ W, ((symmDiff (link G v) (KA W)).card : ℝ) ≤ ηB * n ^ 2)
    (n1 : 3 * ηA < 2 * ω * (1 - ω)) (n2 : 3 * ηB < ω ^ 2 - ω / n) (n3 : 1 / n ≤ u)
    (n4 : ηB < u ^ 2 - u / n) (n5 : u < ω) (n6 : ηA ≤ 2 * (y * (ω - u))) (n7 : u + y ≤ 1)
    (n8 : 0 < 2 * (φ (ω - 1 / n) - φ (u + y)) - Λ * y) :
    G.sum φ ≤ f φ (Fintype.card V) W.card ∧
      (G.sum φ = f φ (Fintype.card V) W.card → G = odd W) := by
  have hn2 : 0 < n ^ 2 := by positivity
  -- there is no edge inside `W` and no edge inside its complement
  have hin : ∀ x y z, x ∈ W → y ∈ W → z ∈ W → ¬ Adj G x y z := by
    intro x y z hx hy hz
    refine no_edge_of_common hG (KAB W) _ (h1 x hx) (h1 y hy) (h1 z hz) ?_
    rw [card_KAB, hω]
    have := mul_lt_mul_of_pos_right n1 hn2
    linarith
  have hout : ∀ x y z, x ∉ W → y ∉ W → z ∉ W → ¬ Adj G x y z := by
    intro x y z hx hy hz
    refine no_edge_of_common hG (KA W) _ (h2 x hx) (h2 y hy) (h2 z hz) ?_
    rw [card_KA, hω]
    have := mul_lt_mul_of_pos_right n2 hn2
    have e : (ω ^ 2 - ω / n) * n ^ 2 = (ω * n) ^ 2 - ω * n := by field_simp
    linarith
  -- damaged pairs
  have hS : ∀ x, ∀ b ∈ Wx G W x, ((Sset G W x b).card : ℝ) ≤ u * n := by
    intro x b hb'
    obtain ⟨b', hb'W, hle⟩ := card_Sset_mul_le hG W hb'
    have h3 := hle.trans (h2 b' hb'W)
    by_contra hc
    have hc := not_le.1 hc
    have hu1 : 1 ≤ u * n := by rwa [div_le_iff₀ hn] at n3
    have h4 := mul_lt_mul_of_pos_right n4 hn2
    have e : (u ^ 2 - u / n) * n ^ 2 = (u * n) * (u * n - 1) := by field_simp
    have h5 : (u * n) * (u * n - 1) ≤ ((Sset G W x b).card : ℝ) * ((Sset G W x b).card - 1) :=
      mul_le_mul hc.le (by linarith) (by linarith) (Nat.cast_nonneg _)
    linarith
  have hw : ∀ x ∈ W, ((Wx G W x).card : ℝ) ≤ y * n := by
    intro x hx
    have h3 := (two_mul_card_Wx_mul_le G W x _ (hS x)).trans (h1 x hx)
    have h4 := mul_le_mul_of_nonneg_right n6 hn2.le
    rw [hω] at h3
    refine le_of_mul_le_mul_right ?_ (mul_pos (sub_pos.2 n5) hn)
    linarith
  have hd : ∀ x ∈ W, ∀ b ∈ Wx G W x, (G.codeg x b : ℝ) / n ≤ u + y := by
    intro x hx b hb'
    have h3 : (G.codeg x b : ℝ) ≤ (Sset G W x b).card + (Wx G W x).card := by
      exact_mod_cast d_le_of_mem_Wx W hb'
    rw [div_le_iff₀ hn]
    linarith [hS x b hb', hw x hx]
  -- the count
  have hcount := two_mul_sum_add_le G W h hn hs hΛ hρ hin hout n7 hd
    (c' := y) (fun x hx => (div_le_iff₀ hn).2 (hw x hx))
  have e : ((W.card : ℝ) - 1) / n = ω - 1 / n := by
    rw [hω, sub_div, mul_div_assoc, div_self hn.ne', mul_one]
  rw [e] at hcount
  have hw0 : (0 : ℝ) ≤ ∑ x ∈ W, ((Wx G W x).card : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hprod := mul_nonneg hw0 n8.le
  refine ⟨by linarith, fun heq => ?_⟩
  -- equality forces `W_x = ∅` for all `x ∈ W`
  have hsum0 : ∑ x ∈ W, ((Wx G W x).card : ℝ) = 0 := by
    by_contra hne
    have hpos := mul_pos (lt_of_le_of_ne hw0 (Ne.symm hne)) n8
    linarith
  have hW : ∀ x ∈ W, Wx G W x = ∅ := by
    intro x hx
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.cast_nonneg _)).1 hsum0 x hx
    exact Finset.card_eq_zero.1 (by exact_mod_cast h3)
  exact eq_of_adj_imp h hn (fun x y z h3 => adj_odd hin hout hW h3)
    (by rw [heq, sum_odd_eq W h.zero])

end Three.Exact
