import Three.Exact.Fun

/-! # Step 1: every vertex contributes almost the average

The contribution `q φ G v` is `S(G) - S(G - v)`, where the denominator `n` is kept. A vertex is replaced by a copy of a best one. -/

set_option linter.unusedSectionVars false

namespace Three.Exact

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {φ : ℝ → ℝ}

local notation "n" => (Fintype.card V : ℝ)

/-- The increment of `φ` from `(d - 1) / N` to `d / N`. -/
noncomputable def inc (φ : ℝ → ℝ) (N : ℝ) (d : ℕ) : ℝ := φ ((d : ℝ) / N) - φ (((d : ℝ) - 1) / N)

/-- The contribution of the vertex `v` to `S(G)`. -/
noncomputable def q (φ : ℝ → ℝ) (G : ThreeGraph V) (v : V) : ℝ :=
  ∑ x, φ ((G.codeg v x : ℝ) / n) + 1 / 2 * ∑ p ∈ link G v, inc φ n (G.codeg p.1 p.2)

theorem inc_mono (h : StrictAdmissible φ) {N : ℝ} (hN : 0 < N) {d e : ℕ} (hd : 1 ≤ d) (hde : d ≤ e)
    (he : (e : ℝ) ≤ N) : inc φ N d ≤ inc φ N e := by
  rcases hde.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hde' : (d : ℝ) + 1 ≤ e := by exact_mod_cast hlt
  have h1 := slope_ge h (u := ((d : ℝ) - 1) / N) (v := (d : ℝ) / N) (s := ((e : ℝ) - 1) / N)
    (t := (e : ℝ) / N) (div_nonneg (by linarith) hN.le) (by gcongr; linarith)
    (by gcongr; linarith) (by gcongr; linarith) ((div_le_one hN).2 he)
  have e1 : (e : ℝ) / N - ((e : ℝ) - 1) / N = (d : ℝ) / N - ((d : ℝ) - 1) / N := by ring
  have e2 : (d : ℝ) / N - ((d : ℝ) - 1) / N ≠ 0 := by
    have : (d : ℝ) / N - ((d : ℝ) - 1) / N = 1 / N := by ring
    rw [this]; positivity
  rw [e1, div_mul_cancel₀ _ e2] at h1
  exact h1

theorem inc_le {N ρ p : ℝ} (hN : 0 < N) (hs : Slope φ ρ p) {d : ℕ} (hd : 1 ≤ d)
    (hρ : (d : ℝ) ≤ ρ * N) : inc φ N d ≤ p / N := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have := hs (((d : ℝ) - 1) / N) ((d : ℝ) / N) (div_nonneg (by linarith) hN.le)
    (by gcongr; linarith) ((div_le_iff₀ hN).2 hρ)
  have e : (d : ℝ) / N - ((d : ℝ) - 1) / N = 1 / N := by ring
  rw [e] at this
  rw [show p / N = p * (1 / N) by ring]; exact this

theorem codeg_pos_of_link {G : ThreeGraph V} {v x y : V} (h : Adj G v x y) : 1 ≤ G.codeg x y :=
  Finset.card_pos.2 ⟨v, (mem_nbhd G).2 ((adj_rot G).1 h)⟩

/-- The pullback of `G` along a map `σ`. -/
def comap (G : ThreeGraph V) (σ : V → V) : ThreeGraph V where
  edges := ((univ : Finset V).powersetCard 3).filter fun e => e.image σ ∈ G.edges
  card_eq_three := fun _ he => (mem_powersetCard.1 (mem_filter.1 he).1).2

theorem comap_adj (G : ThreeGraph V) (σ : V → V) (x y z : V) :
    Adj (comap G σ) x y z ↔ Adj G (σ x) (σ y) (σ z) := by
  unfold Adj comap
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and, image_insert, image_singleton]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have hne := Adj.ne (G := G) h
    rw [Finset.card_eq_three]
    exact ⟨x, y, z, fun e => hne.1 (congrArg σ e), fun e => hne.2.1 (congrArg σ e),
      fun e => hne.2.2 (congrArg σ e), rfl⟩

theorem comap_free {G : ThreeGraph V} (hG : G.Free) (σ : V → V) : (comap G σ).Free := by
  apply free_of_indep
  intro x y a b c ha hb hc h
  rw [comap_adj] at ha hb hc h
  exact indep hG ha hb hc h

variable (G : ThreeGraph V)

/-- The codegree of `x, y` after the vertex `v` is deleted. -/
def dv (v x y : V) : ℕ := (univ.filter fun z => Adj G x y z ∧ x ≠ v ∧ y ≠ v ∧ z ≠ v).card

theorem codeg_split (h0 : φ 0 = 0) (v x y : V) :
    φ ((G.codeg x y : ℝ) / n) = φ ((dv G v x y : ℝ) / n)
      + (if Adj G v x y then inc φ n (G.codeg x y) else 0)
      + (if x = v then φ ((G.codeg v y : ℝ) / n) else 0)
      + (if y = v then φ ((G.codeg x v : ℝ) / n) else 0) := by
  by_cases hx : x = v
  · subst hx
    have h1 : dv G x x y = 0 := by simp [dv]
    have h2 : ¬ Adj G x x y := fun h => h.ne.1 rfl
    by_cases hy : y = x
    · subst hy; simp [h1, h2, h0]
    · simp [h1, h2, hy, h0]
  by_cases hy : y = v
  · subst hy
    have h1 : dv G y x y = 0 := by simp [dv]
    have h2 : ¬ Adj G y x y := fun h => h.ne.2.1 rfl
    simp [h1, h2, hx, h0]
  have hdv : dv G v x y = ((G.nbhd x y).erase v).card := by
    unfold dv
    congr 1
    ext z
    simp [hx, hy, and_comm]
  by_cases h : Adj G v x y
  · have hv : v ∈ G.nbhd x y := (mem_nbhd G).2 ((adj_rot G).1 h)
    have h1 : dv G v x y + 1 = G.codeg x y := by rw [hdv, Finset.card_erase_add_one hv]; rfl
    have h2 : (dv G v x y : ℝ) = G.codeg x y - 1 := by
      have : (dv G v x y : ℝ) + 1 = G.codeg x y := by exact_mod_cast h1
      linarith
    simp only [h, hx, hy, ite_true, ite_false, h2, inc]
    ring
  · have hv : v ∉ G.nbhd x y := fun hv => h ((adj_rot G).2 ((mem_nbhd G).1 hv))
    have h1 : dv G v x y = G.codeg x y := by rw [hdv, Finset.erase_eq_of_notMem hv]; rfl
    simp [h, hx, hy, h1]

/-- `S(G) - S(G - v) = q(v)`, in terms of ordered pairs. -/
theorem two_mul_sum_eq (h0 : φ 0 = 0) (v : V) :
    2 * G.sum φ = ∑ x, ∑ y, φ ((dv G v x y : ℝ) / n) + 2 * q φ G v := by
  have s1 : ∑ x, ∑ y, (if Adj G v x y then inc φ n (G.codeg x y) else 0)
      = ∑ p ∈ link G v, inc φ n (G.codeg p.1 p.2) := by
    rw [link, Finset.sum_filter, Fintype.sum_prod_type]
  have s2 : ∑ x, ∑ y, (if x = v then φ ((G.codeg v y : ℝ) / n) else 0)
      = ∑ y, φ ((G.codeg v y : ℝ) / n) := by
    rw [Finset.sum_comm]; simp
  have s3 : ∑ x, ∑ y, (if y = v then φ ((G.codeg x v : ℝ) / n) else 0)
      = ∑ x, φ ((G.codeg v x : ℝ) / n) := by
    simp [codeg_comm G]
  rw [sum_eq G h0, Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    codeg_split G h0 v x y]
  simp only [Finset.sum_add_distrib]
  rw [s1, s2, s3, q]
  ring

/-- The sum of the contributions. -/
theorem sum_q (h0 : φ 0 = 0) : ∑ v, q φ G v
    = 2 * G.sum φ + 1 / 2 * ∑ x, ∑ y, (G.codeg x y : ℝ) * inc φ n (G.codeg x y) := by
  have h2 : ∑ v, ∑ p ∈ link G v, inc φ n (G.codeg p.1 p.2)
      = ∑ x, ∑ y, (G.codeg x y : ℝ) * inc φ n (G.codeg x y) := by
    simp only [link, Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    unfold ThreeGraph.codeg
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_nbhd]
    exact adj_rot G
  simp only [q, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h2, sum_eq G h0]
  ring

/-- The map that sends `v` to `w` and fixes all other vertices. -/
def cloneMap (v w : V) : V → V := Function.update id v w

@[simp] theorem cloneMap_self (v w : V) : cloneMap v w v = w := by simp [cloneMap]

theorem cloneMap_of_ne {v w t : V} (h : t ≠ v) : cloneMap v w t = t := by
  simp [cloneMap, Function.update_of_ne h]

/-- `G` with the vertex `v` replaced by a copy of `w`. -/
def clone (v w : V) : ThreeGraph V := comap G (cloneMap v w)

theorem clone_adj (v w x y z : V) :
    Adj (clone G v w) x y z ↔ Adj G (cloneMap v w x) (cloneMap v w y) (cloneMap v w z) :=
  comap_adj G _ x y z

/-- Away from `v` the two `3`-graphs agree. -/
theorem clone_dv (v w x y : V) : dv (clone G v w) v x y = dv G v x y := by
  unfold dv
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h, hx, hy, hz⟩
    rw [clone_adj, cloneMap_of_ne hx, cloneMap_of_ne hy, cloneMap_of_ne hz] at h
    exact ⟨h, hx, hy, hz⟩
  · rintro ⟨h, hx, hy, hz⟩
    refine ⟨?_, hx, hy, hz⟩
    rw [clone_adj, cloneMap_of_ne hx, cloneMap_of_ne hy, cloneMap_of_ne hz]
    exact h

theorem clone_link (v w : V) :
    link (clone G v w) v = (link G w).filter fun p => p.1 ≠ v ∧ p.2 ≠ v := by
  ext ⟨x, y⟩
  simp only [mem_link, mem_filter, clone_adj, cloneMap_self]
  constructor
  · intro h
    have hx : x ≠ v := by
      rintro rfl; rw [cloneMap_self] at h; exact h.ne.1 rfl
    have hy : y ≠ v := by
      rintro rfl; rw [cloneMap_self] at h; exact h.ne.2.1 rfl
    rw [cloneMap_of_ne hx, cloneMap_of_ne hy] at h
    exact ⟨h, hx, hy⟩
  · rintro ⟨h, hx, hy⟩
    rw [cloneMap_of_ne hx, cloneMap_of_ne hy]; exact h

theorem codeg_le_clone (v w : V) {x y : V} (hx : x ≠ v) (hy : y ≠ v) (h : Adj G w x y) :
    G.codeg x y ≤ (clone G v w).codeg x y := by
  unfold ThreeGraph.codeg
  refine Finset.card_le_card fun z hz => ?_
  rw [mem_nbhd, clone_adj, cloneMap_of_ne hx, cloneMap_of_ne hy]
  by_cases hz' : z = v
  · subst hz'; rw [cloneMap_self]; exact (adj_rot G).1 h
  · rw [cloneMap_of_ne hz']; exact (mem_nbhd G).1 hz

variable {G} {ρ Λ : ℝ}

theorem phi_le_clone (h : StrictAdmissible φ) (hn : 0 < n) (hs : Slope φ ρ Λ) (hΛ : 0 ≤ Λ)
    (hρ : ∀ x y, (G.codeg x y : ℝ) ≤ ρ * n) (v w x : V) :
    φ ((G.codeg w x : ℝ) / n) ≤ φ (((clone G v w).codeg v x : ℝ) / n) + Λ / n
      + (if x = v then φ 1 else 0) := by
  have h1' : 0 ≤ φ 1 := (pos h one_pos le_rfl).le
  have hd1 : ∀ (H : ThreeGraph V) (a b : V), (H.codeg a b : ℝ) / n ≤ 1 := fun H a b =>
    (div_le_one hn).2 (codeg_le_card H a b)
  have hd0 : ∀ (H : ThreeGraph V) (a b : V), 0 ≤ (H.codeg a b : ℝ) / n := fun H a b => by positivity
  have hΛn : 0 ≤ Λ / n := by positivity
  by_cases hx : x = v
  · subst hx
    have := mono h (hd0 G w x) (hd1 G w x) le_rfl
    have h2 := h.nonneg _ ⟨hd0 (clone G x w) x x, hd1 _ _ _⟩
    simp only [ite_true]; linarith
  simp only [hx, ite_false, add_zero]
  have h2 : G.codeg w x ≤ (clone G v w).codeg v x + 1 := by
    unfold ThreeGraph.codeg
    refine le_trans (Finset.card_le_card (t := insert v ((clone G v w).nbhd v x)) ?_)
      (Finset.card_insert_le _ _)
    intro z hz
    by_cases hzv : z = v
    · subst hzv; exact mem_insert_self _ _
    · refine mem_insert_of_mem ?_
      rw [mem_nbhd, clone_adj, cloneMap_self, cloneMap_of_ne hx, cloneMap_of_ne hzv]
      exact (mem_nbhd G).1 hz
  rcases Nat.lt_or_ge ((clone G v w).codeg v x) (G.codeg w x) with h3 | h3
  · have h4 : G.codeg w x = (clone G v w).codeg v x + 1 := by omega
    have h5 := inc_le hn hs (d := G.codeg w x) (by omega) (hρ w x)
    unfold inc at h5
    have h6 : ((clone G v w).codeg v x : ℝ) = G.codeg w x - 1 := by rw [h4]; push_cast; ring
    rw [h6]; linarith
  · have := mono h (hd0 G w x) (div_le_div_of_nonneg_right (by exact_mod_cast h3 :
      (G.codeg w x : ℝ) ≤ (clone G v w).codeg v x) hn.le) (hd1 _ _ _)
    linarith

theorem sum_link_le_clone (h : StrictAdmissible φ) (hn : 0 < n) (hs : Slope φ ρ Λ) (hΛ : 0 ≤ Λ)
    (hρ : ∀ x y, (G.codeg x y : ℝ) ≤ ρ * n) (v w : V) :
    ∑ p ∈ link G w, inc φ n (G.codeg p.1 p.2)
      ≤ ∑ p ∈ link (clone G v w) v, inc φ n ((clone G v w).codeg p.1 p.2) + 2 * Λ := by
  rw [clone_link, ← Finset.sum_filter_add_sum_filter_not (link G w) (fun p => p.1 ≠ v ∧ p.2 ≠ v)]
  have h1 : ∑ p ∈ (link G w).filter (fun p => p.1 ≠ v ∧ p.2 ≠ v), inc φ n (G.codeg p.1 p.2)
      ≤ ∑ p ∈ (link G w).filter (fun p => p.1 ≠ v ∧ p.2 ≠ v),
          inc φ n ((clone G v w).codeg p.1 p.2) := by
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hl, hx, hy⟩ := mem_filter.1 hp
    have hl := (mem_link G).1 hl
    exact inc_mono h hn (codeg_pos_of_link hl) (codeg_le_clone G v w hx hy hl) (codeg_le_card _ _ _)
  have h2 : ∑ p ∈ (link G w).filter (fun p => ¬ (p.1 ≠ v ∧ p.2 ≠ v)), inc φ n (G.codeg p.1 p.2)
      ≤ 2 * Λ := by
    have hcard : ((link G w).filter (fun p => ¬ (p.1 ≠ v ∧ p.2 ≠ v))).card
        ≤ 2 * Fintype.card V := by
      have hsub : (link G w).filter (fun p => ¬ (p.1 ≠ v ∧ p.2 ≠ v))
          ⊆ (univ.image fun y : V => (v, y)) ∪ (univ.image fun x : V => (x, v)) := by
        rintro ⟨x, y⟩ hp
        have := (mem_filter.1 hp).2
        simp only [ne_eq, not_and_or, not_not] at this
        rcases this with rfl | rfl
        · exact mem_union_left _ (mem_image.2 ⟨y, mem_univ _, rfl⟩)
        · exact mem_union_right _ (mem_image.2 ⟨x, mem_univ _, rfl⟩)
      refine le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) ?_)
      have h3 := Finset.card_image_le (s := (univ : Finset V)) (f := fun y : V => (v, y))
      have h4 := Finset.card_image_le (s := (univ : Finset V)) (f := fun x : V => (x, v))
      rw [Finset.card_univ] at h3 h4
      omega
    calc ∑ p ∈ (link G w).filter (fun p => ¬ (p.1 ≠ v ∧ p.2 ≠ v)), inc φ n (G.codeg p.1 p.2)
        ≤ ∑ _p ∈ (link G w).filter (fun p => ¬ (p.1 ≠ v ∧ p.2 ≠ v)), Λ / n :=
          Finset.sum_le_sum fun p hp =>
            inc_le hn hs (codeg_pos_of_link ((mem_link G).1 (mem_filter.1 hp).1)) (hρ _ _)
      _ = (((link G w).filter (fun p => ¬ (p.1 ≠ v ∧ p.2 ≠ v))).card : ℝ) * (Λ / n) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * Fintype.card V : ℕ) : ℝ) * (Λ / n) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 2 * Λ := by push_cast; field_simp
  linarith

/-- Step 1. -/
theorem contribution (h : StrictAdmissible φ) (hG : G.Free) (hn : 0 < n)
    (hmax : ∀ H : ThreeGraph V, H.Free → H.sum φ ≤ G.sum φ) (hs : Slope φ ρ Λ) (hΛ : 0 ≤ Λ)
    (hρ : ∀ x y, (G.codeg x y : ℝ) ≤ ρ * n) {Q : ℝ} (hQ : Q * n ^ 2 ≤ ∑ v, q φ G v) (v : V) :
    Q * n - (φ 1 + 2 * Λ) ≤ q φ G v := by
  obtain ⟨w, -, hw⟩ := Finset.exists_max_image univ (q φ G) ⟨v, mem_univ v⟩
  have h1 : ∑ u, q φ G u ≤ n * q φ G w := by
    calc ∑ u, q φ G u ≤ ∑ _u : V, q φ G w := Finset.sum_le_sum fun u hu => hw u hu
      _ = n * q φ G w := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hqw : Q * n ≤ q φ G w := by
    have : n * (Q * n) ≤ n * q φ G w := by nlinarith
    exact le_of_mul_le_mul_left this hn
  have hle := hmax _ (comap_free hG (cloneMap v w))
  change (clone G v w).sum φ ≤ G.sum φ at hle
  have e1 := two_mul_sum_eq G h.zero v
  have e2 := two_mul_sum_eq (clone G v w) h.zero v
  simp only [clone_dv G] at e2
  have h3 : ∑ x, φ ((G.codeg w x : ℝ) / n)
      ≤ ∑ x, φ (((clone G v w).codeg v x : ℝ) / n) + Λ + φ 1 := by
    refine (Finset.sum_le_sum fun x _ => phi_le_clone h hn hs hΛ hρ v w x).trans ?_
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite_eq', mem_univ, ite_true]
    rw [mul_div_cancel₀ _ hn.ne']
  have h4 := sum_link_le_clone h hn hs hΛ hρ v w
  have h5 : q φ G w ≤ q φ (clone G v w) v + (φ 1 + 2 * Λ) := by
    unfold q; linarith
  linarith

end Three.Exact
