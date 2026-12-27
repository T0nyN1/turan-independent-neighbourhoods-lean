import Three.Exact.Count

/-! # The four steps together, and uniform weights -/

set_option linter.unusedSectionVars false

namespace Three.Exact

open Finset

section Core

variable {V : Type*} [Fintype V] [DecidableEq V] {φ : ℝ → ℝ} {ρ Λ : ℝ}

local notation "n" => (Fintype.card V : ℝ)

/-- Steps 1 to 4 for an extremal `3`-graph that is close to `odd A`. -/
theorem core {G : ThreeGraph V} (h : StrictAdmissible φ) (hG : G.Free) (hn : 0 < n)
    (hmax : ∀ H : ThreeGraph V, H.Free → H.sum φ ≤ G.sum φ) (hs : Slope φ ρ Λ)
    (hρ : ∀ x y, (G.codeg x y : ℝ) ≤ ρ * n) (A : Finset V)
    {α γ γ' γ₁ κ pA pB p0 ξ Q ηA ηB D m μ u y : ℝ}
    (hα : (A.card : ℝ) / n = α) (hα0 : 0 < α) (hα1 : α < 1)
    (hA : Slope φ (α + γ) pA) (hB : Slope φ (1 - α + γ) pB) (h0 : Slope φ γ p0)
    (hdiff : ((diff G (odd A)).card : ℝ) ≤ D * n ^ 3) (hQ : Q * n ^ 2 ≤ ∑ v, q φ G v)
    (hγ : 0 < γ) (hγ' : γ + 1 / n ≤ γ') (hκ : D ≤ κ * γ) (hγ₁ : 1 / n ≤ γ₁)
    (hγ₁' : D < (γ₁ ^ 2 - γ₁ / n) * γ₁)
    (N : Nums φ α γ γ' γ₁ κ Λ pA pB p0 ξ (Q - (φ 1 + 2 * Λ) / n - 1 / 2 * Λ * κ) ηA ηB)
    (hm1 : m + ηA ≤ α ^ 2 - α / n + 2 * α * (1 - α))
    (hm2 : m + ηB + 2 / n ≤ α ^ 2 - α / n + 2 * α * (1 - α)) (hm : 0 < m) (hμ : D ≤ μ * m)
    (hμα : μ < α) (n3 : 1 / n ≤ u) (n4 : ηB + 2 * μ < u ^ 2 - u / n) (n7 : u + y ≤ 1)
    (hω : ∀ ω, α - μ ≤ ω → ω ≤ α + μ → 3 * (ηA + 2 * μ) < 2 * ω * (1 - ω) ∧
      3 * (ηB + 2 * μ) < ω ^ 2 - ω / n ∧ u < ω ∧ ηA + 2 * μ ≤ 2 * (y * (ω - u)) ∧
      0 < 2 * (φ (ω - 1 / n) - φ (u + y)) - Λ * y) :
    ∃ W : Finset V, W.Nonempty ∧ G.sum φ ≤ f φ (Fintype.card V) W.card ∧
      (G.sum φ = f φ (Fintype.card V) W.card → G = odd W) := by
  have hΛ : 0 ≤ Λ := N.hpA.1.trans N.hpA.2
  have hAc : (A.card : ℝ) = α * n := by rw [← hα, div_mul_cancel₀ _ hn.ne']
  have hAn : A.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < A.card := hAc ▸ mul_pos hα0 hn
    exact_mod_cast this
  have hBn : (Aᶜ).Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < (Aᶜ).card := by
      rw [card_compl_real, hAc]; nlinarith
    exact_mod_cast this
  have hq := contribution h hG hn hmax hs hΛ hρ hQ
  have hq' : ∀ v, (Q - (φ 1 + 2 * Λ) / n) * n ≤ q φ G v := fun v => by
    rw [sub_mul, div_mul_cancel₀ _ hn.ne']; exact hq v
  subst hα
  have hlink := link_shape h hG hn hs hρ A hAn hBn hA hB h0 hdiff hγ hγ' hκ hγ₁ hγ₁' N hq'
  obtain ⟨W, hW, h1, h2⟩ := better_partition G A hn hAc hdiff hm1 hm2 hm hμ hlink
  obtain ⟨ω, hωW⟩ : ∃ ω, (W.card : ℝ) = ω * n := ⟨W.card / n, (div_mul_cancel₀ _ hn.ne').symm⟩
  rw [hωW, ← sub_mul, abs_mul, abs_of_pos hn] at hW
  have hW := abs_le.1 (le_of_mul_le_mul_right hW hn)
  obtain ⟨n1, n2, n5, n6, n8⟩ := hω ω (by linarith) (by linarith)
  have hω0 : 0 < ω := by linarith
  obtain ⟨r1, r2⟩ := final_count h hG hn hs hΛ hρ W hωW hω0 h1 h2 n1 n2 n3 n4 n5 n6 n7 n8
  refine ⟨W, ?_, r1, r2⟩
  rw [← Finset.card_pos]
  have : (0 : ℝ) < W.card := hωW ▸ mul_pos hω0 hn
  exact_mod_cast this

/-- The number of ordered triples in `diff G H`. -/
theorem card_diff (G H : ThreeGraph V) :
    ((diff G H).card : ℝ) = 6 * n ^ 3 * distW G H (fun _ => 1 / n) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : diff G H = ∅ := by ext x; exact (hV.false x.1).elim
    simp [this]
  have hn : 0 < n := by exact_mod_cast Fintype.card_pos
  let K : ThreeGraph V := ⟨symmDiff G.edges H.edges, fun e he => by
    rcases mem_symmDiff.1 he with h | h
    exacts [G.card_eq_three e h.1, H.card_eq_three e h.1]⟩
  have h1 := sum_triples K (fun _ => (1 : ℝ))
  have h2 : ∑ i : V, ∑ j : V, ∑ k : V, (if ({i, j, k} : Finset V) ∈ K.edges then (1 : ℝ) * 1 * 1 else 0)
      = (diff G H).card := by
    rw [diff, Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    have : ({i, j, k} : Finset V) ∈ K.edges ↔ ¬(Adj G i j k ↔ Adj H i j k) := by
      change _ ∈ symmDiff G.edges H.edges ↔ _
      rw [mem_symmDiff]; unfold Adj; tauto
    simp only [this]
    split_ifs <;> simp
  rw [← h2, h1, distW, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [Finset.prod_const, Finset.prod_const, K.card_eq_three e he]
  field_simp

end Core

section Uniform

variable {V : Type} [Fintype V] [DecidableEq V] {φ : ℝ → ℝ} (G : ThreeGraph V)

local notation "n" => (Fintype.card V : ℝ)

theorem uniform_weight (hn : 0 < n) : IsWeight (fun _ : V => 1 / n) :=
  ⟨fun _ => by positivity, by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp⟩

theorem uniform_w (i j : V) : G.w (fun _ => 1 / n) i j = (G.codeg i j : ℝ) / n := by
  rw [ThreeGraph.w, Finset.sum_const, nsmul_eq_mul, ThreeGraph.codeg]; ring

theorem uniform_S (h0 : φ 0 = 0) : G.S (fun _ => 1 / n) φ = 2 / n ^ 2 * G.sum φ := by
  rw [sum_eq G h0, ← mul_assoc, Finset.mul_sum]
  unfold ThreeGraph.S
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [uniform_w]
  split_ifs with h
  · subst h; simp [h0]
  · ring

theorem uniform_max (hn : 2 ≤ Fintype.card V) : ∃ u v, u ≠ v ∧
    G.MaxWeight (fun _ => 1 / n) ((G.codeg u v : ℝ) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < Fintype.card V)
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card V)
  obtain ⟨⟨u, v⟩, h1, h2⟩ := Finset.exists_max_image ((univ : Finset V).offDiag)
    (fun p => G.codeg p.1 p.2) ⟨(a, b), by simp [hab]⟩
  have huv : u ≠ v := by simpa using h1
  refine ⟨u, v, huv, fun i j hij => ?_, u, v, huv, uniform_w G u v⟩
  rw [uniform_w]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h2 (i, j) (by simp [hij])) hn'.le

end Uniform

/-- It suffices to show that an extremal `3`-graph is not better than some `odd W`, with equality only for `odd W`. -/
theorem exactFor_of {φ : ℝ → ℝ} (h0 : φ 0 = 0) {N : ℕ}
    (H : ∀ G : ThreeGraph (Fin N), G.Free → (∀ H : ThreeGraph (Fin N), H.Free → H.sum φ ≤ G.sum φ) →
      ∃ W : Finset (Fin N), W.Nonempty ∧ G.sum φ ≤ f φ N W.card ∧ (G.sum φ = f φ N W.card → G = odd W)) :
    ExactFor φ N := by
  classical
  have hodd : ∀ A : Finset (Fin N), (odd A).sum φ = f φ N A.card := fun A => by
    rw [sum_odd_eq A h0, Fintype.card_fin]
  have key : ∀ G : ThreeGraph (Fin N), G.Free →
      (∀ H : ThreeGraph (Fin N), H.Free → H.sum φ ≤ G.sum φ) →
      ∃ A : Finset (Fin N), BestSize φ N A.card ∧ G = odd A := by
    intro G hG hmax
    obtain ⟨W, hW, h1, h2⟩ := H G hG hmax
    have h3 : G.sum φ = f φ N W.card := le_antisymm h1 (hodd W ▸ hmax _ (odd_free W))
    refine ⟨W, ⟨hW.card_pos, by simpa using Finset.card_le_univ W, fun k hk1 hk2 => ?_⟩, h2 h3⟩
    obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := k)
      (by simpa using hk2)
    rw [← h3, ← hA, ← hodd A]
    exact hmax _ (odd_free A)
  intro G hG
  refine ⟨key G hG, ?_⟩
  rintro ⟨A, hA, rfl⟩ K hK
  have : Finite (ThreeGraph (Fin N)) :=
    Finite.of_injective ThreeGraph.edges fun _ _ h => ThreeGraph.ext h
  have : Fintype (ThreeGraph (Fin N)) := Fintype.ofFinite _
  obtain ⟨G₀, hG₀, hmax⟩ := Finset.exists_max_image
    (univ.filter fun G : ThreeGraph (Fin N) => G.Free) (fun G => G.sum φ)
    ⟨odd ∅, by simpa using odd_free (∅ : Finset (Fin N))⟩
  have hmax' : ∀ H : ThreeGraph (Fin N), H.Free → H.sum φ ≤ G₀.sum φ := fun H hH =>
    hmax H (mem_filter.2 ⟨mem_univ _, hH⟩)
  obtain ⟨A₀, hA₀, rfl⟩ := key G₀ (mem_filter.1 hG₀).2 hmax'
  refine (hmax' K hK).trans ?_
  rw [hodd, hodd]
  exact hA.2.2 _ hA₀.1 hA₀.2.1

end Three.Exact
