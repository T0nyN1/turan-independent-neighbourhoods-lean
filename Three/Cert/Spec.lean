import Three.Cert.Sums

/-!
# What a successful check of a box means

`check_spec`: for every class in the list and every column, the sum of the integers `vz` over the orderings is at most the bound.
`ev_quad`, `ev_FL`, `ev_FO`: the cubic forms that belong to the tables.
-/

namespace Three.Cert
open Finset

/-! ### Basic functions -/

theorem force_eq {α : Type} (x : ℕ) (k : ℕ → α) : force x k = k x := by cases x <;> rfl

theorem forceZ_eq {α : Type} (x : ℤ) (k : ℤ → α) : forceZ x k = k x := by
  cases x with
  | ofNat n => exact force_eq n fun n => k (Int.ofNat n)
  | negSucc n => exact force_eq n fun n => k (Int.negSucc n)

theorem all_spec {f : ℕ → Bool} {n : ℕ} (h : all f n = true) : ∀ i < n, f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have h' : cond (f n) (all f n) false = true := h
    rw [Bool.cond_eq_ite] at h'
    split_ifs at h' with h1
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h2 | rfl
    · exact ih h' i h2
    · exact h1

theorem eqZ_spec {a b : ℤ} (h : eqZ a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [eqZ]

theorem leZ_spec {z : ℕ} {y : ℤ} (h : leZ z y = true) : (z : ℤ) ≤ y := by
  cases y with
  | ofNat n => exact Int.ofNat_le.2 (Nat.le_of_ble_eq_true h)
  | negSucc n => exact absurd h (by simp [leZ])

theorem forceL_eq {α : Type} (l : List ℤ) (k : List ℤ → α) : forceL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    have : forceL (a :: l) k = forceZ a fun a => forceL l fun l => k (a :: l) := rfl
    rw [this, forceZ_eq, ih]

/-- The unpacked rows. -/
noncomputable def un (l : List (ℕ × ℕ)) : List (List ℤ) := l.map fun a => unp a.1 a.2

theorem rows_eq {α : Type} (l : List (ℕ × ℕ)) (k : List (List ℤ) → α) : rows l k = k (un l) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    have : rows (a :: l) k = forceL (unp a.1 a.2) fun r => rows l fun l => k (r :: l) := rfl
    rw [this, forceL_eq, ih]; rfl

theorem cond_true_iff {a b : Bool} : cond a b false = true ↔ a = true ∧ b = true := by cases a <;> simp

/-! ### Fields -/

set_option exponentiation.threshold 400 in
theorem ent_eq (T x : ℕ) : ent T x = fld T (4 * x) + 2 ^ 80 * fld T (4 * x + 1) + 2 ^ 160 * fld T (4 * x + 2)
    + 2 ^ 240 * fld T (4 * x + 3) := by
  have e : ∀ c, fld T (4 * x + c) = T / 2 ^ (320 * x) / 2 ^ (80 * c) % 2 ^ 80 := by
    intro c
    rw [Nat.div_div_eq_div_mul, ← pow_add, show 320 * x + 80 * c = 80 * (4 * x + c) by ring, ← Nat.shiftRight_eq_div_pow]; rfl
  have e0 : ent T x = T / 2 ^ (320 * x) % 2 ^ 320 := by rw [← Nat.shiftRight_eq_div_pow]; rfl
  have := e 0
  rw [Nat.add_zero] at this
  rw [e0, this, e 1, e 2, e 3]
  generalize T / 2 ^ (320 * x) = n
  norm_num
  omega

theorem fld_pack {a b c d : ℕ} (ha : a < 2 ^ 80) (hb : b < 2 ^ 80) (hc : c < 2 ^ 80) (hd : d < 2 ^ 80) :
    fld (a + 2 ^ 80 * b + 2 ^ 160 * c + 2 ^ 240 * d) 0 = a ∧ fld (a + 2 ^ 80 * b + 2 ^ 160 * c + 2 ^ 240 * d) 1 = b ∧
    fld (a + 2 ^ 80 * b + 2 ^ 160 * c + 2 ^ 240 * d) 2 = c ∧ fld (a + 2 ^ 80 * b + 2 ^ 160 * c + 2 ^ 240 * d) 3 = d := by
  have e : ∀ T c, fld T c = T / 2 ^ (80 * c) % 2 ^ 80 := by
    intro T c; rw [← Nat.shiftRight_eq_div_pow]; rfl
  simp only [e]
  norm_num at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem okF_spec {T x : ℕ} {c : ℤ} (h : okF T x c = true) : (fld T x : ℤ) = c + 2 ^ 68 ∧ fld T x ≤ 2 ^ 69 := by
  unfold okF at h
  rw [force_eq, cond_true_iff] at h
  refine ⟨?_, ?_⟩
  · have := eqZ_spec h.2
    exact this
  · have := Nat.le_of_ble_eq_true h.1
    norm_num; exact this

theorem okT_spec {f : ℕ → ℕ → ℤ} {n T : ℕ} (h : okT f n T = true) :
    ∀ x < n, ∀ c < 4, (fld T (4 * x + c) : ℤ) = f x c + 2 ^ 68 ∧ fld T (4 * x + c) ≤ 2 ^ 69 := by
  intro x hx c hc
  have := all_spec h x hx
  simp only [force_eq, cond_true_iff] at this
  obtain ⟨h0, h1, h2, h3⟩ := this
  interval_cases c
  · exact okF_spec h0
  · exact okF_spec h1
  · exact okF_spec h2
  · exact okF_spec h3

/-! ### Indices -/

section generic
variable {ι : Type*} {κ : ι → ℕ} {β : ι → ι → ι → ℕ}

theorem f1_lt (hκ : ∀ i, κ i ≤ 1) (hβ : ∀ i j k, β i j k ≤ 1) (i j k : ι) : f1 κ β i j k < 8 := by
  show κ j + (2 * κ k + 4 * β i j k) < 8
  have := hκ j; have := hκ k; have := hβ i j k; omega

theorem f3_lt (hκ : ∀ i, κ i ≤ 1) (hβ : ∀ i j k, β i j k ≤ 1) (i j k l : ι) : f3 κ β i j k l < 16 := by
  show κ l + (2 * β i j l + (4 * β i k l + 8 * β j k l)) < 16
  have := hκ l; have := hβ i j l; have := hβ i k l; have := hβ j k l; omega

theorem t3_lt (hκ : ∀ i, κ i ≤ 1) (hβ : ∀ i j k, β i j k ≤ 1) (i j k : ι) : t3 κ β i j k < 8 := by
  have h : t3 κ β i j k = cond (and (Nat.ble (κ i) (κ j)) (Nat.ble (κ j) (κ k))) (κ i + (κ j + κ k) + 4 * β i j k) 4 := rfl
  rw [h, Bool.cond_eq_ite]
  have := hκ i; have := hκ j; have := hκ k; have := hβ i j k
  split_ifs <;> omega

theorem f4_lt (hκ : ∀ i, κ i ≤ 1) (hβ : ∀ i j k, β i j k ≤ 1) (i j k l : ι) : f4 κ β i j k l < 256 := by
  show κ i + (2 * κ j + (4 * κ k + 8 * κ l)) + (16 * β i j k + (32 * β i j l + (64 * β i k l + 128 * β j k l))) < 256
  have := hκ i; have := hκ j; have := hκ k; have := hκ l
  have := hβ i j k; have := hβ i j l; have := hβ i k l; have := hβ j k l; omega

variable (κ β) in
theorem i1_def (i j k l p : ι) : i1 κ β i j k l p = 8 * (8 * κ i + f1 κ β i j k) + f1 κ β i l p := rfl
variable (κ β) in
theorem i3_def (i j k l p : ι) : i3 κ β i j k l p = 16 * (16 * t3 κ β i j k + f3 κ β i j k l) + f3 κ β i j k p := rfl
variable (κ β) in
theorem iL_def (i j k l p : ι) : iL κ β i j k l p = f4 κ β i j k l + 256 * β i j p := rfl
variable (κ β) in
theorem iO_def (i j k l p : ι) : iO κ β i j k l p = κ i + (2 * κ j + 4 * κ k) + (8 * β i j k + (16 * β i j l + 32 * β i j p)) := rfl

end generic

/-- The value of one ordering in column `c` (scale `2 ^ 58`). -/
noncomputable def vz {ι : Type*} (B : Box) (κ : ι → ℕ) (β : ι → ι → ι → ℕ) (i j k l p : ι) (c : ℕ) : ℤ :=
  F1 (un B.r10) (un B.r11) (i1 κ β i j k l p) c + F3 (un B.r30) (un B.r31) (i3 κ β i j k l p) c
    + FL B.lo B.hi B.lam (iL κ β i j k l p) c + FO B.g (iO κ β i j k l p) c

theorem col_le (s i : ℕ) : col s i ≤ 1 := by unfold col; cases Nat.ble s i <;> simp

theorem bit_le (m i j k : ℕ) : bit m i j k ≤ 1 := by
  have : bit m i j k = (m >>> idx i j k) % 2 := rfl
  omega

theorem main_spec {T1 T3 TL TO : ℕ} {cs : List (List ℤ)} {l : List ℕ} (h : main T1 T3 TL TO cs l = true) :
    ∀ x ∈ l, leF (tot (val (col (x / 1024)) (bit (x % 1024)) T1 T3 TL TO)) (nth cs (x / 1024)) = true := by
  induction l with
  | nil => simp
  | cons y l ih =>
    have h' : (force (y / 1024) fun s => force (y % 1024) fun m =>
      cond (force (tot (val (col s) (bit m) T1 T3 TL TO)) fun Z => leF Z (nth cs s)) (main T1 T3 TL TO cs l) false) = true := h
    simp only [force_eq, cond_true_iff] at h'
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h'.1
    · exact ih h'.2 x hx

/-- The meaning of a successful check. -/
theorem check_spec {B : Box} {l : List ℕ} (h : check B l = true) : ∀ x ∈ l, ∀ c < 4,
    ∑ t ∈ P5, vz B (fun i : Fin 5 => col (x / 1024) i) (fun i j k : Fin 5 => bit (x % 1024) i j k) (t 0) (t 1) (t 2) (t 3) (t 4) c
      ≤ nthZ (nth B.cs (x / 1024)) c := by
  unfold check at h
  simp only [rows_eq, force_eq, cond_true_iff] at h
  obtain ⟨h1, h3, hL, hO, hm⟩ := h
  revert h1 h3 hL hO hm
  generalize build _ _ _ = T1
  generalize build _ _ _ = T3
  generalize build _ _ _ = TL
  generalize build _ _ _ = TO
  intro h1 h3 hL hO hm x hx c hc
  have h1 := okT_spec h1
  have h3 := okT_spec h3
  have hL := okT_spec hL
  have hO := okT_spec hO
  have hm := main_spec hm x hx
  set κ : Fin 5 → ℕ := fun i => col (x / 1024) i with hκd
  set β : Fin 5 → Fin 5 → Fin 5 → ℕ := fun i j k => bit (x % 1024) i j k with hβd
  have hκ : ∀ i, κ i ≤ 1 := fun i => col_le _ _
  have hβ : ∀ i j k, β i j k ≤ 1 := fun i j k => bit_le _ _ _ _
  let V : (Fin 5 → Fin 5) → ℕ → ℕ := fun t c =>
    fld T1 (4 * i1 κ β (t 0) (t 1) (t 2) (t 3) (t 4) + c) + fld T3 (4 * i3 κ β (t 0) (t 1) (t 2) (t 3) (t 4) + c)
      + fld TL (4 * iL κ β (t 0) (t 1) (t 2) (t 3) (t 4) + c) + fld TO (4 * iO κ β (t 0) (t 1) (t 2) (t 3) (t 4) + c)
  have hV : ∀ t, ∀ c < 4, (V t c : ℤ) = vz B κ β (t 0) (t 1) (t 2) (t 3) (t 4) c + 4 * 2 ^ 68 ∧ V t c ≤ 4 * 2 ^ 69 := by
    intro t c hc
    have l1 : i1 κ β (t 0) (t 1) (t 2) (t 3) (t 4) < 128 := by
      have := hκ (t 0); have := f1_lt hκ hβ (t 0) (t 1) (t 2); have := f1_lt hκ hβ (t 0) (t 3) (t 4); rw [i1_def]; omega
    have l3 : i3 κ β (t 0) (t 1) (t 2) (t 3) (t 4) < 2048 := by
      have := t3_lt hκ hβ (t 0) (t 1) (t 2); have := f3_lt hκ hβ (t 0) (t 1) (t 2) (t 3); have := f3_lt hκ hβ (t 0) (t 1) (t 2) (t 4)
      rw [i3_def]; omega
    have lL : iL κ β (t 0) (t 1) (t 2) (t 3) (t 4) < 512 := by
      have := f4_lt hκ hβ (t 0) (t 1) (t 2) (t 3); have := hβ (t 0) (t 1) (t 4); rw [iL_def]; omega
    have lO : iO κ β (t 0) (t 1) (t 2) (t 3) (t 4) < 64 := by
      have := hκ (t 0); have := hκ (t 1); have := hκ (t 2)
      have := hβ (t 0) (t 1) (t 2); have := hβ (t 0) (t 1) (t 3); have := hβ (t 0) (t 1) (t 4); rw [iO_def]; omega
    obtain ⟨a1, b1⟩ := h1 _ l1 c hc
    obtain ⟨a3, b3⟩ := h3 _ l3 c hc
    obtain ⟨aL, bL⟩ := hL _ lL c hc
    obtain ⟨aO, bO⟩ := hO _ lO c hc
    refine ⟨?_, ?_⟩
    · simp only [V, vz, Nat.cast_add, a1, a3, aL, aO]; ring
    · simp only [V]; omega
  let W : ℕ → ℕ := fun c => ∑ t ∈ P5, V t c
  have hW : ∀ c < 4, W c < 2 ^ 80 := by
    intro c hc
    have : W c ≤ ∑ _t ∈ P5, 4 * 2 ^ 69 := Finset.sum_le_sum fun t _ => (hV t c hc).2
    rw [sum_P5_const] at this
    refine lt_of_le_of_lt this ?_
    norm_num
  have hZ : tot (val (col (x / 1024)) (bit (x % 1024)) T1 T3 TL TO) = W 0 + 2 ^ 80 * W 1 + 2 ^ 160 * W 2 + 2 ^ 240 * W 3 := by
    rw [tot_eq]
    simp only [W, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have : val (col (x / 1024)) (bit (x % 1024)) T1 T3 TL TO (t 0) (t 1) (t 2) (t 3) (t 4) =
      ent T1 (i1 κ β (t 0) (t 1) (t 2) (t 3) (t 4)) + ent T3 (i3 κ β (t 0) (t 1) (t 2) (t 3) (t 4))
        + (ent TL (iL κ β (t 0) (t 1) (t 2) (t 3) (t 4)) + ent TO (iO κ β (t 0) (t 1) (t 2) (t 3) (t 4))) := rfl
    rw [this]
    simp only [ent_eq, V, Nat.add_zero]
    ring
  have hf := fld_pack (hW 0 (by omega)) (hW 1 (by omega)) (hW 2 (by omega)) (hW 3 (by omega))
  rw [← hZ] at hf
  have hfc : fld (tot (val (col (x / 1024)) (bit (x % 1024)) T1 T3 TL TO)) c = W c := by
    interval_cases c
    · exact hf.1
    · exact hf.2.1
    · exact hf.2.2.1
    · exact hf.2.2.2
  have hle := leZ_spec (all_spec hm c hc)
  rw [hfc] at hle
  have hb : bnd (nth B.cs (x / 1024)) c = nthZ (nth B.cs (x / 1024)) c + 480 * 2 ^ 68 := by
    show nthZ (nth B.cs (x / 1024)) c + _ = _
    norm_num
  have hsum : (W c : ℤ) = ∑ t ∈ P5, vz B κ β (t 0) (t 1) (t 2) (t 3) (t 4) c + 480 * 2 ^ 68 := by
    simp only [W, Nat.cast_sum]
    rw [Finset.sum_congr rfl fun t _ => (hV t c hc).1, Finset.sum_add_distrib, sum_P5_const]
    norm_num
  rw [hsum, hb] at hle
  linarith

end Three.Cert
