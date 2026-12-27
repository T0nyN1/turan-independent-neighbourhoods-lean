import Mathlib

/-!
# Signed digits in one natural number

`dg w n l` has the digits `c + 2 ^ w` in the base `2 ^ (w + 1)`, where `c` runs through the list `l`, filled up with zeros to `n` entries. One bit test shows that all
`c` are nonnegative (`test`), and a few bit operations replace all `c` by their positive parts (`posPart`).
-/

namespace PowersFive.High

/-- `Σ cᵢ B ^ i` -/
def vz {R : Type*} [CommRing R] (B : R) : List ℤ → R
  | [] => 0
  | c :: l => c + B * vz B l

/-- positive part -/
def pz : ℤ → ℤ
  | .ofNat n => .ofNat n
  | .negSucc _ => 0

theorem pz_eq (c : ℤ) : pz c = max c 0 := by
  cases c with
  | ofNat n => simp [pz]
  | negSucc n => exact (max_eq_right (Int.negSucc_lt_zero n).le).symm

/-- `1 + B + … + B ^ (n - 1)` -/
def ones (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + 2 ^ (w + 1) * ones w n

def dg (w : ℕ) : ℕ → List ℤ → ℕ
  | 0, _ => 0
  | n + 1, [] => 2 ^ w + 2 ^ (w + 1) * dg w n []
  | n + 1, c :: l => (c + 2 ^ w).toNat + 2 ^ (w + 1) * dg w n l

theorem ones_eq (w : ℕ) : ∀ n, (2 ^ (w + 1) - 1) * ones w n = 2 ^ ((w + 1) * n) - 1
  | 0 => by simp [ones]
  | n + 1 => by
    have ih := ones_eq w n
    have h1 : 1 ≤ 2 ^ (w + 1) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ ((w + 1) * n) := Nat.one_le_two_pow
    have h3 : 1 ≤ 2 ^ ((w + 1) * (n + 1)) := Nat.one_le_two_pow
    zify [h1, h2, h3] at ih ⊢
    rw [ones]; push_cast
    have : (2 : ℤ) ^ ((w + 1) * (n + 1)) = 2 ^ (w + 1) * 2 ^ ((w + 1) * n) := by rw [← pow_add]; congr 1; ring
    rw [this]
    linear_combination (2 : ℤ) ^ (w + 1) * ih

variable {w : ℕ}

theorem dg_lt : ∀ (n : ℕ) (l : List ℤ), (∀ c ∈ l, |c| < 2 ^ w) → dg w n l < 2 ^ ((w + 1) * n)
  | 0, _, _ => by simp [dg]
  | n + 1, [], _ => by
    have ih := dg_lt n [] (by simp)
    have e : 2 ^ ((w + 1) * (n + 1)) = 2 ^ (w + 1) * 2 ^ ((w + 1) * n) := by rw [← pow_add]; congr 1; ring
    have h := Nat.mul_le_mul_left (2 ^ (w + 1)) (Nat.succ_le_of_lt ih)
    have h1 : 2 ^ w < 2 ^ (w + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [dg, e]; rw [Nat.succ_eq_add_one, mul_add, mul_one] at h; omega
  | n + 1, c :: l, hl => by
    have ih := dg_lt n l fun c hc => hl c (List.mem_cons_of_mem _ hc)
    have e : 2 ^ ((w + 1) * (n + 1)) = 2 ^ (w + 1) * 2 ^ ((w + 1) * n) := by rw [← pow_add]; congr 1; ring
    have h := Nat.mul_le_mul_left (2 ^ (w + 1)) (Nat.succ_le_of_lt ih)
    have hc := abs_lt.1 (hl c List.mem_cons_self)
    have h1 : (c + 2 ^ w).toNat < 2 ^ (w + 1) := by
      have : (2 : ℤ) ^ (w + 1) = 2 ^ w + 2 ^ w := by ring
      zify; rw [Int.toNat_of_nonneg (by linarith)]; linarith
    rw [dg, e]; rw [Nat.succ_eq_add_one, mul_add, mul_one] at h; omega

/-- The value of `dg`. -/
theorem dg_eq {R : Type*} [CommRing R] : ∀ (n : ℕ) (l : List ℤ), l.length ≤ n → (∀ c ∈ l, |c| < 2 ^ w) →
    (dg w n l : R) = vz (2 ^ (w + 1) : R) l + 2 ^ w * (ones w n : R)
  | 0, l, h, _ => by
    have : l = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
    subst this; simp [dg, vz, ones]
  | n + 1, [], _, _ => by
    have ih := dg_eq (R := R) n [] (by simp) (by simp)
    rw [dg, ones]; push_cast; rw [ih]; simp only [vz]; ring
  | n + 1, c :: l, h, hl => by
    have ih := dg_eq (R := R) n l (by simpa using h) fun c hc => hl c (List.mem_cons_of_mem _ hc)
    have hc := abs_lt.1 (hl c List.mem_cons_self)
    have h1 : (((c + 2 ^ w).toNat : ℕ) : R) = (c : R) + 2 ^ w := by
      have h2 : (((c + 2 ^ w).toNat : ℕ) : ℤ) = c + 2 ^ w := Int.toNat_of_nonneg (by linarith)
      have h3 := congrArg (Int.cast : ℤ → R) h2
      push_cast at h3; exact h3
    rw [dg, ones]; push_cast; rw [ih, h1]; simp only [vz]; ring

/-- Bitwise `and`, digit by digit. -/
theorem land_dig {m x y x' y' : ℕ} (hx : x < 2 ^ m) (hy : y < 2 ^ m) : (x + 2 ^ m * x') &&& (y + 2 ^ m * y') = (x &&& y) + 2 ^ m * (x' &&& y') := by
  have hz : 0 < 2 ^ m := by positivity
  rw [← Nat.mod_add_div ((x + 2 ^ m * x') &&& (y + 2 ^ m * y')) (2 ^ m), Nat.and_mod_two_pow, Nat.and_div_two_pow]
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.add_mul_div_left _ _ hz, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy, zero_add]

theorem toNat_lt {c : ℤ} (hc : |c| < 2 ^ w) : (c + 2 ^ w).toNat < 2 ^ (w + 1) := by
  have h := abs_lt.1 hc
  have : (2 : ℤ) ^ (w + 1) = 2 ^ w + 2 ^ w := by ring
  zify; rw [Int.toNat_of_nonneg (by linarith)]; linarith

/-- The bit test. -/
theorem test : ∀ (n : ℕ) (l : List ℤ), l.length ≤ n → (∀ c ∈ l, |c| < 2 ^ w) → dg w n l &&& 2 ^ w * ones w n = 2 ^ w * ones w n → ∀ c ∈ l, 0 ≤ c
  | 0, l, h, _, _ => by
    have : l = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
    subst this; simp
  | n + 1, [], _, _, _ => by simp
  | n + 1, c :: l, h, hl, e => by
    have hn : 2 ^ w < 2 ^ (w + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hz : 0 < 2 ^ (w + 1) := by positivity
    have hc := hl c List.mem_cons_self
    have hu := toNat_lt hc
    have e' : 2 ^ w * ones w (n + 1) = 2 ^ w + 2 ^ (w + 1) * (2 ^ w * ones w n) := by rw [ones]; ring
    rw [dg, e', land_dig hu hn] at e
    have hlt : (c + 2 ^ w).toNat &&& 2 ^ w < 2 ^ (w + 1) := Nat.and_le_right.trans_lt hn
    have e1 := congrArg (· % 2 ^ (w + 1)) e
    have e2 := congrArg (· / 2 ^ (w + 1)) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hn] at e1
    simp only [Nat.add_mul_div_left _ _ hz, Nat.div_eq_of_lt hlt, Nat.div_eq_of_lt hn, zero_add] at e2
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · have h1 : 2 ^ w ≤ (d + 2 ^ w).toNat := by rw [← e1]; exact Nat.and_le_left
      have h2 : ((2 ^ w : ℕ) : ℤ) ≤ ((d + 2 ^ w).toNat : ℕ) := by exact_mod_cast h1
      have h3 := abs_lt.1 hc
      rw [Int.toNat_of_nonneg (by linarith)] at h2
      push_cast at h2; linarith
    · exact test n l (by simpa using h) (fun c hc => hl c (List.mem_cons_of_mem _ hc)) e2 d hd

/-- The positive parts. -/
theorem posPart : ∀ (n : ℕ) (l : List ℤ), l.length ≤ n → (∀ c ∈ l, |c| < 2 ^ w) →
    ((dg w n l &&& ((dg w n l >>> w) &&& ones w n) * (2 ^ w - 1) : ℕ) : ℤ) = vz (2 ^ (w + 1)) (l.map pz)
  | 0, l, h, _ => by
    have : l = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
    subst this; simp [dg, vz, ones]
  | n + 1, l, h, hl => by
    -- the first digit and the others
    obtain ⟨c, l', h', hl', hc, hv, hd⟩ : ∃ (c : ℤ) (l' : List ℤ), l'.length ≤ n ∧ (∀ c ∈ l', |c| < 2 ^ w) ∧ |c| < 2 ^ w ∧
        vz (2 ^ (w + 1) : ℤ) (l.map pz) = pz c + 2 ^ (w + 1) * vz (2 ^ (w + 1)) (l'.map pz) ∧
        dg w (n + 1) l = (c + 2 ^ w).toNat + 2 ^ (w + 1) * dg w n l' := by
      cases l with
      | nil =>
        refine ⟨0, [], by simp, by simp, by simp, by simp [vz, pz], ?_⟩
        rw [dg, zero_add]
        have : ((2 : ℤ) ^ w).toNat = 2 ^ w := by zify; rw [Int.toNat_of_nonneg (by positivity)]
        rw [this]
      | cons c l => exact ⟨c, l, by simpa using h, fun c hc => hl c (List.mem_cons_of_mem _ hc), hl c List.mem_cons_self, by simp [vz], rfl⟩
    have ih := posPart n l' h' hl'
    set U := dg w n l' with hU
    set u := (c + 2 ^ w).toNat with hu'
    have hu : u < 2 ^ (w + 1) := toNat_lt hc
    have hw : 0 < 2 ^ w := by positivity
    have hB : 2 ^ (w + 1) = 2 ^ w * 2 := pow_succ 2 w
    have hz : 0 < 2 ^ (w + 1) := by positivity
    have he : u / 2 ^ w < 2 := by rw [Nat.div_lt_iff_lt_mul hw]; omega
    have h1 : (u + 2 ^ (w + 1) * U) >>> w = u / 2 ^ w + 2 * U := by
      rw [Nat.shiftRight_eq_div_pow, hB, mul_assoc, Nat.add_mul_div_left _ _ hw]
    have h2 : ((u + 2 ^ (w + 1) * U) >>> w) &&& ones w (n + 1) = u / 2 ^ w + 2 ^ (w + 1) * ((U >>> w) &&& ones w n) := by
      rw [h1, ← Nat.mod_add_div ((u / 2 ^ w + 2 * U) &&& ones w (n + 1)) (2 ^ (w + 1)), Nat.and_mod_two_pow, Nat.and_div_two_pow, ones]
      have h3 : 1 < 2 ^ (w + 1) := by omega
      have h4 : (u / 2 ^ w + 2 * U) / 2 ^ (w + 1) = U >>> w := by
        rw [Nat.shiftRight_eq_div_pow, show 2 ^ (w + 1) = 2 * 2 ^ w by rw [hB, mul_comm], ← Nat.div_div_eq_div_mul]
        congr 1
        generalize u / 2 ^ w = e at he
        omega
      have h5 : (u / 2 ^ w + 2 * U) % 2 ^ (w + 1) % 2 = u / 2 ^ w := by
        rw [hB, mul_comm (2 ^ w) 2, Nat.mod_mul_right_mod]
        generalize u / 2 ^ w = e at he
        omega
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3, Nat.and_one_is_mod, h5, h4, Nat.add_mul_div_left _ _ hz, Nat.div_eq_of_lt h3, zero_add]
    have h6 : u / 2 ^ w * (2 ^ w - 1) < 2 ^ (w + 1) := by
      have : u / 2 ^ w * (2 ^ w - 1) ≤ 1 * (2 ^ w - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have h7 : (u &&& u / 2 ^ w * (2 ^ w - 1) : ℕ) = (pz c : ℤ) := by
      rw [pz_eq]
      have h8 := abs_lt.1 hc
      have h9 : ((u : ℕ) : ℤ) = c + 2 ^ w := Int.toNat_of_nonneg (by linarith)
      rcases le_or_gt 0 c with h0 | h0
      · have h10 : u / 2 ^ w = 1 := by
          have : 2 ^ w ≤ u := by zify; linarith
          have := (Nat.one_le_div_iff hw).2 this
          omega
        rw [h10, one_mul, Nat.and_two_pow_sub_one_eq_mod, max_eq_left h0, Nat.mod_eq_sub_mod (by zify; linarith), Nat.mod_eq_of_lt (by omega)]
        rw [Nat.cast_sub (by zify; linarith), h9]; push_cast; ring
      · have h10 : u / 2 ^ w = 0 := by
          rw [Nat.div_eq_zero_iff]; right; zify; linarith
        rw [h10, zero_mul, Nat.and_zero, max_eq_right h0.le]; rfl
    rw [hd, hv, h2, add_mul, mul_assoc, land_dig hu h6]
    push_cast at h7 ih ⊢
    rw [h7, ih]

end PowersFive.High
