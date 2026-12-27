import PowersFive.High.Leaf
import PowersFive.High.Bits

/-!
# The meaning of packed numbers and tables

`Pk t e d N r`: the number `N` stands for a polynomial of degree at most `d` with integer coefficients, whose absolute values have a sum at most `2 ^ e`, and `r` is its value
at `t`. `Qk` is the same for tables, with two more variables.
-/

namespace PowersFive.High

set_option exponentiation.threshold 6000

open Powers.Band (addL mulL evL evL_addL evL_mulL evL_map ev0 ev1 ev2 ev3 add1 mul1 add2 mul2 add3 mul3 P1 P2 P3 length_addL)

/-! ## Lists -/

section Generic

variable {R S T U : Type}

theorem map_addL {φ : R → S} {f : R → R → R} {f' : S → S → S} (h : ∀ a b, φ (f a b) = f' (φ a) (φ b)) :
    ∀ l m : List R, (addL f l m).map φ = addL f' (l.map φ) (m.map φ)
  | [], m => by simp [addL]
  | a :: l, [] => by simp [addL]
  | a :: l, b :: m => by simp [addL, h, map_addL h l m]

theorem map_mulL {φ : R → S} {f g : R → R → R} {z : R} {f' g' : S → S → S} (h : ∀ a b, φ (f a b) = f' (φ a) (φ b)) (h' : ∀ a b, φ (g a b) = g' (φ a) (φ b)) :
    ∀ l m : List R, (mulL f g z l m).map φ = mulL f' g' (φ z) (l.map φ) (m.map φ)
  | [], m => by simp [mulL]
  | [a], m => by simp only [mulL, List.map_cons, List.map_nil, List.map_map]; exact List.map_congr_left fun b _ => h' a b
  | a :: b :: l, m => by
    have ih := map_mulL (z := z) h h' (b :: l) m
    simp only [mulL, List.map_cons] at ih ⊢
    rw [map_addL h, List.map_cons, ih]
    congr 1
    simp only [List.map_map]
    exact List.map_congr_left fun b _ => h' a b

/-- The sum of the norms of the entries. -/
def nL (ν : R → ℕ) (l : List R) : ℕ := (l.map ν).sum

theorem nL_addL {ν : R → ℕ} {f : R → R → R} (h : ∀ a b, ν (f a b) ≤ ν a + ν b) : ∀ l m : List R, nL ν (addL f l m) ≤ nL ν l + nL ν m
  | [], m => by simp [addL, nL]
  | a :: l, [] => by simp [addL, nL]
  | a :: l, b :: m => by
    have ih := nL_addL h l m
    have := h a b
    simp only [nL, addL, List.map_cons, List.sum_cons] at ih ⊢; omega

theorem nL_map {ν : S → ℕ} {ν' : R → ℕ} {g : R → S} {c : ℕ} (h : ∀ b, ν (g b) ≤ c * ν' b) : ∀ l : List R, nL ν (l.map g) ≤ c * nL ν' l
  | [] => by simp [nL]
  | b :: l => by
    have ih := nL_map h l
    have := h b
    simp only [nL, List.map_cons, List.sum_cons, mul_add] at ih ⊢; omega

theorem nL_mulL {ν : R → ℕ} {f g : R → R → R} {z : R} (h : ∀ a b, ν (f a b) ≤ ν a + ν b) (h' : ∀ a b, ν (g a b) ≤ ν a * ν b) (hz : ν z = 0) :
    ∀ l m : List R, nL ν (mulL f g z l m) ≤ nL ν l * nL ν m
  | [], m => by simp [mulL, nL]
  | [a], m => by
    have := nL_map (h' a) m
    simpa [mulL, nL] using this
  | a :: b :: l, m => by
    have ih := nL_mulL h h' hz (b :: l) m
    have h1 := nL_map (h' a) m
    have h2 := nL_addL h (m.map (g a)) (z :: mulL f g z (b :: l) m)
    have h3 : nL ν (z :: mulL f g z (b :: l) m) = nL ν (mulL f g z (b :: l) m) := by simp [nL, hz]
    rw [h3] at h2
    have h4 : nL ν (a :: b :: l) = ν a + nL ν (b :: l) := by simp [nL]
    rw [h4, add_mul]
    exact h2.trans (add_le_add h1 ih)

theorem all_addL {P : R → Prop} {f : R → R → R} (h : ∀ a b, P a → P b → P (f a b)) : ∀ l m : List R, (∀ a ∈ l, P a) → (∀ a ∈ m, P a) → ∀ a ∈ addL f l m, P a
  | [], m => by simp [addL]
  | a :: l, [] => by simp [addL]
  | a :: l, b :: m => by
    intro h1 h2 c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h _ _ (h1 _ List.mem_cons_self) (h2 _ List.mem_cons_self)
    · exact all_addL h l m (fun a ha => h1 a (List.mem_cons_of_mem _ ha)) (fun a ha => h2 a (List.mem_cons_of_mem _ ha)) c hc

theorem all_mulL {P P' Q : R → Prop} {f g : R → R → R} {z : R} (h : ∀ a b, Q a → Q b → Q (f a b)) (h' : ∀ a b, P a → P' b → Q (g a b)) (hz : Q z) :
    ∀ l m : List R, (∀ a ∈ l, P a) → (∀ a ∈ m, P' a) → ∀ a ∈ mulL f g z l m, Q a
  | [], m => by simp [mulL]
  | [a], m => by
    intro h1 h2 c hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
    exact h' _ _ (h1 _ List.mem_cons_self) (h2 _ hb)
  | a :: b :: l, m => by
    intro h1 h2
    have ih := all_mulL (z := z) h h' hz (b :: l) m (fun a ha => h1 a (List.mem_cons_of_mem _ ha)) h2
    refine all_addL h _ _ (fun c hc => ?_) fun c hc => ?_
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
      exact h' _ _ (h1 _ List.mem_cons_self) (h2 _ hb)
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact hz
      · exact ih c hc

theorem length_mulL {f g : R → R → R} {z : R} : ∀ l m : List R, (mulL f g z l m).length ≤ l.length + m.length - 1
  | [], m => by simp [mulL]
  | [a], m => by simp [mulL]
  | a :: b :: l, m => by
    have ih := length_mulL (f := f) (g := g) (z := z) (b :: l) m
    simp only [mulL, length_addL, List.length_map, List.length_cons] at ih ⊢; omega

theorem vz_addL {R : Type*} [CommRing R] (B : R) : ∀ l m : List ℤ, vz B (addL Int.add l m) = vz B l + vz B m
  | [], m => by simp [addL, vz]
  | a :: l, [] => by simp [addL, vz]
  | a :: l, b :: m => by
    have : ((Int.add a b : ℤ) : R) = a + b := Int.cast_add a b
    simp only [addL, vz, vz_addL B l m, this]; ring

theorem vz_map {R : Type*} [CommRing R] (B : R) (a : ℤ) : ∀ l : List ℤ, vz B (l.map (Int.mul a)) = a * vz B l
  | [] => by simp [vz]
  | b :: l => by
    have : ((Int.mul a b : ℤ) : R) = a * b := Int.cast_mul a b
    simp only [List.map_cons, vz, vz_map B a l, this]; ring

theorem vz_cast {R : Type*} [CommRing R] {B : ℤ} {B' : R} (h : (B : R) = B') : ∀ l : List ℤ, ((vz B l : ℤ) : R) = vz B' l
  | [] => by simp [vz]
  | c :: l => by simp only [vz, Int.cast_add, Int.cast_mul, vz_cast h l, h]; push_cast; rfl

theorem vz_mulL {R : Type*} [CommRing R] (B : R) : ∀ l m : List ℤ, vz B (mulL Int.add Int.mul 0 l m) = vz B l * vz B m
  | [], m => by simp [mulL, vz]
  | [a], m => by simp only [mulL, vz, vz_map]; ring
  | a :: b :: l, m => by
    have ih := vz_mulL B (b :: l) m
    simp only [mulL, vz] at ih ⊢
    rw [vz_addL, vz_map, vz, ih]; push_cast; ring

end Generic

/-! ## Packed numbers -/

theorem H1_eq : H1 = ones 511 11 := by
  have h := ones_eq 511 11
  unfold H1
  rw [show (5632 : ℕ) = (511 + 1) * 11 from rfl, ← h, show (512 : ℕ) = 511 + 1 from rfl]
  exact Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by norm_num)))

theorem Wm_eq : Wm = 2 ^ ((511 + 1) * 11) := rfl
theorem Wm_pos : 0 < Wm := by unfold Wm; positivity

attribute [local irreducible] Wm

/-- The ring in which the packed numbers are added and multiplied. -/
abbrev Zm := ZMod Wm

/-- The base. -/
def Bm : Zm := 2 ^ (511 + 1)
theorem Bm_eq : ((2 ^ 512 : ℕ) : Zm) = Bm := by unfold Bm; rw [Nat.cast_pow, Nat.cast_ofNat]
theorem Bm_def : Bm = 2 ^ (511 + 1) := rfl

attribute [irreducible] Bm

abbrev nrm : List ℤ → ℕ := nL Int.natAbs

def Pk (t : ℝ) (e d N : ℕ) (r : ℝ) : Prop := ∃ l : P1, (N : Zm) = vz Bm l ∧ nrm l ≤ 2 ^ e ∧ l.length ≤ d + 1 ∧ ev1 t l = r

variable {t : ℝ} {e e' d d' N M : ℕ} {r s : ℝ}

theorem Pk.mono (h : Pk t e d N r) (he : e ≤ e') (hd : d ≤ d') : Pk t e' d' N r := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  exact ⟨l, h1, h2.trans (Nat.pow_le_pow_right (by norm_num) he), by omega, h4⟩

theorem Pk.eq (h : Pk t e d N r) (hr : r = s) : Pk t e d N s := hr ▸ h

theorem nrm_add (l m : P1) : nrm (add1 l m) ≤ nrm l + nrm m := nL_addL (fun a b => Int.natAbs_add_le a b) l m
theorem nrm_mul (l m : P1) : nrm (mul1 l m) ≤ nrm l * nrm m := nL_mulL (fun a b => Int.natAbs_add_le a b) (fun a b => (Int.natAbs_mul a b).le) rfl l m

theorem Pk.add (h : Pk t e d N r) (h' : Pk t e d M s) : Pk t (e + 1) d (Nat.add N M) (r + s) := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  obtain ⟨m, h1', h2', h3', h4'⟩ := h'
  refine ⟨add1 l m, ?_, ?_, ?_, ?_⟩
  · have : ((Nat.add N M : ℕ) : Zm) = N + M := Nat.cast_add N M
    rw [this, h1, h1']; exact (vz_addL Bm l m).symm
  · refine (nrm_add l m).trans ((add_le_add h2 h2').trans (le_of_eq ?_)); ring
  · unfold add1; rw [length_addL]; omega
  · rw [Powers.Band.ev1_add, h4, h4']

theorem Pk.mul' (h : Pk t e d N r) (h' : Pk t e' d' M s) : Pk t (e + e') (d + d') (Nat.mul N M) (r * s) := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  obtain ⟨m, h1', h2', h3', h4'⟩ := h'
  refine ⟨mul1 l m, ?_, ?_, ?_, ?_⟩
  · have : ((Nat.mul N M : ℕ) : Zm) = N * M := Nat.cast_mul N M
    rw [this, h1, h1']; exact (vz_mulL Bm l m).symm
  · refine (nrm_mul l m).trans ((Nat.mul_le_mul h2 h2').trans (le_of_eq ?_)); rw [pow_add]
  · refine (length_mulL l m).trans ?_; omega
  · rw [Powers.Band.ev1_mul, h4, h4']

theorem cast_mod (N : ℕ) : ((Nat.mod N Wm : ℕ) : Zm) = N := ZMod.natCast_mod N Wm

theorem Pk.mod (h : Pk t e d N r) : Pk t e d (Nat.mod N Wm) r := by
  obtain ⟨l, h1, h2⟩ := h
  exact ⟨l, by rw [cast_mod, h1], h2⟩

theorem Pk.mul (h : Pk t e d N r) (h' : Pk t e' d' M s) : Pk t (e + e') (d + d') (ml N M) (r * s) := (h.mul' h').mod

theorem cast_ng (N : ℕ) : ((ng N : ℕ) : Zm) = -N := by
  have h1 : Nat.mod N Wm ≤ Wm := (Nat.mod_lt N Wm_pos).le
  have h2 : ((Nat.sub Wm (Nat.mod N Wm) : ℕ) : Zm) = (Wm : Zm) - (Nat.mod N Wm : ℕ) := Nat.cast_sub h1
  unfold ng
  rw [h2, cast_mod, ZMod.natCast_self, zero_sub]

theorem natAbs_neg1 (a : ℤ) : (Int.mul (-1) a).natAbs = a.natAbs := by
  change ((-1) * a).natAbs = _; rw [neg_one_mul, Int.natAbs_neg]

theorem ev1_map (c : ℤ) (l : P1) : ev1 t (l.map (Int.mul c)) = c * ev1 t l :=
  evL_map (φ := ev0) (c := c) (fun a => Powers.Band.ev0_mul c a) l

theorem Pk.neg (h : Pk t e d N r) : Pk t e d (ng N) (-r) := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  refine ⟨l.map (Int.mul (-1)), ?_, ?_, by simpa using h3, ?_⟩
  · rw [cast_ng, h1, vz_map]; push_cast; ring
  · refine le_trans (le_of_eq ?_) h2
    simp only [nrm, nL, List.map_map]
    congr 1
    exact List.map_congr_left fun a _ => natAbs_neg1 a
  · rw [ev1_map, h4]; push_cast; ring

theorem Pk.sub (h : Pk t e d N r) (h' : Pk t e d M s) : Pk t (e + 1) d (sb N M) (r - s) := (h.add h'.neg).eq (by ring)

theorem Pk.const {c : ℕ} (h : c ≤ 2 ^ e) : Pk t e 0 c c := ⟨[(c : ℤ)], by simp [vz], by simpa [nrm, nL] using h, by simp, by simp [ev1, evL, ev0]⟩

theorem Pk.zero : Pk t e d 0 0 := ⟨[], by simp [vz], by simp [nrm, nL], by simp, by simp [ev1, evL]⟩

theorem Pk.iz {c : ℤ} (h : c.natAbs ≤ 2 ^ e) (hW : c.natAbs ≤ Wm) : Pk t e 0 (iz c) c := by
  refine ⟨[c], ?_, by simpa [nrm, nL] using h, by simp, by simp [ev1, evL, ev0]⟩
  cases c with
  | ofNat n => simp [High.iz, vz]
  | negSucc n =>
    have h1 : n + 1 ≤ Wm := hW
    have h2 : ((Nat.sub Wm (n + 1) : ℕ) : Zm) = (Wm : Zm) - ((n + 1 : ℕ) : Zm) := Nat.cast_sub h1
    simp only [High.iz, h2, ZMod.natCast_self, vz, mul_zero, add_zero, Int.cast_negSucc, zero_sub]

theorem Pk.ln {x y : ℕ} (h : x + y ≤ 2 ^ e) : Pk t e 1 (ln x y) (x + y * t) := by
  refine ⟨[(x : ℤ), y], ?_, by simpa [nrm, nL] using h, by simp, by simp [ev1, evL, ev0]; ring⟩
  have : ((High.ln x y : ℕ) : Zm) = x + y * ((2 ^ 512 : ℕ) : Zm) := by
    have h1 : High.ln x y = x + y * 2 ^ 512 := rfl
    rw [h1, Nat.cast_add, Nat.cast_mul]
  rw [this, Bm_eq]; simp [vz]; ring

theorem Pk.bin (n : ℕ) : Pk t n n ((1 + 2 ^ 512) ^ n) ((1 + t) ^ n) := by
  have h : Pk t 1 1 (1 + 2 ^ 512) (1 + t) := by
    have h1 : Pk t 1 1 (High.ln 1 1) ((1 : ℕ) + (1 : ℕ) * t) := Pk.ln (by norm_num)
    have h2 : High.ln 1 1 = 1 + 2 ^ 512 := congrArg (1 + ·) (Nat.one_mul (2 ^ 512))
    rw [h2] at h1
    exact h1.eq (by push_cast; ring)
  generalize 1 + 2 ^ 512 = B at h
  induction n with
  | zero => exact (Pk.const (c := 1) (e := 0) (by norm_num)).eq (by norm_num)
  | succ n ih =>
    have := ih.mul' h
    rw [← pow_succ] at this
    exact this

/-! ## Bit operations -/

theorem abs_lt_of_nrm {l : P1} (h : nrm l ≤ 2 ^ e) (he : e ≤ 510) : ∀ c ∈ l, |c| < 2 ^ 511 := by
  intro c hc
  have h1 : c.natAbs ≤ nrm l := List.single_le_sum (by simp) _ (List.mem_map_of_mem hc)
  have h2 : c.natAbs < 2 ^ 511 := (h1.trans h).trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  rw [Int.abs_eq_natAbs]; exact_mod_cast h2

theorem mod_eq_dg {l : P1} (h1 : (N : Zm) = vz Bm l) (h2 : ∀ c ∈ l, |c| < 2 ^ 511) (h3 : l.length ≤ 11) : Nat.mod (Nat.add N H) Wm = dg 511 11 l := by
  have h4 : dg 511 11 l < Wm := Wm_eq ▸ dg_lt 11 l h2
  have h5 : ((Nat.add N H : ℕ) : Zm) = (dg 511 11 l : ℕ) := by
    rw [dg_eq 11 l h3 h2, ← Bm_def]
    have : ((Nat.add N H : ℕ) : Zm) = N + H := Nat.cast_add N H
    have hH : ((H : ℕ) : Zm) = 2 ^ 511 * ((ones 511 11 : ℕ) : Zm) := by unfold H; rw [H1_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [this, h1, hH]
  have h6 := (ZMod.natCast_eq_natCast_iff _ _ _).1 h5
  have h7 : Nat.add N H % Wm = dg 511 11 l % Wm := h6
  exact h7.trans (Nat.mod_eq_of_lt h4)

theorem Pk.nn (h : Pk t e d N r) (he : e ≤ 510) (hd : d ≤ 10) (ht : 0 ≤ t) (hN : nn N = true) : 0 ≤ r := by
  obtain ⟨l, h1, h2, h3, rfl⟩ := h
  have h4 := abs_lt_of_nrm h2 he
  have h5 := mod_eq_dg h1 h4 (by omega)
  have h6 : Nat.land (Nat.mod (Nat.add N H) Wm) H = H := Nat.eq_of_beq_eq_true hN
  rw [h5] at h6
  have h7 := test 11 l (by omega) h4 (by rw [← H1_eq]; exact h6)
  clear h1 h2 h3 h4 h5 h6 hN
  induction l with
  | nil => exact le_rfl
  | cons c l ih =>
    have := ih fun c hc => h7 c (List.mem_cons_of_mem _ hc)
    have h8 : (0 : ℝ) ≤ c := by exact_mod_cast h7 c List.mem_cons_self
    exact add_nonneg h8 (mul_nonneg ht this)

theorem ev_pz (ht : 0 ≤ t) : ∀ l : P1, 0 ≤ ev1 t (l.map pz) ∧ ev1 t l ≤ ev1 t (l.map pz)
  | [] => by simp [ev1, evL]
  | c :: l => by
    obtain ⟨h1, h2⟩ := ev_pz ht l
    have h3 : (0 : ℝ) ≤ (pz c : ℤ) := by exact_mod_cast (pz_eq c ▸ le_max_right c 0)
    have h4 : (c : ℝ) ≤ (pz c : ℤ) := by exact_mod_cast (pz_eq c ▸ le_max_left c 0)
    refine ⟨add_nonneg h3 (mul_nonneg ht h1), add_le_add h4 (mul_le_mul_of_nonneg_left h2 ht)⟩

theorem ps_list {l : P1} (h1 : (N : Zm) = vz Bm l) (h2 : nrm l ≤ 2 ^ e) (h3 : l.length ≤ d + 1) (he : e ≤ 510) (hd : d ≤ 10) :
    Pk t e d (ps N) (ev1 t (l.map pz)) := by
  have h4 := abs_lt_of_nrm h2 he
  have h5 := mod_eq_dg h1 h4 (by omega)
  refine ⟨l.map pz, ?_, ?_, by simpa using h3, rfl⟩
  · have h6 := posPart 11 l (by omega) h4
    have h7 : High.ps N = dg 511 11 l &&& ((dg 511 11 l >>> 511) &&& ones 511 11) * (2 ^ 511 - 1) := by
      unfold High.ps; rw [h5, H1_eq]; rfl
    have h8 := congrArg (Int.cast : ℤ → Zm) h6
    rw [← h7] at h8
    have h9 := vz_cast (R := Zm) (B := 2 ^ (511 + 1)) (B' := Bm) (by rw [Bm_def, Int.cast_pow, Int.cast_ofNat]) (l.map pz)
    rw [h9] at h8
    exact_mod_cast h8
  · refine le_trans ?_ h2
    clear h1 h2 h3 h4 h5
    induction l with
    | nil => simp
    | cons c l ih =>
      have : (pz c).natAbs ≤ c.natAbs := by cases c <;> simp [pz]
      simp only [nrm, nL, List.map_cons, List.sum_cons] at ih ⊢; omega

theorem Pk.ps (h : Pk t e d N r) (he : e ≤ 510) (hd : d ≤ 10) (ht : 0 ≤ t) : ∃ r', 0 ≤ r' ∧ r ≤ r' ∧ Pk t e d (ps N) r' := by
  obtain ⟨l, h1, h2, h3, rfl⟩ := h
  exact ⟨_, (ev_pz ht l).1, (ev_pz ht l).2, ps_list h1 h2 h3 he hd⟩

/-- A number is the difference of the two positive parts. -/
theorem Pk.split (h : Pk t e d N r) (he : e ≤ 510) (hd : d ≤ 10) (ht : 0 ≤ t) :
    ∃ r₁ r₂, 0 ≤ r₁ ∧ 0 ≤ r₂ ∧ r = r₁ - r₂ ∧ Pk t e d (High.ps N) r₁ ∧ Pk t e d (High.ps (ng N)) r₂ := by
  obtain ⟨l, h1, h2, h3, rfl⟩ := h
  have g1 : ((ng N : ℕ) : Zm) = vz Bm (l.map (Int.mul (-1))) := by rw [cast_ng, h1, vz_map]; push_cast; ring
  have g2 : nrm (l.map (Int.mul (-1))) ≤ 2 ^ e := by
    refine le_trans (le_of_eq ?_) h2
    simp only [nrm, nL, List.map_map]
    congr 1
    exact List.map_congr_left fun a _ => natAbs_neg1 a
  refine ⟨_, _, (ev_pz ht l).1, (ev_pz ht (l.map (Int.mul (-1)))).1, ?_, ps_list h1 h2 h3 he hd, ps_list g1 g2 (by simpa using h3) he hd⟩
  clear h1 h2 h3 g1 g2
  induction l with
  | nil => simp [ev1, evL]
  | cons c l ih =>
    have h0 : (c : ℝ) = (pz c : ℤ) - (pz (Int.mul (-1) c) : ℤ) := by
      have : c = pz c - pz (Int.mul (-1) c) := by
        rw [pz_eq, pz_eq]
        have : Int.mul (-1) c = -c := neg_one_mul c
        rw [this]; omega
      exact_mod_cast this
    simp only [List.map_cons]
    change (c : ℝ) + t * ev1 t l = ((pz c : ℤ) : ℝ) + t * ev1 t (l.map pz) - (((pz (Int.mul (-1) c) : ℤ) : ℝ) + t * ev1 t ((l.map (Int.mul (-1))).map pz))
    rw [h0]; linear_combination t * ih

theorem Pk.mx (h : Pk t e d N r) (h' : Pk t e d M s) (he : e ≤ 509) (hd : d ≤ 10) (ht : 0 ≤ t) : ∃ r', r ≤ r' ∧ s ≤ r' ∧ Pk t (e + 2) d (mx N M) r' := by
  obtain ⟨x, h1, h2, h3⟩ := (h.sub h').ps (by omega) hd ht
  exact ⟨s + x, by linarith, by linarith, (h'.mono (by omega) le_rfl).add h3⟩

/-! ## Tables -/

abbrev cT (T : T2) : List (List Zm) := T.map (List.map Nat.cast)
abbrev vT (l : P3) : List (List Zm) := l.map (List.map (vz Bm))
abbrev nr3 : P3 → ℕ := nL (nL nrm)

/-- `x`, `y`: the values of the two other variables. -/
def Qk (x y t : ℝ) (e d : ℕ) (T : T2) (r : ℝ) : Prop :=
  ∃ l : P3, cT T = vT l ∧ nr3 l ≤ 2 ^ e ∧ (∀ q ∈ l, ∀ c ∈ q, c.length ≤ d + 1) ∧ ev3 x y t l = r

variable {x y : ℝ} {T T' : T2}

theorem Qk.mono (h : Qk x y t e d T r) (he : e ≤ e') (hd : d ≤ d') : Qk x y t e' d' T r := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  exact ⟨l, h1, h2.trans (Nat.pow_le_pow_right (by norm_num) he), fun q hq c hc => (h3 q hq c hc).trans (by omega), h4⟩

theorem Qk.eq (h : Qk x y t e d T r) (hr : r = s) : Qk x y t e d T s := hr ▸ h

theorem Qk.add (h : Qk x y t e d T r) (h' : Qk x y t e d T' s) : Qk x y t (e + 1) d (aT T T') (r + s) := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  obtain ⟨m, h1', h2', h3', h4'⟩ := h'
  refine ⟨add3 l m, ?_, ?_, ?_, ?_⟩
  · have e1 : cT (aT T T') = addL (addL (· + ·)) (cT T) (cT T') := map_addL (map_addL fun a b => Nat.cast_add a b) T T'
    have e2 : vT (add3 l m) = addL (addL (· + ·)) (vT l) (vT m) := map_addL (map_addL fun a b => vz_addL Bm a b) l m
    rw [e1, e2, h1, h1']
  · refine (nL_addL (nL_addL nrm_add) l m).trans ((add_le_add h2 h2').trans (le_of_eq ?_)); ring
  · refine all_addL (P := fun q => ∀ c ∈ q, c.length ≤ d + 1) (fun a b ha hb => all_addL (P := fun c => c.length ≤ d + 1) (fun a b ha hb => ?_) a b ha hb) l m h3 h3'
    unfold add1; rw [length_addL]; omega
  · rw [Powers.Band.ev3_add, h4, h4']

theorem cast_ml (a b : ℕ) : ((ml a b : ℕ) : Zm) = a * b := (cast_mod _).trans (Nat.cast_mul a b)

theorem Qk.mul (h : Qk x y t e d T r) (h' : Qk x y t e' d' T' s) : Qk x y t (e + e') (d + d') (mT T T') (r * s) := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  obtain ⟨m, h1', h2', h3', h4'⟩ := h'
  refine ⟨mul3 l m, ?_, ?_, ?_, ?_⟩
  · have e1 : cT (mT T T') = mulL (addL (· + ·)) (mulL (· + ·) (· * ·) 0) [] (cT T) (cT T') :=
      map_mulL (map_addL fun a b => Nat.cast_add a b) (fun a b => (map_mulL (fun a b => Nat.cast_add a b) cast_ml a b).trans (by rw [Nat.cast_zero])) T T'
    have e2 : vT (mul3 l m) = mulL (addL (· + ·)) (mulL (· + ·) (· * ·) 0) [] (vT l) (vT m) :=
      map_mulL (map_addL fun a b => vz_addL Bm a b) (fun a b => map_mulL (fun a b => vz_addL Bm a b) (fun a b => vz_mulL Bm a b) a b) l m
    rw [e1, e2, h1, h1']
  · refine (nL_mulL (nL_addL nrm_add) (nL_mulL nrm_add nrm_mul rfl) rfl l m).trans ((Nat.mul_le_mul h2 h2').trans (le_of_eq ?_)); rw [pow_add]
  · have ha : ∀ a b : P1, a.length ≤ d + d' + 1 → b.length ≤ d + d' + 1 → (add1 a b).length ≤ d + d' + 1 := fun a b ha hb => by unfold add1; rw [length_addL]; omega
    refine all_mulL (P := fun q => ∀ c ∈ q, c.length ≤ d + 1) (P' := fun q => ∀ c ∈ q, c.length ≤ d' + 1) (Q := fun q => ∀ c ∈ q, c.length ≤ d + d' + 1)
      (fun a b => all_addL ha a b) (fun a b => all_mulL ha (fun a b ha hb => ?_) (z := ([] : P1)) (by simp) a b) (fun _ h => absurd h List.not_mem_nil) l m h3 h3'
    refine (length_mulL a b).trans ?_; omega
  · rw [Powers.Band.ev3_mul, h4, h4']

/-- Multiplication of all entries by one packed number. -/
theorem Qk.smul' {f : ℕ → ℕ → ℕ} (hf : ∀ a b : ℕ, ((f a b : ℕ) : Zm) = a * b) (h : Pk t e d N r) (h' : Qk x y t e' d' T s) :
    Qk x y t (e + e') (d + d') (T.map (List.map (f N))) (r * s) := by
  obtain ⟨c, h1, h2, h3, h4⟩ := h
  obtain ⟨m, h1', h2', h3', h4'⟩ := h'
  refine ⟨m.map (List.map (mul1 c)), ?_, ?_, ?_, ?_⟩
  · have e1 : cT (T.map (List.map (f N))) = (cT T).map (List.map ((N : Zm) * ·)) := by
      simp only [List.map_map]
      refine List.map_congr_left fun q _ => ?_
      simp only [Function.comp, List.map_map]
      exact List.map_congr_left fun a _ => hf N a
    have e2 : vT (m.map (List.map (mul1 c))) = (vT m).map (List.map (vz Bm c * ·)) := by
      simp only [List.map_map]
      refine List.map_congr_left fun q _ => ?_
      simp only [Function.comp, List.map_map]
      exact List.map_congr_left fun a _ => vz_mulL Bm c a
    rw [e1, e2, h1', h1]
  · refine (nL_map (nL_map (nrm_mul c)) m).trans ((Nat.mul_le_mul h2 h2').trans (le_of_eq ?_)); rw [pow_add]
  · intro q hq a ha
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
    have := h3' q' hq' a' ha'
    refine (length_mulL c a').trans ?_; omega
  · have := evL_map (φ := ev2 y t) (x := x) (c := ev1 t c) (fun q => evL_map (φ := ev1 t) (x := y) (c := ev1 t c) (fun a => Powers.Band.ev1_mul c a) q) m
    exact this.trans (by rw [← h4, ← h4']; rfl)

theorem Qk.smul (h : Pk t e d N r) (h' : Qk x y t e' d' T s) : Qk x y t (e + e') (d + d') (sT N T) (r * s) := Qk.smul' cast_ml h h'

theorem Qk.sm {c : ℕ} (hc : c ≤ 2 ^ e) (h' : Qk x y t e' d' T s) : Qk x y t (e + e') d' (sm c T) (c * s) :=
  (Qk.smul' (fun a b => Nat.cast_mul a b) (Pk.const hc) h').mono le_rfl (by omega)

theorem Qk.neg (h : Qk x y t e d T r) : Qk x y t e d (nT T) (-r) := by
  obtain ⟨m, h1, h2, h3, h4⟩ := h
  refine ⟨m.map (List.map (List.map (Int.mul (-1)))), ?_, ?_, ?_, ?_⟩
  · have e1 : cT (nT T) = (cT T).map (List.map (-·)) := by
      simp only [nT, List.map_map]
      refine List.map_congr_left fun q _ => ?_
      simp only [Function.comp, List.map_map]
      exact List.map_congr_left fun a _ => cast_ng a
    have e2 : vT (m.map (List.map (List.map (Int.mul (-1))))) = (vT m).map (List.map (-·)) := by
      simp only [List.map_map]
      refine List.map_congr_left fun q _ => ?_
      simp only [Function.comp, List.map_map]
      exact List.map_congr_left fun a _ => (vz_map Bm (-1) a).trans (by push_cast; simp)
    rw [e1, e2, h1]
  · refine (nL_map (c := 1) (nL_map (c := 1) (ν' := nrm) fun a => ?_) m).trans (by rw [one_mul]; exact h2)
    rw [one_mul]
    refine le_of_eq ?_
    simp only [nrm, nL, List.map_map]
    congr 1
    exact List.map_congr_left fun a _ => natAbs_neg1 a
  · intro q hq a ha
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
    simpa using h3 q' hq' a' ha'
  · have := evL_map (φ := ev2 y t) (x := x) (c := ((-1 : ℤ) : ℝ)) (fun q => evL_map (φ := ev1 t) (x := y) (c := ((-1 : ℤ) : ℝ)) (fun a => ev1_map (-1) a) q) m
    refine this.trans ?_
    rw [← h4]; push_cast; change -1 * ev3 x y t m = _; ring

theorem Qk.t4 {a b c d' : ℕ} {ra rb rc rd : ℝ} (ha : Pk t e d a ra) (hb : Pk t e d b rb) (hc : Pk t e d c rc) (hd : Pk t e d d' rd) :
    Qk x y t (e + 2) d [[a, b], [c, d']] (ra + rb * y + x * (rc + rd * y)) := by
  obtain ⟨la, a1, a2, a3, rfl⟩ := ha
  obtain ⟨lb, b1, b2, b3, rfl⟩ := hb
  obtain ⟨lc, c1, c2, c3, rfl⟩ := hc
  obtain ⟨ld, d1, d2, d3, rfl⟩ := hd
  refine ⟨[[la, lb], [lc, ld]], by simp [a1, b1, c1, d1], ?_, by simp [a3, b3, c3, d3], ?_⟩
  · have : 2 ^ (e + 2) = 2 ^ e * 4 := by rw [pow_add]; norm_num
    simp only [nr3, nL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at a2 b2 c2 d2 ⊢
    omega
  · simp [ev3, ev2, evL]; ring

/-- A table of constants. -/
theorem Qk.const (T : T2) (h : (T.map List.sum).sum ≤ 2 ^ e) : Qk x y t e 0 T (evL (evL (fun n : ℕ => (n : ℝ)) y) x T) := by
  refine ⟨T.map (List.map fun c : ℕ => [(c : ℤ)]), ?_, ?_, ?_, ?_⟩
  · simp only [List.map_map]
    refine List.map_congr_left fun q _ => ?_
    simp only [Function.comp, List.map_map]
    exact List.map_congr_left fun a _ => by simp [vz]
  · have h1 : ∀ q : List ℕ, nL nrm (q.map fun c : ℕ => [(c : ℤ)]) = q.sum := by
      intro q
      induction q with
      | nil => rfl
      | cons c q ih => simp only [nL, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at ih ⊢; rw [ih]; simp
    refine le_trans (le_of_eq ?_) h
    simp only [nr3]
    unfold nL
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun q _ => h1 q)
  · intro q hq a ha
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
    simp
  · have h1 : ∀ q : List ℕ, ev2 y t (q.map fun c : ℕ => [(c : ℤ)]) = evL (fun n : ℕ => (n : ℝ)) y q := by
      intro q
      induction q with
      | nil => rfl
      | cons c q ih => change ev1 t [(c : ℤ)] + y * ev2 y t (q.map fun c : ℕ => [(c : ℤ)]) = _; rw [ih]; simp [ev1, evL, ev0]
    induction T with
    | nil => rfl
    | cons q T ih =>
      have ih' := ih (by simp only [List.map_cons, List.sum_cons] at h; omega)
      change ev2 y t _ + x * ev3 x y t _ = _
      rw [h1, ih']; rfl

/-- All entries are nonnegative polynomials. -/
theorem Qk.nn (h : Qk x y t e d T r) (he : e ≤ 510) (hd : d ≤ 10) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) (hT : nnT T = true) : 0 ≤ r := by
  obtain ⟨l, h1, h2, h3, rfl⟩ := h
  have hev : ∀ {R : Type} {φ : R → ℝ} {x : ℝ}, 0 ≤ x → ∀ l : List R, (∀ a ∈ l, 0 ≤ φ a) → 0 ≤ evL φ x l := by
    intro R φ x hx l
    induction l with
    | nil => intro _; exact le_rfl
    | cons a l ih => intro h; exact add_nonneg (h a List.mem_cons_self) (mul_nonneg hx (ih fun b hb => h b (List.mem_cons_of_mem _ hb)))
  refine hev hx l fun q hq => hev hy q fun c hc => ?_
  -- the entry `c` of `l` belongs to an entry of `T`
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  have hl : T.length = l.length := by simpa using congrArg List.length h1
  have e1 : (T[i]'(by omega)).map (Nat.cast : ℕ → Zm) = (l[i]).map (vz Bm) := by
    have := List.getElem_of_eq h1 (i := i) (by simpa using by omega)
    simpa using this
  have hl' : (T[i]'(by omega)).length = (l[i]).length := by simpa using congrArg List.length e1
  have e2 : (((T[i]'(by omega))[j]'(by omega) : ℕ) : Zm) = vz Bm (l[i][j]) := by
    have := List.getElem_of_eq e1 (i := j) (by simpa using by omega)
    simpa using this
  have hN : High.nn ((T[i]'(by omega))[j]'(by omega)) = true := by
    have h5 := List.all_eq_true.1 hT _ (List.getElem_mem (h := (by omega : i < T.length)))
    exact List.all_eq_true.1 h5 _ (List.getElem_mem _)
  have h6 : nrm (l[i][j]) ≤ nr3 l := by
    have h7 : nrm (l[i][j]) ≤ nL nrm l[i] := List.single_le_sum (by simp) _ (List.mem_map_of_mem hc)
    exact h7.trans (List.single_le_sum (by simp) _ (List.mem_map_of_mem hq))
  exact Pk.nn ⟨l[i][j], e2, h6.trans h2, h3 _ hq _ hc, rfl⟩ he hd ht hN

end PowersFive.High
