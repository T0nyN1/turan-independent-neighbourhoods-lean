import Turan5.Boxes.Lists

/-!
# Boxes of parameters: what a passed final box says

`leafH_spec` and `leafL_spec` replace `force`, `cond`, `nmin`, `nmax` by the usual notions. The remaining lemmas turn the
rounded quotients into inequalities between real numbers.
-/

namespace Turan5.Boxes

open Checker

theorem cond_or {c x : Bool} (h : cond c true x = true) : c = true ∨ x = true := by
  cases c
  · exact Or.inr h
  · exact Or.inl rfl

theorem or_cases {x y : Bool} (h : or x y = true) : x = true ∨ y = true := by
  cases x
  · exact Or.inr h
  · exact Or.inl rfl

theorem and_cases {x y : Bool} (h : and x y = true) : x = true ∧ y = true := by
  cases x
  · exact absurd h Bool.false_ne_true
  · exact ⟨rfl, h⟩

theorem blt_lt {x y : ℕ} (h : Nat.blt x y = true) : x < y := Nat.le_of_ble_eq_true h
theorem ble_le {x y : ℕ} (h : Nat.ble x y = true) : x ≤ y := Nat.le_of_ble_eq_true h

/-- The condition of case (b) in the proof of Lemma 3.15, and the two special lists for the left witness. -/
def LeftList (st : Bool) (al ah eh km kp rl rh : ℕ) (l₀ : L) : Prop :=
  l₀ = leftV al (lowY km rl (S - al)) (highY kp rh ah (S - al)) rl rh
      (leftV ah (lowY km rl (S - ah)) (highY kp rh ah (S - ah)) rl rh L.nil) ∨
    ((10485760 ≤ al ∧ ah ≤ 10731520 ∧ eh ≤ 655360 ∧ rh ≤ 81920) ∧ (st = true ∨ 0 < rl) ∧
      l₀ = leftB al km kp rl rh (leftB ah km kp rl rh L.nil)) ∨
    (rh = 0 ∧ l₀ = vec (up al) 0 0 (vec (up ah) 0 0 L.nil))

/-- A passed final box, high intercept. -/
theorem leafH_spec {p : Pats} {st : Bool} {b : Box} {d : Data} (h : leafH p st b d = true) :
    (2 * b.ah < S + b.zl ∨ S - b.al < 4 * b.rl) ∨
    ∃ al eh rh km kp h2 h3 l₀, al = max b.al ((S + b.zl) / 2) ∧ eh = min b.zh (2 * b.ah - S) ∧
      rh = min b.rh (cdiv (S - al) 4) ∧ km = Nat.div (KK * (S - b.ah - rh)) (b.ah - b.zl - rh) ∧
      (kp = KK ∨ (eh + b.rl < al ∧ kp = min KK (cdiv (KK * (S - al - b.rl)) (al - eh - b.rl)))) ∧
      h2 = cdiv ((KK - kp) * rh) S ∧ h3 = cdiv (km * eh) S ∧ LeftList st al b.ah eh km kp b.rl rh l₀ ∧
      test p ⟨kp, h2, km, h3, 0⟩ d l₀
        (rightH al (lowY km b.rl (S - al)) (highY kp rh b.ah (S - al)) b.zl eh b.fl b.fh
          (rightH b.ah (lowY km b.rl (S - b.ah)) (highY kp rh b.ah (S - b.ah)) b.zl eh b.fl b.fh L.nil)) = true := by
  unfold leafH at h
  rcases cond_or h with h | h
  · left
    rcases or_cases h with h | h
    · exact Or.inl (blt_lt h)
    · exact Or.inr (blt_lt h)
  · right
    rw [force_eq] at h
    generalize e1 : nmax b.al _ = al at h
    rw [force_eq] at h
    generalize e2 : nmin b.zh _ = eh at h
    rw [force_eq] at h
    generalize e3 : nmin b.rh _ = rh at h
    rw [force_eq] at h
    generalize e4 : Nat.div (Nat.mul KK (Nat.sub (Nat.sub S b.ah) rh)) _ = km at h
    rw [force_eq] at h
    generalize e5 : cond (Nat.blt (Nat.add eh b.rl) al) _ KK = kp at h
    rw [force_eq] at h
    generalize e6 : cdiv (Nat.mul (Nat.sub KK kp) rh) S = h2 at h
    rw [force_eq] at h
    generalize e7 : cdiv (Nat.mul km eh) S = h3 at h
    rw [force_eq] at h
    rw [force_eq] at h
    rw [force_eq] at h
    rw [force_eq] at h
    refine ⟨al, eh, rh, km, kp, h2, h3, _, ?_, ?_, ?_, e4.symm, ?_, e6.symm, e7.symm, ?_, h⟩
    · rw [← e1, nmax_eq]; rfl
    · rw [← e2, nmin_eq]; rfl
    · rw [← e3, nmin_eq]; rfl
    · cases hc : Nat.blt (Nat.add eh b.rl) al
      · rw [hc] at e5; exact Or.inl e5.symm
      · rw [hc, Bool.cond_true, nmin_eq] at e5; exact Or.inr ⟨blt_lt hc, e5.symm⟩
    · unfold LeftList
      generalize hc : and (Nat.ble _ al) _ = c
      cases c
      · exact Or.inl rfl
      · rw [Bool.cond_true]
        obtain ⟨c1, hc⟩ := and_cases hc
        obtain ⟨c2, hc⟩ := and_cases hc
        obtain ⟨c3, c4⟩ := and_cases hc
        generalize hs : or st _ = s
        cases s
        · rw [Bool.cond_false]
          generalize hr : Nat.beq rh _ = s'
          cases s'
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨Nat.eq_of_beq_eq_true hr, rfl⟩)
        · refine Or.inr (Or.inl ⟨⟨ble_le c1, ble_le c2, ble_le c3, ble_le c4⟩, ?_, rfl⟩)
          rcases or_cases hs with hs | hs
          · exact Or.inl hs
          · exact Or.inr (blt_lt hs)

/-- A passed final box, low intercept. -/
theorem leafL_spec {p : Pats} {b : Box} {d : Data} (h : leafL p b d = true) :
    (41 * (S - b.al) + 81 < 81 * b.zl ∨ S - b.al < 4 * b.rl) ∨
    ∃ rh zh km kp h2, rh = min b.rh (cdiv (S - b.al) 4) ∧ zh = min b.zh (cdiv (41 * (S - b.al)) 81 + 1) ∧
      km = Nat.div (KK * (S - b.ah - (zh + rh))) (b.ah - rh) ∧
      kp = min KK (cdiv (KK * (S - b.al - b.zl - b.rl)) (b.al - b.rl)) ∧
      h2 = cdiv ((KK - kp) * rh) S ∧
      test p ⟨kp, h2, km, 0, up b.zl⟩ d
        (leftV b.al (lowY km b.rl (S - b.al)) (highY kp rh b.ah (S - b.al)) b.rl rh
          (leftV b.ah (lowY km b.rl (S - b.ah)) (highY kp rh b.ah (S - b.ah)) b.rl rh L.nil))
        (rightL b.al (lowY km b.rl (S - b.al)) (highY kp rh b.ah (S - b.al)) b.zl zh b.fl b.fh
          (rightL b.ah (lowY km b.rl (S - b.ah)) (highY kp rh b.ah (S - b.ah)) b.zl zh b.fl b.fh L.nil)) = true := by
  unfold leafL at h
  rcases cond_or h with h | h
  · left
    rcases or_cases h with h | h
    · exact Or.inl (blt_lt h)
    · exact Or.inr (blt_lt h)
  · right
    rw [force_eq] at h
    generalize e1 : nmin b.rh _ = rh at h
    rw [force_eq] at h
    generalize e2 : nmin b.zh _ = zh at h
    rw [force_eq] at h
    generalize e3 : Nat.div (Nat.mul KK (Nat.sub (Nat.sub S b.ah) (Nat.add zh rh))) _ = km at h
    rw [force_eq] at h
    generalize e4 : nmin KK _ = kp at h
    rw [force_eq] at h
    generalize e5 : cdiv (Nat.mul (Nat.sub KK kp) rh) S = h2 at h
    rw [force_eq] at h
    rw [force_eq] at h
    rw [force_eq] at h
    rw [force_eq] at h
    rw [force_eq] at h
    refine ⟨rh, zh, km, kp, h2, ?_, ?_, e3.symm, ?_, e5.symm, h⟩
    · rw [← e1, nmin_eq]; rfl
    · rw [← e2, nmin_eq]; rfl
    · rw [← e4, nmin_eq]; rfl

/-! ### Rounded quotients as inequalities -/

theorem S_pos : (0 : ℝ) < S := by rw [S_real]; norm_num
theorem KK_pos : (0 : ℝ) < KK := by rw [KK_real]; norm_num

/-- The lower bound for the slope. -/
theorem quot_low (N M : ℕ) : ((Nat.div (KK * N) M : ℕ) : ℝ) / KK * ((M : ℝ) / S) ≤ (N : ℝ) / S := by
  have h : ((Nat.div (KK * N) M : ℕ) : ℝ) * M ≤ KK * N := by exact_mod_cast Nat.div_mul_le_self (KK * N) M
  have hK := KK_pos
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hK S_pos) S_pos]
  nlinarith [mul_le_mul_of_nonneg_right h S_pos.le]

/-- The upper bound for the slope. -/
theorem quot_high (N : ℕ) {M : ℕ} (hM : 0 < M) :
    (N : ℝ) / S ≤ ((cdiv (KK * N) M : ℕ) : ℝ) / KK * ((M : ℝ) / S) := by
  have h := le_cdiv (KK * N) hM
  rw [div_le_iff₀ (by exact_mod_cast hM)] at h
  push_cast at h
  have hK := KK_pos
  rw [div_mul_div_comm, div_le_div_iff₀ S_pos (mul_pos hK S_pos)]
  nlinarith [mul_le_mul_of_nonneg_right h S_pos.le]

/-- A rounded product. -/
theorem prod_high (x y : ℕ) : (x : ℝ) / KK * ((y : ℝ) / S) ≤ ((cdiv (x * y) S : ℕ) : ℝ) / KK := by
  have h := le_cdiv (x * y) (y := S) (by rw [S_eq]; norm_num)
  have := div_le_div_of_nonneg_right h KK_pos.le
  refine le_trans (le_of_eq ?_) this
  push_cast; ring

/-- `(1 - kp / KK) (rh / S)` is at most the rounded value. -/
theorem h2_high {kp : ℕ} (rh : ℕ) (h : kp ≤ KK) :
    (1 - (kp : ℝ) / KK) * ((rh : ℝ) / S) ≤ ((cdiv ((KK - kp) * rh) S : ℕ) : ℝ) / KK := by
  refine le_trans (le_of_eq ?_) (prod_high (KK - kp) rh)
  rw [Nat.cast_sub h, sub_div, div_self KK_pos.ne']

/-- An improved upper end. -/
theorem le_min_real {x : ℝ} {m n : ℕ} (h : x ≤ (m : ℝ) / S) (h' : x * S ≤ n) : x ≤ ((min m n : ℕ) : ℝ) / S := by
  rcases min_choice m n with e | e <;> rw [e]
  · exact h
  · exact (le_div_iff₀ S_pos).2 h'

/-- The bounds for the slope, high intercept. -/
theorem slopes_high {al ah zl eh rl rh km kp : ℕ} {a e r κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1)
    (hκ : κ * (a - e - r) = 1 - a - 0 - r) (ha0 : (al : ℝ) / S ≤ a) (ha1 : a ≤ (ah : ℝ) / S) (he0 : (zl : ℝ) / S ≤ e)
    (he1 : e ≤ (eh : ℝ) / S) (hr0 : (rl : ℝ) / S ≤ r) (hr1 : r ≤ (rh : ℝ) / S) (n1 : ah ≤ S) (n2 : rh < S - ah)
    (n3 : zl + S ≤ 2 * ah) (n4 : al ≤ S) (n5 : rl ≤ S - al)
    (ekm : km = Nat.div (KK * (S - ah - rh)) (ah - zl - rh))
    (ekp : kp = KK ∨ (eh + rl < al ∧ kp = min KK (cdiv (KK * (S - al - rl)) (al - eh - rl)))) :
    Slopes km kp rl rh κ r := by
  have hS := S_pos
  have hs1 : (S : ℝ) / S = 1 := div_self hS.ne'
  have hKK : κ ≤ (KK : ℝ) / KK := by rw [div_self KK_pos.ne']; exact h1
  refine ⟨?_, ?_, ?_, ?_, hr0, hr1⟩
  · rw [ekm]
    refine Nat.div_le_of_le_mul ?_
    rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  · rcases ekp with h | ⟨-, h⟩ <;> rw [h]
    exact min_le_left _ _
  · have hM : 0 < ah - zl - rh := by omega
    have m1 : zl ≤ ah := by omega
    have m2 : rh ≤ ah - zl := by omega
    have q := quot_low (S - ah - rh) (ah - zl - rh)
    have hM' : (0 : ℝ) < ((ah - zl - rh : ℕ) : ℝ) / S := div_pos (Nat.cast_pos.2 hM) hS
    have ec : ((ah - zl - rh : ℕ) : ℝ) / S = (ah : ℝ) / S - (zl : ℝ) / S - (rh : ℝ) / S := by
      rw [Nat.cast_sub m2, Nat.cast_sub m1, sub_div, sub_div]
    have en : ((S - ah - rh : ℕ) : ℝ) / S = 1 - (ah : ℝ) / S - 0 - (rh : ℝ) / S := by
      rw [Nat.cast_sub n2.le, Nat.cast_sub n1, sub_div, sub_div, hs1, sub_zero]
    rw [← ekm, ec, en] at q
    rw [ec] at hM'
    exact slope_ge h0 h1 ha1 he0 le_rfl hr1 hκ hM' q
  · rcases ekp with h | ⟨hlt, h⟩
    · rw [h]; exact hKK
    rw [h]
    rcases min_choice KK (cdiv (KK * (S - al - rl)) (al - eh - rl)) with h | h <;> rw [h]
    · exact hKK
    have hM : 0 < al - eh - rl := by omega
    have m1 : eh ≤ al := by omega
    have m2 : rl ≤ al - eh := by omega
    have q := quot_high (S - al - rl) hM
    have hM' : (0 : ℝ) < ((al - eh - rl : ℕ) : ℝ) / S := div_pos (Nat.cast_pos.2 hM) hS
    have ec : ((al - eh - rl : ℕ) : ℝ) / S = (al : ℝ) / S - (eh : ℝ) / S - (rl : ℝ) / S := by
      rw [Nat.cast_sub m2, Nat.cast_sub m1, sub_div, sub_div]
    have en : ((S - al - rl : ℕ) : ℝ) / S = 1 - (al : ℝ) / S - 0 - (rl : ℝ) / S := by
      rw [Nat.cast_sub n5, Nat.cast_sub n4, sub_div, sub_div, hs1, sub_zero]
    rw [ec, en] at q
    rw [ec] at hM'
    exact slope_le h0 h1 ha0 he1 le_rfl hr0 hκ hM' q

/-- The bounds for the slope, low intercept. -/
theorem slopes_low {al ah zl zh rl rh km kp : ℕ} {a z r κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1)
    (hκ : κ * (a - 0 - r) = 1 - a - z - r) (ha0 : (al : ℝ) / S ≤ a) (ha1 : a ≤ (ah : ℝ) / S) (hz0 : (zl : ℝ) / S ≤ z)
    (hz1 : z ≤ (zh : ℝ) / S) (hr0 : (rl : ℝ) / S ≤ r) (hr1 : r ≤ (rh : ℝ) / S) (n1 : ah ≤ S) (n2 : rh < ah)
    (n3 : S ≤ 2 * ah) (n4 : al ≤ S) (n5 : zl ≤ S - al) (n6 : rl ≤ S - al - zl) (n7 : rl < al)
    (ekm : km = Nat.div (KK * (S - ah - (zh + rh))) (ah - rh))
    (ekp : kp = min KK (cdiv (KK * (S - al - zl - rl)) (al - rl))) :
    Slopes km kp rl rh κ r := by
  have hS := S_pos
  have hs1 : (S : ℝ) / S = 1 := div_self hS.ne'
  refine ⟨?_, ?_, ?_, ?_, hr0, hr1⟩
  · rw [ekm]
    refine Nat.div_le_of_le_mul ?_
    rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  · rw [ekp]; exact min_le_left _ _
  · by_cases hle : zh + rh ≤ S - ah
    · have q := quot_low (S - ah - (zh + rh)) (ah - rh)
      have hM' : (0 : ℝ) < ((ah - rh : ℕ) : ℝ) / S := div_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt n2)) hS
      have ec : ((ah - rh : ℕ) : ℝ) / S = (ah : ℝ) / S - 0 - (rh : ℝ) / S := by
        rw [Nat.cast_sub n2.le, sub_div, sub_zero]
      have en : ((S - ah - (zh + rh) : ℕ) : ℝ) / S = 1 - (ah : ℝ) / S - (zh : ℝ) / S - (rh : ℝ) / S := by
        rw [Nat.cast_sub hle, Nat.cast_sub n1, Nat.cast_add, sub_div, sub_div, add_div, hs1]; ring
      rw [← ekm, ec, en] at q
      rw [ec] at hM'
      exact slope_ge h0 h1 ha1 le_rfl hz1 hr1 hκ hM' q
    · have e0 : S - ah - (zh + rh) = 0 := by omega
      have : km = 0 := by rw [ekm, e0, Nat.mul_zero]; exact Nat.zero_div _
      rw [this, Nat.cast_zero, zero_div]; exact h0
  · rw [ekp]
    rcases min_choice KK (cdiv (KK * (S - al - zl - rl)) (al - rl)) with h | h <;> rw [h]
    · rw [div_self KK_pos.ne']; exact h1
    have hM : 0 < al - rl := Nat.sub_pos_of_lt n7
    have q := quot_high (S - al - zl - rl) hM
    have hM' : (0 : ℝ) < ((al - rl : ℕ) : ℝ) / S := div_pos (Nat.cast_pos.2 hM) hS
    have ec : ((al - rl : ℕ) : ℝ) / S = (al : ℝ) / S - 0 - (rl : ℝ) / S := by
      rw [Nat.cast_sub n7.le, sub_div, sub_zero]
    have en : ((S - al - zl - rl : ℕ) : ℝ) / S = 1 - (al : ℝ) / S - (zl : ℝ) / S - (rl : ℝ) / S := by
      rw [Nat.cast_sub n6, Nat.cast_sub n5, Nat.cast_sub n4, sub_div, sub_div, sub_div, hs1]
    rw [ec, en] at q
    rw [ec] at hM'
    exact slope_le h0 h1 ha0 le_rfl hz0 hr0 hκ hM' q

end Turan5.Boxes
