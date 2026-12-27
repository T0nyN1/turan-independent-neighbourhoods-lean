import Powers.Adm.Hand
import Powers.Adm.Cert

/-!
# Theorem 3.3: admissible pairs

`admHand` is part (i), in `Powers/Adm/Hand.lean`. Part (ii) follows here from the certificates: one list of boxes at the exponent `p_k` for each of
`k = 5, …, 8`, and two lists for `k = 4`, at `3.89` and at `3.95`.
-/

namespace Powers

open AdmPart

/-- Part (ii) of Theorem 3.3. -/
theorem admSmall : AdmSmall := by
  rintro k p (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
  · rcases le_total p (79 / 20) with h' | h'
    · obtain ⟨l, hl⟩ := s4a_ok
      exact segment (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) s4a_head hl s4a_end (by push_cast; exact h)
        (Or.inr (by push_cast; exact h'))
    · obtain ⟨l, hl⟩ := s4b_ok
      exact segment (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) s4b_head hl s4b_end (by push_cast; exact h') (Or.inl rfl)
  · obtain ⟨l, hl⟩ := s5_ok
    exact segment (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) s5_head hl s5_end (by push_cast; exact h) (Or.inl rfl)
  · obtain ⟨l, hl⟩ := s6_ok
    exact segment (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) s6_head hl s6_end (by push_cast; linarith) (Or.inl rfl)
  · obtain ⟨l, hl⟩ := s7_ok
    exact segment (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) s7_head hl s7_end (by push_cast; exact h) (Or.inl rfl)
  · obtain ⟨l, hl⟩ := s8_ok
    exact segment (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) s8_head hl s8_end (by push_cast; exact h) (Or.inl rfl)

end Powers
