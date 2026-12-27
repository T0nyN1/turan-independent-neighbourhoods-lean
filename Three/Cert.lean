import Three.Cert.Tight1
import Three.Cert.Tight2
import Three.Cert.Strict1

/-!
# Section 3: the inequalities for small codegrees

`tight` is Proposition 3.1 with the estimate (3.6), `strict` is Proposition 3.2 with a uniform gap. The parameter `a` runs through
boxes with ends in `ℤ / 8192`; every box has a certificate that the kernel checks (`Three/Cert/Box*.lean`).
-/

namespace Three

open Cert

theorem distW_nonneg {V : Type} [Fintype V] [DecidableEq V] (G H : ThreeGraph V) {x : V → ℝ} (hx : IsWeight x) : 0 ≤ distW G H x :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun i _ => hx.nonneg i

/-- Proposition 3.1. -/
theorem tight : Tight := by
  intro V _ _ G x a hG hx ha h1 h2
  constructor
  · obtain ⟨u, v, huv, h⟩ := ha.2
    have S := Setup.of_max hG hx ha huv h
    clear h
    rcases le_total a (4803 / 8192) with h | h
    · exact tight2 S (by linarith) h
    rcases le_total a (4818 / 8192) with h | h
    · exact tight3 S (by linarith) h
    rcases le_total a (4841 / 8192) with h | h
    · exact tight4 S (by linarith) h
    rcases le_total a (4875 / 8192) with h | h
    · exact tight5 S (by linarith) h
    rcases le_total a (4901 / 8192) with h | h
    · exact tight6 S (by linarith) h
    rcases le_total a (4939 / 8192) with h | h
    · exact tight7 S (by linarith) h
    rcases le_total a (4997 / 8192) with h | h
    · exact tight8 S (by linarith) h
    rcases le_total a (5084 / 8192) with h | h
    · exact tight9 S (by linarith) h
    rcases le_total a (5214 / 8192) with h | h
    · exact tight10 S (by linarith) h
    rcases le_total a (5410 / 8192) with h | h
    · exact tight11 S (by linarith) h
    exact tight12 S (by linarith) (by linarith)
  · intro u v huv h
    have S := Setup.of_max hG hx ha huv h
    have d := distW_nonneg G (odd (G.nbhd u v)) hx
    rcases le_total a (5215 / 8192) with h | h
    · have := tight0 S (by linarith) h
      norm_num at this
      linarith
    · have := tight1 S h (by linarith)
      norm_num at this
      linarith

/-- Proposition 3.2. -/
theorem strict : Strict := by
  intro V _ _ G x a hG hx ha h1 h2
  obtain ⟨u, v, huv, h⟩ := ha.2
  have S := Setup.of_max hG hx ha huv h
  clear h
  refine ⟨strict13 S (by linarith) (by linarith), ?_⟩
  rcases le_total a (4260 / 8192) with h | h
  · exact strict14 S (by linarith) h
  rcases le_total a (4506 / 8192) with h | h
  · exact strict15 S (by linarith) h
  rcases le_total a (4649 / 8192) with h | h
  · exact strict16 S (by linarith) h
  rcases le_total a (4721 / 8192) with h | h
  · exact strict17 S (by linarith) h
  exact strict18 S (by linarith) (by linarith)

end Three
