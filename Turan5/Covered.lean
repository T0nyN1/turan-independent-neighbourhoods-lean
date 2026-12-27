import Turan5.Cover
import Turan5.Cert.L0
import Turan5.Cert.L1
import Turan5.Cert.L2
import Turan5.Cert.L3
import Turan5.Cert.L4
import Turan5.Cert.L5
import Turan5.Cert.L6
import Turan5.Cert.H0
import Turan5.Cert.H1
import Turan5.Cert.H2
import Turan5.Cert.H3
import Turan5.Cert.H4
import Turan5.Cert.H5
import Turan5.Cert.H6
import Turan5.Cert.H7
import Turan5.Cert.H8
import Turan5.Cert.H9
import Turan5.Cert.H10
import Turan5.Cert.H11
import Turan5.Cert.H12
import Turan5.Cert.H13
import Turan5.Cert.H14

/-! # The certificates cover the range `0.52 ≤ a ≤ 0.655` (Lemmas 3.13 and 3.15) -/

namespace Turan5

open Checker Cert

theorem castS : ((S : ℕ) : ℝ) = 16384000 := by norm_num [S]

theorem highCovered : HighCovered := by
  intro a e r f a0 a1 e0 e1 r0 r1 f0 f1
  rcases le_total a (530 / 1000) with h0 | h0
  · refine covH0 a e r f ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ r0 (by simp) <;>
      simp only [castS] <;> norm_num <;> linarith
  rcases le_total a (540 / 1000) with h1 | h1
  · refine covH1 a e r f ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ r0 (by simp) <;>
      simp only [castS] <;> norm_num <;> linarith
  rcases le_total a (550 / 1000) with h2 | h2
  · refine covH2 a e r f ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ r0 (by simp) <;>
      simp only [castS] <;> norm_num <;> linarith
  rcases le_total a (560 / 1000) with h3 | h3
  · refine covH3 a e r f ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ r0 (by simp) <;>
      simp only [castS] <;> norm_num <;> linarith
  rcases le_total a (570 / 1000) with h4 | h4
  · refine covH4 a e r f ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ r0 (by simp) <;>
      simp only [castS] <;> norm_num <;> linarith
  rcases le_total a (580 / 1000) with h5 | h5
  · refine covH5 a e r f ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ r0 (by simp) <;>
      simp only [castS] <;> norm_num <;> linarith
  rcases le_total a (590 / 1000) with h6 | h6
  · refine covH6 a e r f ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ r0 (by simp) <;>
      simp only [castS] <;> norm_num <;> linarith
  rcases le_total a (600 / 1000) with h7 | h7
  · refine covH7 a e r f ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ r0 (by simp) <;>
      simp only [castS] <;> norm_num <;> linarith
  rcases le_total a (610 / 1000) with h8 | h8
  · refine covH8 a e r f ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ r0 (by simp) <;>
      simp only [castS] <;> norm_num <;> linarith
  rcases le_total a (620 / 1000) with h9 | h9
  · refine covH9 a e r f ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ r0 (by simp) <;>
      simp only [castS] <;> norm_num <;> linarith
  rcases le_total a (630 / 1000) with h10 | h10
  · refine covH10 a e r f ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ r0 (by simp) <;>
      simp only [castS] <;> norm_num <;> linarith
  rcases le_total a (640 / 1000) with h11 | h11
  · refine covH11 a e r f ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ r0 (by simp) <;>
      simp only [castS] <;> norm_num <;> linarith
  rcases le_total a (645 / 1000) with h12 | h12
  · refine covH12 a e r f ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ r0 (by simp) <;>
      simp only [castS] <;> norm_num <;> linarith
  rcases le_total a (650 / 1000) with h13 | h13
  · refine covH13 a e r f ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ r0 (by simp) <;>
      simp only [castS] <;> norm_num <;> linarith
  · refine covH14 a e r f ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ r0 (by simp) <;>
      simp only [castS] <;> norm_num <;> linarith

theorem lowCovered : LowCovered := by
  intro a ζ r f a0 a1 e0 e1 r0 r1 f0 f1
  rcases le_total a (550 / 1000) with h0 | h0
  · refine covL0 a ζ r f ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ r0 <;>
      simp only [castS] <;> norm_num <;> linarith
  rcases le_total a (580 / 1000) with h1 | h1
  · refine covL1 a ζ r f ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ r0 <;>
      simp only [castS] <;> norm_num <;> linarith
  rcases le_total a (610 / 1000) with h2 | h2
  · refine covL2 a ζ r f ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ r0 <;>
      simp only [castS] <;> norm_num <;> linarith
  rcases le_total a (630 / 1000) with h3 | h3
  · refine covL3 a ζ r f ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ r0 <;>
      simp only [castS] <;> norm_num <;> linarith
  rcases le_total a (640 / 1000) with h4 | h4
  · refine covL4 a ζ r f ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ r0 <;>
      simp only [castS] <;> norm_num <;> linarith
  rcases le_total a (650 / 1000) with h5 | h5
  · refine covL5 a ζ r f ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ r0 <;>
      simp only [castS] <;> norm_num <;> linarith
  · refine covL6 a ζ r f ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ r0 <;>
      simp only [castS] <;> norm_num <;> linarith

end Turan5
