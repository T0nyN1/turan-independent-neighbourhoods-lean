import Three.Dens
import Three.Conv
import Three.Cert
import Three.Sizes

/-! # Theorems 1.1, 1.2 and 2.1 of paper II -/

namespace Three

/-- Theorem 2.1. -/
theorem weighted : Weighted := Conv.weighted_of density tight strict

/-- Theorem 1.1. -/
theorem convexBound : ConvexBound := Conv.convexBound_of weighted

/-- Theorem 1.2. -/
theorem fixedCodegree : FixedCodegree := Conv.fixedCodegree_of weighted

/-- The bound of Theorem 1.1 is asymptotically best possible. -/
theorem sharp : Sharp := Conv.sharp

end Three
