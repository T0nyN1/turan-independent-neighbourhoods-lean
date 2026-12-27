import Turan5.Density
import Turan5.LargeNear
import Turan5.Exact
import Turan5.Local
import Turan5.Full

/-! # The theorems of the paper -/

namespace Turan5

/-- Theorem 1.1, second part. -/
theorem densityLimit : DensityLimit := densityLimit_of densityBound

theorem nearStability : NearStability := nearStability_of stepSmall stepMiddle nearLarge

/-- Theorem 4.1. -/
theorem stability : Stability := stability_of weightedBound nearStability

/-- Theorem 4.2. -/
theorem linearStability : LinearStability := linearStability_of densityBound stability localComparison

/-- Theorem 1.2, upper bound and uniqueness. -/
theorem exactMaximum : ExactMaximum := exactMaximum_of linearStability

/-- Theorem 1.2. -/
theorem exactMaximumFull : ExactMaximumFull := exactMaximumFull_of exactMaximum cardOdd indepOdd

end Turan5
