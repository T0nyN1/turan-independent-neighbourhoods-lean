import Turan5.Uniform.Count
import Turan5.Uniform.Odd
import Turan5.Uniform.Stationary

/-!
# Uniform weights, stationary weights, and the sanity checks of the definitions
-/

namespace Turan5

/-- (3.1): the weighted bound implies the density bound. -/
theorem stepUniform : StepUniform := stepUniform'

/-- Lemma 3.2 for `p = 1`. -/
theorem stepStationary : StepStationary := stepStationary'

/-- The number of edges of an odd `5`-graph. -/
theorem cardOdd : CardOdd := fun n A => by
  simpa using card_odd A

/-- Odd `5`-graphs have independent neighbourhoods. -/
theorem indepOdd : IndepOdd := fun _ A => odd_indepNbhds A

end Turan5
