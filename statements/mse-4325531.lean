import Mathlib

/-!
# When a null set is countable

Source: https://math.stackexchange.com/questions/4325531

The question asks for a condition under which a Lebesgue-null subset
of the real line must be countable. A geometric condition is that the
set have at most countably many connected components. For null sets the
condition is also necessary. The measure-zero hypothesis already implies
Lebesgue measurability.
-/

namespace OMA.S_mse_4325531

open MeasureTheory

theorem main : ∀ A : Set ℝ, volume A = 0 →
    ((connectedComponentIn A '' A).Countable ↔ A.Countable) := by
  sorry

end OMA.S_mse_4325531
