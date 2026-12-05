import Mathlib

/-!
The exponential growth rate of the permanent of the minimum matrix, divided by the square of the factorial.

Source: https://oeis.org/A204262 (CC BY-SA 4.0).
-/

namespace OMA.S_oeis_a204262

open Filter Topology
open scoped Classical

def permMin (n : ℕ) : ℕ :=
  ∑ p : Equiv.Perm (Fin n), ∏ i : Fin n, min (i.val+1) ((p i).val+1)

theorem main : Tendsto (fun n : ℕ => Real.rpow
    ((permMin n : ℝ) / (n.factorial : ℝ)^2) (1/(n:ℝ)))
    atTop (𝓝 (2/Real.pi)) := by sorry

end OMA.S_oeis_a204262
