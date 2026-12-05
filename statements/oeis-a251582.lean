import Mathlib

/-!
# The consecutive-coefficient ratio for OEIS A251582

Source: OEIS A251582, https://oeis.org/A251582.
The sequence has constant term 1 and generating series satisfying
`A(x) = A(2*x^2+x^3)/(1-x)`.
-/

namespace OMA.S_oeis_a251582

open Filter PowerSeries
open scoped Topology

theorem main :
    ∀ A : PowerSeries ℝ, constantCoeff A = 1 →
      (1-X)*A = A.subst (monomial 2 (2:ℝ) + monomial 3 (1:ℝ)) →
      Tendsto (fun n : ℕ => coeff (n+1) A / coeff n A) atTop (𝓝 (Real.sqrt 2+1)) := by
  sorry

end OMA.S_oeis_a251582
