import Mathlib

/-! Source: https://mathoverflow.net/questions/503383 -/

namespace OMA.S_mo_503383

/-- For the exponential commutator curve, the actual second derivative
is twice the bracket. The quadratic Taylor coefficient is the bracket. -/
theorem main :
    ∀ (A : Type) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (X Y : A),
      iteratedDeriv 2 (fun t : ℝ => NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) *
        NormedSpace.exp ((-t) • X) * NormedSpace.exp ((-t) • Y)) 0 =
        (2 : ℝ) • (X * Y - Y * X) := by sorry

end OMA.S_mo_503383
