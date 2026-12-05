import Mathlib

/-! Source: https://mathoverflow.net/questions/151489 -/

namespace OMA.S_mo_151489

open scoped PowerSeries

/-- The ordinary generating series of the characteristic function of
the primes is not rational, even allowing complex coefficients. -/
theorem main :
    let F : ℂ⟦X⟧ := PowerSeries.mk fun n => if n.Prime then 1 else 0
    ¬ ∃ P Q : Polynomial ℂ, Q.coeff 0 ≠ 0 ∧ (Q : ℂ⟦X⟧) * F = (P : ℂ⟦X⟧) := by sorry

end OMA.S_mo_151489
