import Mathlib

/-!
# MathOverflow 366559: Sum of an operator with disconnected spectrum and a compact operator is strongly reducible

Source: https://mathoverflow.net/questions/366559
Credit: @YevhenDiachenko0

Let `H` be a complex, infinite-dimensional, separable Hilbert space and `T` a bounded operator on `H`
with disconnected spectrum. The post quotes Jiang-Sun-Wang: `T + K` is strongly reducible for every
compact operator `K`, and asks how to prove that the sum is never strongly irreducible, whichever
`K` compact. `main` is that claim, stated literally (no bound on the norm of `K`).

Conventions: disconnected spectrum is `¬ IsConnected (spectrum ℂ T)` (the spectrum is never empty
here). Compact means `IsCompactOperator`. An operator `A` is strongly irreducible when no idempotent
`P` of the algebra of bounded operators other than `0` and `1` commutes with `A` (the standard
definition); strongly reducible is the negation, so the conclusion asks for a bounded idempotent
`P ≠ 0, 1` commuting with `T + K`.
-/

namespace OMA.S_mo_366559

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H, ¬ IsConnected (spectrum ℂ T) →
    ∀ K : H →L[ℂ] H, IsCompactOperator K →
    ∃ P : H →L[ℂ] H, P * P = P ∧ P ≠ 0 ∧ P ≠ 1 ∧ P * (T + K) = (T + K) * P := by
  sorry

end OMA.S_mo_366559
