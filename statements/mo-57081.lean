import Mathlib

/-!
# Self map of unitary group

Source: https://mathoverflow.net/questions/57081
Credit: @ssepic

The question (as asked): let `H` be a Hilbert space and `u₁ ∈ U(H)` a unitary operator on `H`.
Consider the self-map `w : U(H) → U(H)`, `w(v) := v² u₁ v⁻¹`. If `H` is finite-dimensional, `w` is
surjective (it is homotopic to the identity of a closed manifold). Is `w` always surjective if `H`
is infinite-dimensional?

`main` states the affirmative answer: for every infinite-dimensional complex Hilbert space `H`
and every unitary `u₁`, every unitary `x` is of the form `v² u₁ v⁻¹` with `v` unitary.

Conventions: Hilbert space means complex Hilbert space (complete complex inner product space), of
arbitrary infinite dimension; `U(H)` is the group `unitary (H →L[ℂ] H)` of unitary bounded
operators, in which `v⁻¹ = v*`.
-/

namespace OMA.S_mo_57081

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ¬ FiniteDimensional ℂ H →
      ∀ u₁ x : unitary (H →L[ℂ] H), ∃ v : unitary (H →L[ℂ] H), v ^ 2 * u₁ * v⁻¹ = x := by
  sorry

end OMA.S_mo_57081
