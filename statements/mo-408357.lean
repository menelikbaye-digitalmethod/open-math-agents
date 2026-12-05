import Mathlib

/-!
# Join of two projections as a sum of orthogonal projections

Source: https://mathoverflow.net/questions/408357
Credit: @Aryan-Poonacha

The question: for two orthogonal projections `P, Q ∈ B(H)` on a Hilbert space `H`, let `P ∨ Q` be
the projection onto the closed linear span of the union of the ranges of `P` and `Q`, and for an
operator `A ∈ B(H)` let `[A]` be the projection onto the closed linear span of the range of `A`
(its range projection). Do we have `P ∨ Q = P + [P^⊥ Q]`, where `P^⊥ = I - P`?

Reading: `H` is a complex Hilbert space, an orthogonal projection is a self-adjoint idempotent
(`IsStarProjection`), and `main` states the positive answer for all such `P` and `Q`. The follow-up
in the source (another additive formula if this one fails) is asked only in the negative case.
-/

namespace OMA.S_mo_408357

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `[A]`: the orthogonal projection onto the closure of the range of `A`. -/
noncomputable def rangeProj (A : H →L[ℂ] H) : H →L[ℂ] H :=
  (A.range).topologicalClosure.starProjection

/-- `P ∨ Q`: the orthogonal projection onto the closed linear span of the ranges of `P` and `Q`. -/
noncomputable def join (P Q : H →L[ℂ] H) : H →L[ℂ] H :=
  (P.range ⊔ Q.range).topologicalClosure.starProjection

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (P Q : H →L[ℂ] H), IsStarProjection P → IsStarProjection Q →
      join P Q = P + rangeProj ((1 - P) * Q) := by
  sorry

end OMA.S_mo_408357
