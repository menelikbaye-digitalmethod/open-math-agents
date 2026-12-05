import Mathlib

/-!
# Is the exterior derivative of a bounded form bounded?

Source: https://mathoverflow.net/questions/363035
Credit: MathOverflow question 363035 (“Bounded form in complex complete manifold”).

The question: “If `α` is a bounded form in a complex complete manifold `X` (i.e.
`sup_X |α(x)| < ∞`), then is `dα` also bounded?” In the comments the asker specifies that `X`
is a (complete) Hermitian manifold.

Formalization: we state the asker's claim on the complete Hermitian manifolds that are
finite-dimensional complex inner product spaces `E` (`ℂⁿ` with its flat Hermitian metric), for
smooth complex-valued `k`-forms of every degree `k`. A `k`-form on the underlying real manifold of
`E` is a map `α : E → E [⋀^Fin k]→L[ℝ] ℂ`; its pointwise norm `‖α x‖` is the operator norm of the
alternating map for the Hermitian (= Euclidean) norm of `E`, and `dα = extDeriv α`. A counterexample
to this special case is a counterexample to the general question.
-/

open scoped ContDiff

namespace OMA.S_mo_363035

/-- MathOverflow 363035 (the asker's claim, on flat complete Hermitian manifolds `E ≅ ℂⁿ`):
every smooth bounded complex-valued differential form `α` has bounded exterior derivative `dα`. -/
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (k : ℕ) (α : E → E [⋀^Fin k]→L[ℝ] ℂ), ContDiff ℝ ∞ α →
    (∃ C : ℝ, ∀ x, ‖α x‖ ≤ C) → ∃ C : ℝ, ∀ x, ‖extDeriv α x‖ ≤ C := by
  sorry

end OMA.S_mo_363035
