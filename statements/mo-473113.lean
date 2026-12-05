import Mathlib

/-!
# MathOverflow 473113: Differentiability along hyperplanes for rational functions

Source: https://mathoverflow.net/questions/473113
Credit: @YevhenDiachenko0

The question: let `f : ℝ³ → ℝ` be a continuous function that is rational (there are polynomials
`p, q` of three real variables with `f(x) = p(x) / q(x)`) and differentiable along all planes
through `0`, i.e. for every linear map `φ : ℝ² → ℝ³` the composition `f ∘ φ` is (totally)
differentiable at `0 ∈ ℝ²`. Is `f` necessarily (totally) differentiable at `0`?

Conventions: `ℝ³` and `ℝ²` are `Fin 3 → ℝ` and `Fin 2 → ℝ`; total differentiability is Mathlib's
`DifferentiableAt ℝ` (Fréchet differentiability; it does not depend on the choice of norm in
finite dimension). `f = p / q` is read as in the question's comments (the asker's example is
`x y² / (x² + y²)`, whose denominator vanishes at `0`): `q` is not the zero polynomial and
`f x = p(x) / q(x)` at every point where `q(x) ≠ 0`; on the zero set of `q` the value of `f` is
pinned down by the continuity hypothesis. `φ` ranges over all linear maps, including singular ones.
-/

namespace OMA.S_mo_473113

theorem main :
    ∀ f : (Fin 3 → ℝ) → ℝ, Continuous f →
      (∃ p q : MvPolynomial (Fin 3) ℝ, q ≠ 0 ∧
        ∀ x : Fin 3 → ℝ, MvPolynomial.eval x q ≠ 0 →
          f x = MvPolynomial.eval x p / MvPolynomial.eval x q) →
      (∀ φ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ), DifferentiableAt ℝ (f ∘ φ) 0) →
      DifferentiableAt ℝ f 0 := by
  sorry

end OMA.S_mo_473113
