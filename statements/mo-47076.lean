import Mathlib

/-!
# Phase minimization for two self-adjoint elements of a C*-algebra

Source: https://mathoverflow.net/questions/47076
Posed by Matthew Daws. Formalization by @cyanseek.

A contraction has C*-norm at most one. The real parameter chosen for a
real phase may differ from the parameter for the original complex phase.
Products are written without a unit, so nonunital C*-algebras are included.
-/

namespace OMA.S_mo_47076

noncomputable def expression {A : Type*} [NonUnitalCStarAlgebra A]
    (a b : A) (t : ℝ) (w : ℂ) : A :=
  (Real.cosh t : ℂ) • (a*a+b*b) +
    (Real.sinh t : ℂ) • (w • (a*b) + (star w) • (b*a))

theorem main : ∀ (A : Type) [NonUnitalCStarAlgebra A] (a b : A),
    IsSelfAdjoint a → IsSelfAdjoint b →
    (∃ (t : ℝ) (w : ℂ), ‖w‖ = 1 ∧ ‖expression a b t w‖ ≤ 1) →
    ∃ (t : ℝ) (w : ℂ), (w=1 ∨ w= -1) ∧ ‖expression a b t w‖ ≤ 1 := by
  sorry

end OMA.S_mo_47076

