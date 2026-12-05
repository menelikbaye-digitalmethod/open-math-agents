import Mathlib

/-!
# The operator associated to the Hessian in the Dirichlet inner product

Source: https://mathoverflow.net/questions/326694
Credit: @NicholasWierenga

The question asks how an integral second derivative becomes an operator
on the energy space. Model that space by a real Hilbert space E with
the Dirichlet inner product. Its Riesz map into the continuous dual is
the weak negative Dirichlet Laplacian under this inner product. The
symmetric bounded form B represents the potential contribution.

The theorem assumes the derivative of the first derivative at u, which
is the integral formula given in the question. It identifies the
derivative of the Riesz gradient, its action in the energy pairing, and
its self-adjointness on E. When the potential form is represented by a
bounded operator M after a continuous inclusion J into a second Hilbert
space, the same term becomes J* M J. This concerns the operator on the
energy space and uses the weak inverse into E.

For the weak Dirichlet formulation, see John K. Hunter,
Notes on Partial Differential Equations, Chapter 4:
https://math.ucdavis.edu/~hunter/pdes/pde_notes.pdf
-/

namespace OMA.S_mo_326694

open InnerProductSpace Module

universe u v

/-- The Riesz map for the energy inner product. -/
noncomputable def energyRiesz (E : Type u) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] : E ≃L[ℝ] StrongDual ℝ E :=
  (toDual ℝ E).toContinuousLinearEquiv

/-- Represent the first derivative by a vector in the energy inner product. -/
noncomputable def energyGradient {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x : E) : E :=
  (energyRiesz E).symm (fderiv ℝ f x)

theorem main :
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (f : E → ℝ) (u : E) (B : E →L[ℝ] StrongDual ℝ E),
      (∀ x y, B x y = B y x) →
      HasFDerivAt (fun x => fderiv ℝ f x) ((energyRiesz E).toContinuousLinearMap + B) u →
      let A := ContinuousLinearMap.id ℝ E + (energyRiesz E).symm.toContinuousLinearMap.comp B
      HasFDerivAt (energyGradient f) A u ∧ IsSelfAdjoint A ∧
      (∀ x y, inner ℝ (A x) y = inner ℝ x y + B x y) ∧
      (∀ (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
        (J : E →L[ℝ] F) (M : F →L[ℝ] F),
        (∀ x y, B x y = inner ℝ (M (J x)) (J y)) →
        A = ContinuousLinearMap.id ℝ E + J.adjoint.comp (M.comp J)) := by
  sorry

end OMA.S_mo_326694
