import Mathlib

/-!
# Equivalence of the RKHS and L² norms

Source: https://mathoverflow.net/questions/424934
Credit: @harryxo

The first question asks when the RKHS norm is bounded by a constant times
the L² norm, assuming the kernel integral operator is compact. Under this
assumption the bound holds exactly when the RKHS is finite-dimensional.

Formalization notes
* The real scalar-valued RKHS is given by Mathlib's `RKHS` class. Its kernel
  is `RKHS.kernel`, evaluated at `1 : ℝ` to get the scalar kernel.
* `J` is the continuous inclusion into L² of the probability measure `P`.
  The a.e. equality identifies it with the same functions, injectivity
  models the inclusion in the question, and continuity is the forward
  norm bound used in the question.
* The compact operator `T` has the domain and codomain in the source's
  defining display, from L² into the RKHS. It satisfies the stated
  integral formula pointwise. As a map between these two Hilbert spaces it
  is the adjoint of `J`; its composition with `J` on either side is
  self-adjoint on the corresponding space.
-/

open MeasureTheory

namespace OMA.S_mo_424934

universe u v

theorem main : ∀ {X : Type u} {H : Type v}
    [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (P : Measure X) [IsProbabilityMeasure P]
    (J : H →L[ℝ] Lp ℝ 2 P)
    (_ : ∀ f : H, (J f : X → ℝ) =ᵐ[P] (f : X → ℝ))
    (_ : Function.Injective J)
    (T : Lp ℝ 2 P →L[ℝ] H)
    (_ : ∀ (f : Lp ℝ 2 P) (x : X),
      (T f) x = ∫ y, RKHS.kernel H x y (1 : ℝ) * f y ∂P)
    (_ : IsCompactOperator (T : Lp ℝ 2 P → H)),
    (∃ C : ℝ, 0 < C ∧ ∀ f : H, ‖f‖ ≤ C * ‖J f‖) ↔ FiniteDimensional ℝ H := by
  sorry

end OMA.S_mo_424934
