import Mathlib

/-!
# Expressing the coordinate mean-square errors of a linear transformation

Source: https://mathoverflow.net/questions/156684
Credit: SoCal93

For a complex random vector x and a square matrix G, the source asks how to
write the equal-coordinate mean-square error constraint for ε = (I − G)x
in terms of G. The coordinate mean-square errors are the squared Euclidean
norms of the rows of I − G.

Formalization notes:
* The expectation is a probability-space integral and the vector is indexed
  by Fin n. Its coordinates are independent and identically distributed,
  as in the question.
* The source writes E[xᴴx] = I. For a column vector x the identity-sized
  second-moment matrix is E[xxᴴ], as the answer points out. Integrability
  makes its entrywise moments well-defined.
* The theorem gives the mean-square error at every coordinate. Consequently
  the uniform error constraint is exactly equality of the squared row norms.
  The matrix A in the objective does not enter this constraint.
-/

open scoped BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_156684

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ) (x : Ω → Fin n → ℂ) (G : Matrix (Fin n) (Fin n) ℂ),
      iIndepFun (fun (j : Fin n) ω => x ω j) μ →
      (∀ j k, IdentDistrib (fun ω => x ω j) (fun ω => x ω k) μ μ) →
      (∀ j k, Integrable (fun ω => x ω j * conj (x ω k)) μ) →
      (∀ j k, (∫ ω, x ω j * conj (x ω k) ∂μ) = if j = k then 1 else 0) →
      ∀ i, (∫ ω, ‖((1 - G).mulVec (x ω)) i‖ ^ 2 ∂μ) =
        ∑ j, ‖(1 - G) i j‖ ^ 2 := by
  sorry

end OMA.S_mo_156684
