import Mathlib

/-! Source: https://mathoverflow.net/questions/489414
Formalization credit: @brownjasonlee.
We use the tangent cut locus given in the question (Sakai, pp. 145–146):
the skew-Hermitian matrices whose largest absolute eigenangle is π. For
a skew-Hermitian matrix this is exactly its operator norm. Its exponential
image is the cut locus at the identity. The chordal operator-norm metric
and the smooth Riemannian metric are locally bi-Lipschitz on U(n).
The positive matrix size is indexed as n+1. -/
namespace OMA.S_mo_489414
open Metric Set MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal
noncomputable section
abbrev Mat (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ
abbrev Tangent (n : ℕ) := ↥(skewAdjoint.submodule ℝ (Mat n))
def cut (n : ℕ) : Set (Mat n) :=
  (fun X : Tangent n => NormedSpace.exp (X : Mat n)) '' sphere 0 Real.pi
theorem main : ∀ n : ℕ, dimH (cut n) = (((n+1)^2 - 1 : ℕ) : ℝ≥0∞) := by sorry
end
end OMA.S_mo_489414
