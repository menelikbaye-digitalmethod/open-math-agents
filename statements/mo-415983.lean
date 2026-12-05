import Mathlib

/-!
# Vertices of a diagonal section of a hypercube

Source: https://mathoverflow.net/questions/415983

The question asks for an upper bound on the number of vertices of the section
of an n-dimensional hypercube by an m-dimensional affine flat containing its
diagonal. The bound here is 2 plus the binomial coefficient n choose m times
2^m minus 2, with the subtraction inside the product.

Formalization notes:
* The cube is the pointwise interval from the zero vector to the all-ones
  vector in real n-space. An arbitrary cube with a specified long diagonal
  can be put in this form by a similarity.
* A flat containing the diagonal contains the origin, so it is represented by
  a linear subspace. Its containment of the other endpoint is `1 ∈ V`.
* Vertices are extreme points of the section. Extended cardinality records
  the vertex count and rules out an infinite set of vertices.
-/

namespace OMA.S_mo_415983

theorem main : ∀ (n m : ℕ) (V : Submodule ℝ (Fin n → ℝ)),
    Module.finrank ℝ V = m → (1 : Fin n → ℝ) ∈ V →
    (Set.extremePoints ℝ (Set.Icc (0 : Fin n → ℝ) 1 ∩ (V : Set (Fin n → ℝ)))).encard ≤
      ((2 + n.choose m * (2 ^ m - 2) : ℕ) : ℕ∞) := by
  sorry

end OMA.S_mo_415983
