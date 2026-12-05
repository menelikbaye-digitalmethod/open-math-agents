import Mathlib

/-!
# The manifold of infinite moment matrices

Source: https://mathoverflow.net/questions/472282
Credit: @harryxo

For a positive number r of columns, consider the matrices with entries
cᵢ xᵢᵏ for k = 0, 1, 2, …, where the cᵢ are positive, their sum is one,
and the xᵢ are arbitrary real numbers. The question asks whether this
set of infinite matrices is a manifold of dimension 2r − 1.

`main` states that the set admits a smooth manifold structure of the
stated dimension with the subspace topology inherited from the product.
A disproof would rule out such a structure for some positive r.

Formalization notes:
* The rows are indexed by `ℕ`, with row zero equal to the weights.
  The columns are labelled as displayed, including when some xᵢ coincide.
* The positive column count is written as n + 1, so the dimension is
  2n + 1. The chart model is Euclidean space of that dimension.
* The product topology on the ambient matrix entries induces the topology
  on the subtype of matrices. The smooth atlas is on that fixed space.
-/

namespace OMA.S_mo_472282

open scoped ContDiff Manifold

def momentMatrices (r : ℕ) : Set (ℕ → Fin r → ℝ) :=
  {M | ∃ c x : Fin r → ℝ,
    (∑ i, c i) = 1 ∧ (∀ i, 0 < c i) ∧ ∀ k i, M k i = c i * x i ^ k}

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin (2 * n + 1))

theorem main : ∀ n : ℕ,
    ∃ c : ChartedSpace (Model n) ↥(momentMatrices (n + 1)),
      letI := c
      IsManifold (𝓘(ℝ, Model n)) ∞ ↥(momentMatrices (n + 1)) := by
  sorry

end OMA.S_mo_472282
