import Mathlib

namespace OMA.S_arxiv_2305_12869

universe u v

/-- The F-manifold identity (20) for a commutative associative product `·` and a bracket `[·,·]`:
`[a₁a₂, a₃a₄] = [a₁a₂, a₃]a₄ + [a₁a₂, a₄]a₃ + a₁[a₂, a₃a₄] + a₂[a₁, a₃a₄]
  - (a₁a₃)[a₂, a₄] - (a₂a₃)[a₁, a₄] - (a₂a₄)[a₁, a₃] - (a₁a₄)[a₂, a₃]`. -/
def FManifoldIdentity {A : Type v} [NonUnitalCommRing A] (br : A → A → A) : Prop :=
  ∀ a1 a2 a3 a4 : A,
    br (a1 * a2) (a3 * a4) =
      br (a1 * a2) a3 * a4 + br (a1 * a2) a4 * a3 + a1 * br a2 (a3 * a4) + a2 * br a1 (a3 * a4)
        - (a1 * a3) * br a2 a4 - (a2 * a3) * br a1 a4 - (a2 * a4) * br a1 a3
        - (a1 * a4) * br a2 a3

/-- Theorem 3.2 of Sartayev, *Some generalizations of the variety of transposed Poisson algebras*
(arXiv:2305.12869): every transposed Poisson algebra is an F-manifold algebra.

A transposed Poisson algebra over a field `K` of characteristic `0` (the paper's standing
assumption) is a `K`-vector space `A` with a commutative associative (not necessarily unital)
`K`-bilinear product `·` and a Lie bracket `[·,·]` (bilinear, alternating, Jacobi) satisfying
`2 z · [x, y] = [z · x, y] + [x, z · y]`. The conclusion is the F-manifold identity (20). -/
theorem main :
    ∀ (K : Type u) (A : Type v) [Field K] [CharZero K] [NonUnitalCommRing A] [Module K A]
      [IsScalarTower K A A] [SMulCommClass K A A] (br : A →ₗ[K] A →ₗ[K] A),
      (∀ x, br x x = 0) →
      (∀ x y z, br x (br y z) + br y (br z x) + br z (br x y) = 0) →
      (∀ x y z, 2 • (z * br x y) = br (z * x) y + br x (z * y)) →
      FManifoldIdentity (fun x y => br x y) := by
  sorry

end OMA.S_arxiv_2305_12869
