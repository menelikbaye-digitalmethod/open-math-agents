import Mathlib

/-!
# Transposed Poisson brackets on a unital commutative algebra are given by derivations

Source: https://arxiv.org/abs/2610.22629
Credit: @JeremyDevs

The abstract (Gianmarco La Rosa) studies the transposed Leibniz rule
`2z·[x,y] = [z·x,y] + [x,z·y]` and states: "In even degree, over a unital base, such brackets
are in bijection with homogeneous derivations".

This file formalizes that claim in degree zero for an ordinary (trivially graded) unital
commutative algebra `A` over a field `K` of characteristic different from `2`: a `K`-bilinear
map `[·,·]` on `A` is a transposed Poisson bracket (alternating, Jacobi identity, transposed
Leibniz rule) if and only if there is a unique `K`-derivation `D` of `A` with
`[x,y] = x·D(y) - y·D(x)` for all `x, y`. The unique existence expresses the bijection between
derivations and transposed Poisson brackets.

Not formalized: the graded case with a bracket of arbitrary (even or odd) degree, the statements
about exterior algebras of vector bundles, Lie-Rinehart algebras, and transposed F-algebroids.

Conventions:
* `[·,·]` is a `K`-bilinear map `A →ₗ[K] A →ₗ[K] A`; alternating means `[x,x] = 0`.
* The Jacobi identity is written cyclically: `[x,[y,z]] + [y,[z,x]] + [z,[x,y]] = 0`.
* The transposed Leibniz rule is `2 * (z * [x,y]) = [z * x, y] + [x, z * y]`.
-/

namespace OMA.S_arxiv_2610_22629

/-- A transposed Poisson bracket on the commutative algebra `A`: a Lie bracket (alternating
bilinear map satisfying the Jacobi identity) that satisfies the transposed Leibniz rule. -/
def IsTransposedPoisson {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (br : A →ₗ[K] A →ₗ[K] A) : Prop :=
  (∀ x : A, br x x = 0) ∧
  (∀ x y z : A, br x (br y z) + br y (br z x) + br z (br x y) = 0) ∧
  (∀ x y z : A, 2 * (z * br x y) = br (z * x) y + br x (z * y))

/-- Over a field of characteristic not `2`, transposed Poisson brackets on a unital commutative
algebra are exactly the brackets `x·D(y) - y·D(x)` for a unique derivation `D`. -/
theorem main : ∀ (K A : Type) [Field K] [CommRing A] [Algebra K A], (2 : K) ≠ 0 →
    ∀ br : A →ₗ[K] A →ₗ[K] A,
      IsTransposedPoisson br ↔
        ∃! D : Derivation K A A, ∀ x y : A, br x y = x * D y - y * D x := by
  sorry

end OMA.S_arxiv_2610_22629
