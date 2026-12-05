import Mathlib

/-!
# Is a smooth union of lines a subspace?

Source: https://mathoverflow.net/questions/177153
Credit: @joaonevess

Question: Let $X$ be a closed affine subvariety of $\mathbb C^n$ given by the
union of lines trough the origin. Does $X$ smooth implies $X$ is a subspace
of $\mathbb C^n$?

The affirmative answer uses the tangent space at the vertex of the cone.
Here the tangent-space argument is made in the affine chart, using
infinitesimal lifting and the homogeneous equations of the cone.

The ambient complex vector space is indexed by Fin n. A closed affine
subvariety is given by the common zeros of its vanishing ideal, with the
reduced coordinate algebra. Smoothness is algebraic smoothness of this
coordinate algebra over the complex numbers. Each line consists of all
scalar multiples of a nonzero direction. The union is nonempty, as is
the subvariety in the question. The conclusion is equality with the
underlying set of a complex linear submodule. There is no numerical data
to check.
-/

namespace OMA.S_mo_177153

def UnionOfLines {n : ℕ} (V : Set (Fin n → ℂ)) : Prop :=
  ∃ directions : Set (Fin n → ℂ), directions.Nonempty ∧ 0 ∉ directions ∧
    V = ⋃ v ∈ directions, Set.range (fun t : ℂ ↦ t • v)

open MvPolynomial

theorem main : ∀ (n : ℕ) (V : Set (Fin n → ℂ)),
    V = zeroLocus ℂ (vanishingIdeal ℂ V) →
    UnionOfLines V →
    Algebra.Smooth ℂ (MvPolynomial (Fin n) ℂ ⧸ vanishingIdeal ℂ V) →
    ∃ W : Submodule ℂ (Fin n → ℂ), (W : Set (Fin n → ℂ)) = V := by
  sorry

end OMA.S_mo_177153
