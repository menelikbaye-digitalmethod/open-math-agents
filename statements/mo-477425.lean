import Mathlib

/-!
# Wedderburn-Malcev principal theorem for graded-finite algebras

Source: https://mathoverflow.net/questions/477425 (Alvaro Martinez, 2024-08-22; CC BY-SA).
Credit: @Toolbloxindex

Let $k$ be an arbitrary field and $A$ a graded-finite $\mathbb{Z}$-graded $k$-algebra
with graded Jacobson radical $J$. Does $A$ have a subalgebra $S$ such that $A = S\oplus J$?

Conventions: The field has typeclass `Field`, and the associative unital algebra uses
`Ring` and `Algebra`, allowing noncommutative multiplication. The grading is a family
of `k`-submodules indexed by all of `ℤ`, with Mathlib's `GradedAlgebra` giving the
direct sum and its compatibility with multiplication and the unit. Graded-finite means
`FiniteDimensional` over `k` for every component. The graded Jacobson radical is the
intersection of maximal proper homogeneous left ideals, using `Ideal.IsHomogeneous`.
The complement is a unital `Subalgebra` with no grading requirement. The direct sum
is `IsCompl` in the lattice of `k`-submodules, after restricting scalars on the radical.

Not stated here: The introductory finite-dimensional and Curtis assertions, the polynomial
example, and the optional bounded-below variant in the edit.
-/

namespace OMA.S_mo_477425

/-- The graded Jacobson radical, the intersection of maximal proper homogeneous left ideals. -/
def gradedJacobsonRadical {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (grading : ℤ → Submodule k A) [GradedAlgebra grading] : Ideal A :=
  sInf {I : Ideal A | Ideal.IsHomogeneous grading I ∧ I ≠ ⊤ ∧
    (∀ L : Ideal A, (Ideal.IsHomogeneous grading L → (I < L → L = ⊤)))}

theorem main :
    ∀ (k : Type*) [Field k] (A : Type*) [Ring A] [Algebra k A]
      (grading : ℤ → Submodule k A) [GradedAlgebra grading],
      ((∀ i : ℤ, FiniteDimensional k (grading i)) →
        ∃ S : Subalgebra k A,
          IsCompl S.toSubmodule
            ((gradedJacobsonRadical grading : Submodule A A).restrictScalars k)) := by
  sorry

end OMA.S_mo_477425
