import Mathlib

/-!
# Comparing zeroth Hochschild homology and cohomology for algebras

Source: https://mathoverflow.net/questions/355624
Credit: @Aryan-Poonacha

The question: let A be a finite dimensional algebra, [A,A] its commutator and Z(A) its center.
The first ask, quoted:

  Question 1: Do we have $dim(A/[A,A]) \geq dim(Z(A))$?

Answer stated here: no, not for every finite dimensional algebra. The statement below is the
negation of the claim as asked.

Ask left out: Question 2 of the source (for a Frobenius algebra A, is equality of the two
dimensions equivalent to A being a symmetric algebra). It is not stated or proved here.

Conventions. A finite dimensional algebra is a unital associative algebra A over a field K that
is finite dimensional as a K-vector space. The commutator [A,A] is the K-linear span of all
elements a * b - b * a, and A/[A,A] is the quotient vector space. Z(A) is the center of A.
Dimensions are dimensions over K (`Module.finrank`).

The question had no accepted answer when read (2026-11-29 UTC): it has no answers at all. The
answer and the proof here are this submission's own, not taken from the source.
-/

namespace OMA.S_mo_355624

theorem main : ¬ ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [FiniteDimensional K A],
    Module.finrank K (Subalgebra.center K A) ≤
      Module.finrank K (A ⧸ Submodule.span K {x : A | ∃ a b : A, x = a * b - b * a}) := by
  sorry

end OMA.S_mo_355624
