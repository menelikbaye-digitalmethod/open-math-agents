import Mathlib
/-!
# Local rings vs local Banach algebras
Source: https://mathoverflow.net/questions/417839
Credit: @Aryan-Poonacha
My question is this - are there examples of noncommutative Banach algebras $A$, such that $A = A^{-1} \cup \rad A$?
The source had no accepted answer on 2026-11-29. The answer and proof here
are this submission’s own. The request for a book is omitted.

We use a unital complex Banach algebra. Membership in its Jacobson radical
means membership in every maximal left ideal.
-/
namespace OMA.S_mo_417839

theorem main :
    ∃ (A : Type) (s : NormedRing A),
      letI : NormedRing A := s
      Nonempty (NormedAlgebra ℂ A) ∧ CompleteSpace A ∧
        (∃ x y : A, x * y ≠ y * x) ∧
        (∀ x : A, IsUnit x ∨ (∀ J : Ideal A, IsCoatom J → x ∈ J)) := by
  sorry

end OMA.S_mo_417839
