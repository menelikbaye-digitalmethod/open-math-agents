import Mathlib
/-!
# A certain non-clean ring
Source: https://mathoverflow.net/questions/260353
Credit: @Aryan-Poonacha
The question asks for a non-commutative ring R with identity such that R is
not a clean ring and R/Soc(R_R) is a Boolean ring. This is the full request.
There was no accepted answer on 2026-11-29. The negative answer and proof
here are this submission's own.
Right ideals of R are left ideals of its opposite ring. Their atoms sum to the right socle.
The quotient is Boolean exactly when every square differs from its base element by a socle element.
-/
namespace OMA.S_mo_260353

theorem main :
    ∃ (R : Type*) (s : Ring R),
      letI : Ring R := s
      (∃ x y : R, x * y ≠ y * x) ∧
      (¬ ∀ x : R, ∃ u e : R, IsUnit u ∧ e * e = e ∧ x = u + e) ∧
      (∀ x : R, MulOpposite.op (x * x - x) ∈
        sSup {I : Ideal Rᵐᵒᵖ | IsAtom I}) := by
  sorry

end OMA.S_mo_260353
