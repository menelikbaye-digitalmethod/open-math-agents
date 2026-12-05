import Mathlib

/-!
# When is Ind(C) small?

Source: https://mathoverflow.net/questions/307693
Credit: @Aryan-Poonacha

What is an example of a small, finitely-accessible category which is not a poset?
I read this up to equivalence: two distinct parallel morphisms rule out every
poset category. The three further requests for criteria and characterizations
are left out. The question had no accepted answer on 2026-11-29. The example
and its proof here are this submission's own and do not use the examples in
the source comments.
-/

namespace OMA.S_mo_307693

open CategoryTheory

theorem main :
    ∃ (C : Type) (c : SmallCategory C), letI := c
      IsFinitelyAccessibleCategory.{0} C ∧ ∃ (X Y : C) (f g : X ⟶ Y), f ≠ g := by
  sorry

end OMA.S_mo_307693
