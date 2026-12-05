import Mathlib

/-!
# What are the possible finite non-solvable quotients of one relator groups?

Source: https://mathoverflow.net/questions/173518
Credit: @stoyanov-x

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_173518

/-- The group has a finite quotient which is not solvable.  A quotient is
represented by a surjective group homomorphism to a finite group. -/
def HasFiniteNonsolvableQuotient (G : Type*) [Group G] : Prop :=
  ∃ (Q : Type*) (_ : Group Q) (_ : Finite Q),
    ¬ Group.IsSolvable Q ∧ ∃ f : G →* Q, Function.Surjective f

/-- Every sufficiently large alternating group is a quotient of the group. -/
def HasAllLargeAlternatingQuotients (G : Type*) [Group G] : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ f : G →* alternatingGroup (Fin n), Function.Surjective f

theorem main :
    ∃ (n : ℕ) (r : FreeGroup (Fin n)),
      HasFiniteNonsolvableQuotient
          (PresentedGroup ({r} : Set (FreeGroup (Fin n)))) ∧
        ¬ HasAllLargeAlternatingQuotients
          (PresentedGroup ({r} : Set (FreeGroup (Fin n)))) := by
  sorry

end OMA.S_mo_173518

