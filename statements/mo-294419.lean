import Mathlib

/-!
# A question related to reflexive rings

Source: https://mathoverflow.net/questions/294419
Credit: @faddat

The question: Let `R` be a ring. An endomorphism `α : R → R` is said to be right central
reflexive if for all `a, b ∈ R`, `aRb = (0) ⟹ bRα(a) ⊂ Z(R)`, where `Z(R)` denotes the centre
of the ring.  The ring `R` is called right `α`-central reflexive if `α` is a right central
endomorphism for `R`.  Consider the statement
`(*)`: for all `a, b ∈ R`, `aRα(b) = (0) ⟹ bRa ⊂ Z(R)`.
It can be proved that if `α` is onto, `(*)` implies `R` is right central `α`-reflexive.  I want
to show that surjectivity of `α` is not superfluous.  But I could not find an into endomorphism
`α` such that `(*)` holds but `R` is not a right central `α`-reflexive ring.

Formalisation choices.  Rings are associative with identity (`Ring R`) and an endomorphism is a
unital ring homomorphism `α : R →+* R` (the strongest reading; a unital example is in particular
an example for the non-unital reading).  `aRb = (0)` is `∀ r, a * r * b = 0`, and `bRa ⊂ Z(R)`
is `∀ r, b * r * a ∈ Subring.center R`.  The word `into` is read as injective, which is asked
for explicitly; such an `α` is automatically not onto by the result quoted in the question.
The statement asserts that the requested example exists: a ring `R` with an injective
endomorphism `α` such that `(*)` holds but `R` is not right `α`-central reflexive.
-/

namespace OMA.S_mo_294419

/-- There is a ring `R` with an injective endomorphism `α` satisfying `(*)` such that `R` is not
right `α`-central reflexive. -/
theorem main : ∃ (R : Type) (_ : Ring R) (α : R →+* R), Function.Injective α ∧
    (∀ a b : R, (∀ r : R, a * r * α b = 0) → ∀ r : R, b * r * a ∈ Subring.center R) ∧
    ¬ (∀ a b : R, (∀ r : R, a * r * b = 0) → ∀ r : R, b * r * α a ∈ Subring.center R) := by
  sorry

end OMA.S_mo_294419
