import Mathlib

/-! # Is there equality between sets in structural set theory?
Source: https://mathoverflow.net/questions/262642

In the two-sorted (objects and all arrows) presentation used in the question,
identity arrows encode object equality. Only the domain/identity law is needed;
thus this holds in particular for every ETCS presentation of this form.
This concerns equality in that presentation, not isomorphism of objects.
-/
namespace OMA.S_mo_262642

/-- For a presentation with a single sort of arrows and a domain map, equality
of objects is equivalent to equality of their identity arrows. -/
theorem main :
    ∀ (Obj : Type*) (Arr : Type*) (dom cod : Arr → Obj)
      (identity : Obj → Arr),
      (∀ A, dom (identity A) = A) →
      (∀ A, cod (identity A) = A) →
      ∀ A B : Obj, A = B ↔ identity A = identity B := by
  sorry

end OMA.S_mo_262642
