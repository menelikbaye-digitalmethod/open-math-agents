import Mathlib

namespace OMA.S_mo_284104

/-- A generator-level sufficient criterion for the intersection problem in MO 284104. An algebra endomorphism fixes the first generating set and specializes all generators exclusive to the second set to complex scalars. The assertion also holds without finiteness or commutativity assumptions on the ambient algebra. -/
theorem main :
    ∀ (A : Type*) [Ring A] [Algebra ℂ A] (s t : Set A) (π : A →ₐ[ℂ] A),
      (∀ x ∈ s, π x = x) →
      (∀ x ∈ (t \ s), ∃ c : ℂ, π x = algebraMap ℂ A c) →
      Algebra.adjoin ℂ s ⊓ Algebra.adjoin ℂ t = Algebra.adjoin ℂ (s ∩ t) := by sorry

end OMA.S_mo_284104
