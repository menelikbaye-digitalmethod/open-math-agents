import Mathlib

/-!
# Sperner families that are inverse images along a surjection

Source: https://mathoverflow.net/questions/425071

Given a Sperner family (T) on (B) and a set (A), the question asks when (T)
is the family of inverse images of a Sperner family on (A) along a surjection
(B 	o A). The criterion is that there are at most as many distinct membership
profiles in (T) as elements of (A), and at most as many elements of (A) as of (B).

Formalization notes:
* A Sperner family is an antichain for subset inclusion, using `IsAntichain`.
* The membership profile of an element is the set of members of `T` containing it.
  The range of the profile map counts distinct profiles.
* The input sets are Lean types. Cardinal inequalities allow arbitrary finite or infinite
  sets, and the upper bound on the cardinality of `A` expresses the necessary size
  condition in the question. The image of the preimage map on `S` is exactly the required family.
-/

namespace OMA.S_mo_425071

universe u

/-- The subfamily of members containing a given point. -/
def profile {B : Type u} (T : Set (Set B)) (b : B) : Set (Set B) :=
  {U | U ∈ T ∧ b ∈ U}

theorem main : ∀ (A B : Type u) (T : Set (Set B)), IsAntichain (· ⊆ ·) T →
    ((∃ (f : B → A) (S : Set (Set A)), Function.Surjective f ∧ IsAntichain (· ⊆ ·) S ∧
      (fun U => f ⁻¹' U) '' S = T) ↔
    Cardinal.mk (Set.range (profile T)) ≤ Cardinal.mk A ∧ Cardinal.mk A ≤ Cardinal.mk B) := by
  sorry

end OMA.S_mo_425071
