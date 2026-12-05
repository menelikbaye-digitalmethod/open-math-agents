import Mathlib

/-!
# Almost disjoint families on ω₁

Ashutosh, https://mathoverflow.net/questions/336740.

On the first uncountable ordinal, unboundedness is equivalent to
uncountability. This allows the statement to use a set of cardinality
ℵ₁ without choosing a particular well-order. The premise excludes
literal containment in a countable union of other members.
-/

namespace OMA.S_mo_336740

theorem main : ∀ (X : Type) (family : Set (Set X)),
    Cardinal.mk X = Cardinal.aleph 1 →
    Cardinal.mk ↥family = Cardinal.aleph 3 →
    (∀ A ∈ family, ¬ A.Countable) →
    (∀ A ∈ family, ∀ cover : Set (Set X),
      cover ⊆ family \ {A} → cover.Countable → ¬ (A ⊆ ⋃₀ cover)) →
    ∃ almostDisjoint : Set (Set X),
      Cardinal.mk ↥almostDisjoint = Cardinal.aleph 3 ∧
      (∀ A ∈ almostDisjoint, ¬ A.Countable) ∧
      (∀ A ∈ almostDisjoint, ∀ B ∈ almostDisjoint, A ≠ B → (A ∩ B).Countable) := by
  sorry

end OMA.S_mo_336740
