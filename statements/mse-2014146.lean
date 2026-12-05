import Mathlib

/-!
# A direct proof that Euclidean domains are UFDs

Source: https://math.stackexchange.com/questions/2014146

The question asks for a proof without the axiom of choice. Excluded middle is
given explicitly as a proposition, since Lean's usual classical reasoning
derives it from choice. Euclidean division is part of the Euclidean domain data.
-/

namespace OMA.S_mse_2014146

theorem main : ∀ (R : Type*) [EuclideanDomain R],
    (∀ p : Prop, p ∨ ¬p) → IsDomain R ∧ UniqueFactorizationMonoid R := by
  sorry

end OMA.S_mse_2014146
