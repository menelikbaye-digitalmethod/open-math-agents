import Mathlib

/-!
# A lambda-set of reals that is not a Q-set

Source: https://mathoverflow.net/questions/507641/is-there-a-lambda-set-on-the-real-line-that-is-not-a-q-set
Credit: @romechenko

The first question asks for an unconditional existence assertion. The
sets in `IsGδ` are subsets of the subtype `X`, with its subspace topology.
-/

namespace OMA.S_mo_507641

theorem main :
    ∃ X : Set ℝ, ¬ X.Countable ∧
      (∀ A : Set X, A.Countable → IsGδ A) ∧
      ∃ B : Set X, ¬ IsGδ B := by
  sorry

end OMA.S_mo_507641
