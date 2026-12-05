import Mathlib

/-!
# When can all elements of `[A → B]` be represented as computable functions?
Source: https://mathoverflow.net/questions/345253

Scott continuity alone does not give term definability. Take the powerset
domain of the naturals (ordered by inclusion). For any interpretation of
natural-number program codes as Scott-continuous endomaps, there is an
endomap outside its range. Natural numbers suffice as codes for finite
lambda terms as well, independently of the evaluation strategy.
-/
namespace OMA.S_mo_345253

/-- No enumeration of programs can cover the Scott-continuous endomaps of
    the powerset domain. -/
theorem main : ∀ (denote : ℕ → {f : Set ℕ → Set ℕ // ScottContinuous f}),
    ¬ Function.Surjective denote := by sorry

end OMA.S_mo_345253
