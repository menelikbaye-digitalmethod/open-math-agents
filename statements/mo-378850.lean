import Mathlib

/-!
The question asks for the smallest number of nowhere dense affine subsets needed to cover a topological
group. For complete metric groups the classical lower bound comes from the Baire category theorem,
stated here: in a complete metric space a countable intersection of dense open sets is dense, so the
space is not a countable union of nowhere dense closed sets.

Source: https://mathoverflow.net/questions/378850
-/

namespace OMA.S_mo_378850

/-- The Baire category theorem for complete metric spaces. -/
theorem main : ∀ (X : Type) [MetricSpace X] [CompleteSpace X] (f : ℕ → Set X),
    (∀ n, IsOpen (f n)) → (∀ n, Dense (f n)) → Dense (⋂ n, f n) := by
  sorry

end OMA.S_mo_378850
