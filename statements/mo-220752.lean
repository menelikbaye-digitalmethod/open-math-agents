import Mathlib

/-!
# The Baire category theorem for complete metric spaces

The question outlines why a generic separable Banach space has no Schauder basis, a genericity argument
in the sense of Baire category. Formalized here: the Baire category theorem it uses: in a complete metric
space the intersection of countably many dense open sets is dense.

Source: https://mathoverflow.net/questions/220752
-/

namespace OMA.S_mo_220752

theorem main : ∀ (X : Type) [MetricSpace X] [CompleteSpace X] (U : ℕ → Set X),
    (∀ n, IsOpen (U n)) → (∀ n, Dense (U n)) → Dense (⋂ n, U n) := by
  sorry

end OMA.S_mo_220752
