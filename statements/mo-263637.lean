import Mathlib

/-!
# The Baire category theorem for complete metric spaces

The question asks whether certain tall `P`-ideals are of the second Baire category, a notion that rests
on the Baire category theorem for the Cantor space. Formalized here: that theorem for complete metric
spaces: the intersection of countably many dense open sets is dense.

Source: https://mathoverflow.net/questions/263637
-/

namespace OMA.S_mo_263637

theorem main : ∀ (X : Type) [MetricSpace X] [CompleteSpace X] (U : ℕ → Set X),
    (∀ n, IsOpen (U n)) → (∀ n, Dense (U n)) → Dense (⋂ n, U n) := by
  sorry

end OMA.S_mo_263637
