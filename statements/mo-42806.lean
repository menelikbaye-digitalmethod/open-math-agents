import Mathlib

/-!
# Noisy bases for linear measurements
Source: https://mathoverflow.net/questions/42806

Every finite collection of vectors admits a subset of at most its span
dimension that controls all errors in the collection. A measurement
error at most α on the subset gives a measurement error at most the
span dimension times α on the whole collection.
-/

namespace OMA.S_mo_42806

theorem main : ∀ (n : ℕ) (C : Finset (Fin n → ℝ)),
    ∃ I ⊆ C, I.card ≤ Module.finrank ℝ (Submodule.span ℝ (C : Set (Fin n → ℝ))) ∧
      ∀ (x x' : Fin n → ℝ) (α : ℝ), 0 ≤ α →
        (∀ y ∈ I, |y ⬝ᵥ x - y ⬝ᵥ x'| ≤ α) →
        ∀ y ∈ C, |y ⬝ᵥ x - y ⬝ᵥ x'| ≤
          (Module.finrank ℝ (Submodule.span ℝ (C : Set (Fin n → ℝ))) : ℝ) * α := by
  sorry

end OMA.S_mo_42806
