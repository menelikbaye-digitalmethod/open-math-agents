import OMAStatements.S_mo_394776
import Mathlib

/-!
# A finite type injective map of Noetherian domains can lower the Krull dimension

Counterexample: `ℚ[[X]]` (dimension 1) inside its fraction field `ℚ((X))` (dimension 0),
the localization at the powers of `X`.
Credit: @hey-dmitri. Shortened from the merged proof.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394776.main) := fun h => by
  have := IsLocalization.Away.finitePresentation (PowerSeries.X : PowerSeries ℚ) (S := LaurentSeries ℚ)
  have := h (PowerSeries ℚ) (LaurentSeries ℚ) (IsFractionRing.injective _ _)
  rw [IsDiscreteValuationRing.ringKrullDim_eq_one, ringKrullDim_eq_zero_of_field] at this
  exact absurd this (by decide)
