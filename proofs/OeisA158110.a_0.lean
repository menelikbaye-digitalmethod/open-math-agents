import FormalConjectures.OEIS.«158110»

/-! Simplifies the existing coefficient calculation for OEIS A158110. -/

open OeisA158110 PowerSeries

theorem OMA.solution : type_of% @OeisA158110.a_0 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_single _ 0] <;> aesop
