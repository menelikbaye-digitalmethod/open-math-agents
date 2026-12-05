import FormalConjectures.OEIS.«181076»
-- oma: refreshed

/-! Constant-coefficient calculation for the zeroth Hanna coefficient. -/

open PowerSeries OeisA181076

theorem OMA.solution : type_of% @OeisA181076.a_0 := by
  rw [a, hannaExp, coeff_subst' ⟨1, rfl⟩, finsum_eq_single _ 0] <;> aesop
