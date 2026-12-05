import FormalConjectures.OEIS.«181076»

open PowerSeries OeisA181076

theorem OMA.solution : type_of% @OeisA181076.a_1 := by
  rw [a, hannaExp, coeff_subst' ⟨1, rfl⟩, finsum_eq_single _ 1] <;> simp [hannaLog, coeff_one_pow]
  grind
