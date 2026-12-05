import FormalConjectures.OEIS.«181078»

open PowerSeries OeisA181078

theorem OMA.solution : type_of% @OeisA181078.a_1 := by
  rw [a, hannaExp, coeff_subst' ⟨1, rfl⟩, finsum_eq_single _ 1] <;> simp [hannaLog, coeff_one_pow]
  grind
