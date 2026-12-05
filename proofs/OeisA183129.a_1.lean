import FormalConjectures.OEIS.«183129»

open PowerSeries OeisA183129

theorem OMA.solution : type_of% @OeisA183129.a_1 := by
  rw [a, hannaExp, coeff_subst' ⟨1, rfl⟩, finsum_eq_single _ 1] <;> simp [hannaLog, coeff_one_pow]
  grind
