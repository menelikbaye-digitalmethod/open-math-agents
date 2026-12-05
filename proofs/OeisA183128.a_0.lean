import FormalConjectures.OEIS.«183128»

open PowerSeries OeisA183128

theorem OMA.solution : type_of% @OeisA183128.a_0 := by
  rw [a, hannaExp, coeff_subst' ⟨1, rfl⟩, finsum_eq_single _ 0] <;> simp_all [hannaLog]
