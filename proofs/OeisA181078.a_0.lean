import FormalConjectures.OEIS.«181078»

-- SPDX-License-Identifier: Apache-2.0
/-! Shortens the existing proof by isolating the only nonzero constant-term summand. -/
open PowerSeries OeisA181078

theorem OMA.solution : type_of% @OeisA181078.a_0 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_single _ 0] <;> aesop
