import FormalConjectures.OEIS.«181084»

-- SPDX-License-Identifier: Apache-2.0
/-! Shortens the existing proof by isolating the only nonzero constant-term summand. -/
open PowerSeries OeisA181084

theorem OMA.solution : type_of% @OeisA181084.a_0 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_single _ 0] <;> aesop
