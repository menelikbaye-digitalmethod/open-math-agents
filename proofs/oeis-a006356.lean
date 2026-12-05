import OMAStatements.S_oeis_a006356
import Mathlib

-- First disproof: @eliayousf (#25977). Lean statement: @Assassino9931 (#19428).
-- For k = 1 the series is 1/(1 - X) = mk 1 and the growth rate is 1, so z must equal 1, contradicting 1 < z.
open OMA.S_oeis_a006356 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a006356.main) := fun h => by
  obtain ⟨z, hz, hlt, _⟩ := h 1 one_pos
  have : glassPolynomial 0 (-1) = 1 ∧ glassPolynomial 1 1 = 1 - X := by
    constructor <;> ext (_|_|n) <;> simp [glassPolynomial, coeff_X]
  norm_num [glassSequence, this, (inv_eq_iff_mul_eq_one (by simp)).2 (mk_one_mul_one_sub_eq_one ℚ), growthRate] at hz
  exact hlt.ne (tendsto_const_nhds_iff.1 hz.tendsto_const)
