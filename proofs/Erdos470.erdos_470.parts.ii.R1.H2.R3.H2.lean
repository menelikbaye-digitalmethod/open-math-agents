import OMAReductions.R_Erdos470_erdos_470_parts_ii_R1_H2_R3

/-!
# Odd dyadic square-root scales for the endpoint Melfi construction

The unconditional arithmetic step selects arbitrarily large dyadic squares
whose scaled integer square root is odd. Its proof is included in the parent
reduction and uses exact doubling, a positive integer defect modulo three,
and the contradiction between quadratic defect growth and linear rounding.

This file must only be submitted after its parent reduction has merged.
-/

-- Credit: @parton69

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_ii_R1_H2_R3.H2 :=
  OMA.R_Erdos470_erdos_470_parts_ii_R1_H2_R3.arithmeticStep
