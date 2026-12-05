import OMAReductions.R_oeis_a136612_R1
import Mathlib

/-!
# oeis-a136612.R1.H2

The reduction file itself proves this hypothesis as `polynomial_bound`.
-/

theorem OMA.solution : OMA.R_oeis_a136612_R1.H2 :=
  OMA.R_oeis_a136612_R1.polynomial_bound
