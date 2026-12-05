import OMAReductions.R_oeis_a258173_R1
import Mathlib

/-!
The empty Dyck path is the base of the walk: no upsteps, height zero, weight one.
-/

theorem OMA.solution : OMA.R_oeis_a258173_R1.H1 := by
  unfold OMA.R_oeis_a258173_R1.H1 OMA.S_oeis_a258173.a
  rw [OMA.S_oeis_a258173.walk.eq_1]
