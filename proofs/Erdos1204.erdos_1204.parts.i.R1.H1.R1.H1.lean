import OMAReductions.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1
import Mathlib

/-!
# Erdos1204.erdos_1204.parts.i.R1.H1.R1.H1: log (n + 1) is at most the n-th harmonic number

This is Mathlib's `log_add_one_le_harmonic`, with the harmonic number cast from ℚ to ℝ.
-/

theorem OMA.solution : OMA.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1.H1 := by
  intro n
  have h := log_add_one_le_harmonic n
  have e : ((harmonic n : ℚ) : ℝ) = ∑ i ∈ Finset.range n, (1 : ℝ) / (i + 1) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
    push_cast
    rfl
  rw [e] at h
  exact_mod_cast h
