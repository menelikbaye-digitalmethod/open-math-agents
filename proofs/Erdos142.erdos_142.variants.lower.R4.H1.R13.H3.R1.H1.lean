import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R1.H1
-- Credit: @weed1231

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1.H1 := by
  intro ε hε
  have hs : Summable (fun j : ℕ => (j : ℝ) ^ (-(1 + ε))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  apply hs.congr
  intro j
  rw [← Real.rpow_add' (Nat.cast_nonneg j)
    (show ε + -(1 + 2 * ε) ≠ 0 by linarith)]
  congr 1
  ring
