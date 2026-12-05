import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H1_R3_H1_R1_H2_R1
import Mathlib

/-!
# Moving a constant out of an average

Step H1 of reduction R1.H2.R1.H1.R4.H1.R3.H1.R1.H2.R1 of Erdős 142 (reduction by @LordMike):
t ≤ 𝔼 (F - b) G if and only if t + b 𝔼 G ≤ 𝔼 F G. Linearity of the average.

Proof. 𝔼 (F - b) G = 𝔼 F G - b 𝔼 G.
-/

-- Original proof: @rgoldman73-dev (PR #87124).
theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H1_R3_H1_R1_H2_R1.H1 := by
  intro M F G b t
  simp_rw [sub_mul, Finset.expect_sub_distrib, ← Finset.mul_expect, le_sub_iff_add_le]
