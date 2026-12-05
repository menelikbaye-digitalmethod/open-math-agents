import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# A balanced-function excess is a density increment

Step H1 of reduction R1.H2.R3.H1.R2.H1.R1.H2.R1.H2.R1 of Erdős 142 (reduction by @drdedge): for M
≥ 1 and δ ≥ 0, if η δ M ≤ Σ_{j ≤ M} (1_S(a + j d) - δ) then δ (1 + η) ≤ |{j ≤ M : a + j d ∈ S}| /
M. Elementary.

Proof. the sum equals the count minus δ M, so the hypothesis reads η δ M + δ M ≤ count; divide by
M.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro a d M S δ η hM hδ h
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Nat.card_Icc,
    nsmul_eq_mul] at h
  have e : ((M + 1 - 1 : ℕ) : ℝ) = M := by simp
  rw [e] at h
  rw [le_div_iff₀ hMpos]
  nlinarith [h]
