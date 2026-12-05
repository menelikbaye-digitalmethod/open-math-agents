import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R3.H2: in the balance equation
-- (1 + 2^a)(1 + q^e) prod_S (1 + p) = 2^(a+1) q^e prod_S p, every odd prime r dividing some 1 + p
-- (p in S) is q or lies in S.
-- Proof: r divides 1 + p, which divides the left side, so r divides the right side; if r is not q,
-- saientropy's mem_S_of_dvd_rhs (reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R1.lean, in scope through
-- the import) puts r in S.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3.H2 := by
  intro q e a S hq hq2 _ha hS hbal p hp r hr hr3 hrp
  by_cases hrq : r = q
  · exact Or.inl hrq
  · refine Or.inr ?_
    have hdl : r ∣ (1 + 2 ^ a) * (1 + q ^ e) * (∏ t ∈ S, (1 + t)) :=
      dvd_mul_of_dvd_right (hrp.trans (Finset.dvd_prod_of_mem (fun t => 1 + t) hp)) _
    have hdr : r ∣ 2 ^ (a + 1) * q ^ e * (∏ t ∈ S, t) := by
      rw [← hbal]
      exact hdl
    exact OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1.mem_S_of_dvd_rhs hq hS hr (by omega) hrq hdr
