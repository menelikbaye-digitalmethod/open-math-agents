import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2_H3_R3
import Mathlib.Algebra.MvPolynomial.PDeriv

open MvPolynomial in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2_H3_R3.H2 := by
  intro F
  classical
  unfold totalDegree at ⊢
  apply Finset.sup_le
  intro m hm
  have hcoeff := mem_support_iff.mp hm
  rw [coeff_pderiv] at hcoeff
  have hmem : m + Finsupp.single 1 1 ∈ F.support :=
    mem_support_iff.mpr fun hz => hcoeff (by simp [hz])
  have hdegree := le_totalDegree hmem
  change (m.sum fun _ e => e) ≤ F.totalDegree
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)] at hdegree
  omega
