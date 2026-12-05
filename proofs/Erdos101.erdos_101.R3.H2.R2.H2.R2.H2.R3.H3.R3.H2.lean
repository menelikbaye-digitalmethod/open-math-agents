import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R3
import Mathlib
-- Adapted for Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R3.H3.R3.H2 from the merged proof proofs/Erdos101.erdos_101.R2.H1.R2.H2.R1.H2.R1.H3.R3.H2.lean (same hypothesis, Apache-2.0); credits below are kept.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R3.H2 := by
  intro F
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs => ?_
  have hne : MvPolynomial.coeff s (MvPolynomial.pderiv 1 F) ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  rw [MvPolynomial.coeff_pderiv] at hne
  have hc : MvPolynomial.coeff (s + Finsupp.single 1 1) F ≠ 0 := fun h0 => by simp [h0] at hne
  have hmem : s + Finsupp.single 1 1 ∈ F.support := MvPolynomial.mem_support_iff.mpr hc
  have hle : s.sum (fun _ e => e) ≤ (s + Finsupp.single 1 1).sum (fun _ e => e) := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    omega
  exact hle.trans (Finset.le_sup (f := fun t : Fin 2 →₀ ℕ => t.sum (fun _ e => e)) hmem)
