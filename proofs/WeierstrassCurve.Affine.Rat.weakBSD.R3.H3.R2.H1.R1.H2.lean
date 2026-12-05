import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R1
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R1.H2 := by
  classical
  intro A _ hrank
  by_contra h
  have htorsion : IsAddTorsion A := by
    intro a
    apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    by_contra ha
    apply h
    exact ⟨a, fun n hn hzero => ha ⟨n, Nat.pos_of_ne_zero hn, hzero⟩⟩
  exact hrank (isAddTorsion_iff_isTorsion_int.mp htorsion).finrank_eq_zero
