import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H1.R1.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H1.R1.H1
-- Credit: @LiJiaHua1024

/-! Split absolute convergence of the elliptic L-series at s = 2 by the degree
of the base number field into degree 1 (rational prime traces) and degree at
least 2 (general number field ideal norms). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1_H1_R1

/-- Absolute convergence of the elliptic L-series at s = 2 over number fields of degree 1. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 2

/-- Absolute convergence of the elliptic L-series at s = 2 over number fields of degree at least 2. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 ≤ Module.finrank ℚ K →
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 2

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro hdeg1 hdeg2 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd : Module.finrank ℚ K = 1
  · exact hdeg1 K E hd
  · exact hdeg2 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1_H1_R1
