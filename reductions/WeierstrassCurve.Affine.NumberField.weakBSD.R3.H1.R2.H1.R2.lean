import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1
-- Credit: @Ankur-Deka

/-!
A second, independent split of the same target along the degree of the number field `K`
over `ℚ` (orthogonal to the sibling reduction R1, which splits by continuation vs.
pole-exclusion): the completed L-function identity is the modularity theorem for `K = ℚ`
and open in general. H1 covers `K = ℚ`; H2 covers every other number field; neither
covers the other.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2

def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s

def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    1 < Module.finrank ℚ K →
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2.H1 := by
  intro h1 h2 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases h : Module.finrank ℚ K = 1
  · exact h1 K E h
  · exact h2 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2
