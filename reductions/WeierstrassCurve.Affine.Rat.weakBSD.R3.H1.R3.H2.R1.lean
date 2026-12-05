import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3
import Mathlib

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H2_R1

open Complex Filter Asymptotics Topology UpperHalfPlane ModularForm Matrix MatrixGroups
open Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup
-- The modularity theorem and the Fricke involution for the attached newform.
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  ∃ (N : ℕ) (ε : ℂ), 0 < N ∧ ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) ∧ ∀ t : ℝ, 0 < t →
      f (ofComplex (Complex.I * (((1 / ((N : ℝ) * t)) : ℝ) : ℂ))) =
        ε * (((N : ℝ) * t ^ 2 : ℝ) : ℂ) * f (ofComplex (Complex.I * (t : ℂ)))

-- Fourier expansion of a weight-two cusp form at the imaginary axis.
def H2 : Prop := ∀ (N : ℕ) [NeZero N] (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (a : ℕ → ℂ), a 0 = 0 →
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = a n) →
    ∀ y : ℝ, 0 < y → (∑' n : ℕ, a n * (Real.exp (-(2 * Real.pi * n * y)) : ℂ)) =
      f (ofComplex (Complex.I * (y : ℂ)))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3.H2 := by
  intro hm hf E _
  obtain ⟨N, ε, hN, f, hc, hfr⟩ := hm E
  letI : NeZero N := ⟨hN.ne'⟩
  refine ⟨N, ε, hN, fun t ht => ?_⟩
  have he := hf N f (fun n => (E.LFunction n : ℂ)) (by simp) hc
  rw [he _ (by positivity), he t ht]
  exact hfr t ht

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H2_R1
