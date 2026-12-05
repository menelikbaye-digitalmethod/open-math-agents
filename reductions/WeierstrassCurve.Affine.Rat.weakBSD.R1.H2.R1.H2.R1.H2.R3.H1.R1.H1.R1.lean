import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H1_R1
import Mathlib

open WeierstrassCurve
namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H1_R1_H1_R1

-- standard: modularity over the rationals
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2, ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

-- standard: Hecke integral and uniqueness of Dirichlet coefficients
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N] (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2), (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) → let A := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    HasseWeil.HasAnalyticContinuation E A ∧ ∃ a : ℕ, meromorphicOrderAt A 1 = (a : WithTop ℤ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H1_R1.H1 := by
  intro hmod hhecke E _
  obtain ⟨N,hN,f,hc⟩ := hmod E
  letI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨hA,a,ha⟩ := hhecke E N f hc
  refine ⟨_,hA,?_⟩
  by_contra! hz
  have he : (ModularForm.L (two_pos : (0 : ℤ) < 2) f) = 0 := funext hz
  simp [he] at ha

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H1_R1_H1_R1
