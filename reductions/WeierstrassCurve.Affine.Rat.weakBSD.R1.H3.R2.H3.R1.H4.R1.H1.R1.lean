import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H4_R1
import Mathlib

open WeierstrassCurve
namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H4_R1_H1_R1

-- standard: modularity over the rationals
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2, ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

-- standard: Hecke integral and uniqueness of Dirichlet coefficients
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N] (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2), (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) → let A := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    HasseWeil.HasAnalyticContinuation E A ∧ ∃ a : ℕ, meromorphicOrderAt A 1 = (a : WithTop ℤ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H4_R1.H1 := by
  intro hmod hhecke E _ L hL
  obtain ⟨N,hN,f,hc⟩ := hmod E
  letI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨hA,a,ha⟩ := hhecke E N f hc
  have he := hL.unique ⟨fun z ↦ (hA.1 z).meromorphicAt, hA.2⟩ 1
  exact ⟨a,(meromorphicOrderAt_congr he).trans ha⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H4_R1_H1_R1
