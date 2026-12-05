import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

open Filter WeierstrassCurve UpperHalfPlane
open scoped Topology
namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- standard: modularity over the rationals
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

-- standard: Hasse bound
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (s : ℂ), 3 / 2 < s.re →
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

-- standard: Hecke integral
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    (∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s) →
    ∀ s : ℂ, 3 / 2 < s.re → ModularForm.L (two_pos : (0 : ℤ) < 2) f s = E.LSeries s

-- standard: uniqueness of Dirichlet coefficients
def H4 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∃ a : ℕ, meromorphicOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = (a : WithTop ℤ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro hmod hsum hhecke hfinite E _
  obtain ⟨N,hN,f,hc⟩ := hmod E
  letI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨a,ha⟩ := hfinite E N f hc
  have hd := CuspForm.differentiable_L (two_pos : (0 : ℤ) < 2) f
  exact ⟨_, a, ⟨fun z ↦ (hd.analyticAt z).meromorphicAt, hhecke E N f hc (hsum E)⟩, ha⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
