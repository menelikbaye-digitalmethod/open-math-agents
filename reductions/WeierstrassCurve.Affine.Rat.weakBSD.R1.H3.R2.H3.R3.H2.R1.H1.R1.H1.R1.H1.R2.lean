import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1
import Mathlib


namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H1_R2

-- standard: modularity theorem over the rationals
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

-- standard: Hasse bound and absolute convergence
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (s : ℂ), 3 / 2 < s.re →
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

-- standard: Hecke Mellin transform; identity theorem for analytic functions
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    (∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s) →
    ∀ s : ℂ, 3 / 2 < s.re → ModularForm.L (two_pos : (0 : ℤ) < 2) f s = E.LSeries s

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1.H1 := by
  intro hmod hsum hhecke E _ L hL
  obtain ⟨N,hN,f,hc⟩ := hmod E
  letI : NeZero N := ⟨hN.ne'⟩
  let A := ModularForm.L (two_pos : (0 : ℤ) < 2) f
  have hd := CuspForm.differentiable_L (two_pos : (0 : ℤ) < 2) f
  have hA : HasseWeil.HasMeromorphicContinuation E A :=
    ⟨fun z ↦ (hd.analyticAt z).meromorphicAt, hhecke E N f hc (hsum E)⟩
  exact ⟨A,hd.analyticAt 1,hA.unique hL 1⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H1_R1_H1_R2
