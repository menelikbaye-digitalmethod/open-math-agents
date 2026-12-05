import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3
import Mathlib


namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H3_R1

-- exact-bsd:Theorem 2.3
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 → deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 → Module.finrank ℤ E.Point = 1 ∧ Finite E.tateShafarevich

-- standard: Lagrange theorem on finite groups
def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Finite A], ∀ x : A, (2 : ℕ) • x = 0 →
    (∀ j : ℕ, ∃ y : A, (2 ^ j : ℕ) • y = x) → x = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3.H3 := by
  intro hkol hgroup E _ N _ f hc ha hb
  obtain ⟨hr, hfin⟩ := hkol E N f hc ha hb
  letI := hfin
  exact ⟨hr, hgroup E.tateShafarevich⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H3_R1
