import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2
import Mathlib


namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H4_R1

-- exact-bsd:Theorem 2.3
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    (ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 ∨ deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0) → Finite E.tateShafarevich

-- standard: finite primary decomposition
def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Finite A], ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p →
    ∀ x : A, p • x = 0 → x = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2.H4 := by
  intro hkol hgroup E _ N _ f hc ha
  letI := hkol E N f hc ha
  exact hgroup E.tateShafarevich

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H4_R1
