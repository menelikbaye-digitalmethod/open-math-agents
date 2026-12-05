import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R1
import Mathlib

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R1_H2_R1

-- The two extra-automorphism classes are CM. Deuring and Hecke give their newforms.
def H1 : Prop := ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j = 0 ∨ E.j = 1728 →
  ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2, ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

-- Silverman X.5. Outside the exceptional invariants all rational forms are quadratic twists.
def H2 : Prop := ∀ (A E : WeierstrassCurve ℚ) [A.IsElliptic] [E.IsElliptic], A.j = E.j → E.j ≠ 0 → E.j ≠ 1728 →
  ∃ (d : ℚ) (C : WeierstrassCurve.VariableChange ℚ), d ≠ 0 ∧ C • E = (⟨0,d*A.b₂/4,0,d^2*A.b₄/2,d^3*A.b₆/4⟩ : WeierstrassCurve ℚ)

-- Modularity under quadratic twisting and rational change of model (Atkin–Li).
def H3 : Prop := ∀ (A E : WeierstrassCurve ℚ) [A.IsElliptic] [E.IsElliptic], ∀ (d : ℚ) (C : WeierstrassCurve.VariableChange ℚ),
  d ≠ 0 → C • E = (⟨0,d*A.b₂/4,0,d^2*A.b₄/2,d^3*A.b₆/4⟩ : WeierstrassCurve ℚ) → (∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2, ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (A.LFunction n : ℂ)) → ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2, ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R1.H2 := by
  intro hcm hclass htw A E _ _ hj hm
  by_cases h0 : E.j = 0
  · exact hcm E (Or.inl h0)
  by_cases h1728 : E.j = 1728
  · exact hcm E (Or.inr h1728)
  obtain ⟨d,C,hd,he⟩ := hclass A E hj h0 h1728
  exact htw A E d C hd he hm

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R1_H2_R1
