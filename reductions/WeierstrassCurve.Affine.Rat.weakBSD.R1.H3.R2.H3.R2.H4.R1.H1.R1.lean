import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1
import Mathlib

open UpperHalfPlane
namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H1_R1

-- standard: rational modularity and the Fricke eigenvalue of the newform
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∃ M : ℕ, 0 < M ∧ ∃ g : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2, (∀ n : ℕ, 1 ≤ n → (qExpansion 1 g).coeff n = (E.LFunction n : ℂ)) ∧ ∃ (c : ℝ) (e : ℕ), 0 < c ∧ let F (t : ℝ) := g (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))
      ∀ t > 0, F t⁻¹ = (-1 : ℂ)^e * ((t : ℂ)^2 * F t)

-- standard: q-expansion principle at infinity
def H2 : Prop :=
  ∀ (N M : ℕ) [NeZero N] [NeZero M] (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (g : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2), (∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (qExpansion 1 g).coeff n) → ∀ z, f z = g z

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1.H1 := by
  intro hnew huniq E _ N _ f hc
  obtain ⟨M,hM,g,hg,c,e,hcpos,href⟩ := hnew E
  letI : NeZero M := ⟨hM.ne'⟩
  have eqfg := huniq N M f g fun n hn ↦ (hc n hn).trans (hg n hn).symm
  refine ⟨c,e,hcpos,?_⟩
  dsimp only
  intro t ht
  simp_rw [eqfg]
  exact href t ht

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H1_R1
