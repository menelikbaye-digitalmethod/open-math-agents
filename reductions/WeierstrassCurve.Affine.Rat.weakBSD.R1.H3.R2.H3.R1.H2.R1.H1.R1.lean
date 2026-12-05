import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H2_R1
import Mathlib

open Filter WeierstrassCurve UpperHalfPlane
open scoped Topology
namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H2_R1_H1_R1

-- standard: modularity and the Fricke involution
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∃ (N : ℕ) (_ : NeZero N) (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (c : ℝ) (e : ℕ), (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) ∧ 0 < c ∧ (∀ t : ℝ, 0 < t → f (ofComplex (Complex.I * ((c*t⁻¹ : ℝ) : ℂ))) = (-1 : ℂ)^e * ((t : ℂ)^2 * f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))))

-- two-primary:Lemma 2.1; Kummer corank identity
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N] (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (c : ℝ) (e : ℕ), (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) → 0 < c → (∀ t : ℝ, 0 < t → f (ofComplex (Complex.I * ((c*t⁻¹ : ℝ) : ℂ))) = (-1 : ℂ)^e * ((t : ℂ)^2 * f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ))))) → let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : E.tateShafarevich, (2^j : ℕ) • y = x};
    let r := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V); (-1 : ℂ)^e = (-1 : ℂ)^r

-- standard: Mellin reflection for a weight-two cusp form
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N] (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (c : ℝ) (e : ℕ) (L : ℂ → ℂ), (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) → 0 < c → (∀ t : ℝ, 0 < t → f (ofComplex (Complex.I * ((c*t⁻¹ : ℝ) : ℂ))) = (-1 : ℂ)^e * ((t : ℂ)^2 * f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ))))) → HasseWeil.HasMeromorphicContinuation E L → ∃ G : ℂ → ℂ, AnalyticAt ℂ G 1 ∧ meromorphicOrderAt G 1 = meromorphicOrderAt L 1 ∧ ∀ᶠ z in 𝓝 (1 : ℂ), G (2-z) = (-1 : ℂ)^e * G z

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H2_R1.H1 := by
  intro hnew hpar hm E _ L hL
  obtain ⟨N,_,f,c,e,hc,hpos,href⟩ := hnew E
  obtain ⟨G,hg,ho,hfe⟩ := hm E N f c e L hc hpos href hL
  exact ⟨G,hg,ho,(hpar E N f c e hc hpos href) ▸ hfe⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H2_R1_H1_R1
