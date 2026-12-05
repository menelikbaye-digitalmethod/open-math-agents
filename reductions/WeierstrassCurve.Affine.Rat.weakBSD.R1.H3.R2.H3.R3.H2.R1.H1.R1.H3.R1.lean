import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1
import Mathlib

open ContinuousCohomology WeierstrassCurve WeierstrassCurve.Affine CategoryTheory NumberField
  IsDedekindDomain TopRep ContRepresentation
open scoped Classical


namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H3_R1

-- standard: nonvanishing of complementary quadratic twists and Gross–Zagier–Kolyvagin over the Heegner field
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L →
    r ≤ 1 → meromorphicOrderAt L 1 = (r : WithTop ℤ) →
      ∃ (K : Type) (_ : Field K) (_ : NumberField K), Module.finrank ℚ K = 2 ∧ Finite (E.baseChange K).toAffine.tateShafarevich ∧ Module.finrank ℤ E.Point ≤ 1

-- standard: restriction–corestriction for quadratic extensions
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → ∃ res : E.tateShafarevich →+ (E.baseChange K).toAffine.tateShafarevich, ∀ x, res x = 0 → (2 : ℕ) • x = 0

-- standard: finiteness of the two-Selmer group
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite {x : E.tateShafarevich // 2 • x = 0}

-- standard: the 2-parity theorem for rational elliptic curves with finite Sha
def H4 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L →
    r ≤ 1 → meromorphicOrderAt L 1 = (r : WithTop ℤ) →
      Finite E.tateShafarevich → Module.finrank ℤ E.Point % 2 = r % 2

-- Finite-fibre argument adapted from WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R3 (Apache-2.0).
theorem finite_of_hom {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) [Finite B]
    (hker : ∀ x, f x = 0 → 2 • x = 0) (h2 : Finite {x : A // 2 • x = 0}) : Finite A :=
  Finite.of_surjective (fun p : B × {x : A // 2 • x = 0} ↦ Function.invFun f p.1 + p.2) fun y ↦
    ⟨(f y, ⟨_, hker (y - Function.invFun f (f y)) (by simp [Function.invFun_eq ⟨y, rfl⟩])⟩),
      by simp⟩


theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1.H3 := by
  intro hfield hres htwo hpar E _ L r hL hr ho
  obtain ⟨K, _, _, hK, hb, hbound⟩ := hfield E L r hL hr ho
  obtain ⟨f, hf⟩ := hres E K hK
  have hs := finite_of_hom f hf (htwo E)
  have hp := hpar E L r hL hr ho hs
  exact ⟨by omega, hs⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H1_R1_H3_R1
