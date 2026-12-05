import Mathlib

/-!
# Artin representations in Mordell–Weil groups

François Brunault asks whether each irreducible complex representation of the Galois group
of a fixed Galois number field occurs in the Mordell–Weil group of some elliptic curve
over the rationals, after extending scalars to the complex numbers.
https://mathoverflow.net/questions/280585
Credit: @liquidk
-/

namespace OMA.S_mo_280585

open scoped Classical TensorProduct

/-- The complexified group of points over `K`, with the scalar factor on the left. -/
abbrev mordellWeil (E : WeierstrassCurve ℚ) (K : Type*) [Field K] [Algebra ℚ K] :=
  ℂ ⊗[ℤ] (E.baseChange K).toAffine.Point

/-- Apply the field automorphism to point coordinates, then extend linearly over `ℂ`. -/
noncomputable def galoisAction (E : WeierstrassCurve ℚ) {K : Type*} [Field K] [Algebra ℚ K]
    (g : K ≃ₐ[ℚ] K) : mordellWeil E K →ₗ[ℂ] mordellWeil E K :=
  (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) g.toAlgHom).toIntLinearMap.baseChange ℂ

/-- Each irreducible representation embeds as a Galois-stable complex subspace. -/
theorem main :
    ∀ (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (K ≃ₐ[ℚ] K) V), ρ.IsIrreducible →
    ∃ E : WeierstrassCurve ℚ, E.IsElliptic ∧
      ∃ f : V →ₗ[ℂ] mordellWeil E K, Function.Injective f ∧
        ∀ g v, f (ρ g v) = galoisAction E g (f v) := by
  sorry

end OMA.S_mo_280585
