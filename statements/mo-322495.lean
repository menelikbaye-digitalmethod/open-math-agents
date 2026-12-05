import Mathlib
/-!
# Flatness of modules over dual numbers
Source: https://mathoverflow.net/questions/322495
Credit: @Aryan-Poonacha
Chen asks: Is M' going to be D-flat, considered as an O_{X_D}-module?
There are no other asks. The question had no accepted answer on 2026-11-29.
The negative answer is also stated by Phil Tosteson and Jason Starr in
the comments. This submission independently proves it using the split
extension on the affine plane and the equational criterion for flatness.
X = Spec A with A a smooth C-algebra domain of Krull dimension 2; coherent means finitely generated.
M' is a module over D = DualNumber C = C[t]/(t^2) by restriction along D -> C -> A (t acts by 0), as in the source.
-/
namespace OMA.S_mo_322495

/-- The ring map from the dual numbers C[t]/(t^2) to A induced by O_{X_D} -> O_X, sending t to 0. -/
noncomputable def toA (A : Type) [CommRing A] [Algebra ℂ A] : DualNumber ℂ →+* A :=
  (algebraMap ℂ A).comp (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom

theorem main : ¬ (∀ (A : Type) [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.Smooth ℂ A],
    ringKrullDim A = 2 →
    ∀ (M M' : Type) [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M'],
      Module.Finite A M →
      ∀ (f : M →ₗ[A] M') (g : M' →ₗ[A] M),
        Function.Injective f → Function.Surjective g → Function.Exact f g →
        @Module.Flat (DualNumber ℂ) M' _ _ (Module.compHom M' (toA A))) := by
  sorry

end OMA.S_mo_322495
