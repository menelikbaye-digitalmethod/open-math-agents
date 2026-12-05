import Mathlib
/-! # What's the difference in geometric fibers between algebraic closure and separable closure?
https://mathoverflow.net/questions/154357 -/
namespace OMA.S_mo_154357
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable abbrev sp (F E : Type) [Field F] [Field E] [Algebra F E] := Spec.map (CommRingCat.ofHom (algebraMap F E))
theorem main : (∀ (X Y : Scheme.{0}) (f : X ⟶ Y) (y : Y) (S A : Type) [Field S] [Field A] [Algebra (Y.residueField y) S] [Algebra (Y.residueField y) A] [Algebra S A] [IsScalarTower (Y.residueField y) S A] [IsSepClosure (Y.residueField y) S] [IsAlgClosure (Y.residueField y) A], let p := pullback.snd f (Y.fromSpecResidueField y); IsPurelyInseparable S A ∧ Nonempty (pullback (pullback.snd p (sp (Y.residueField y) S)) (sp S A) ≅ pullback p (sp (Y.residueField y) A))) ∧ (∀ (S A : Type) [Field S] [Field A] [IsSepClosed S] [Algebra S A] [IsAlgClosure S A], ¬ IsAlgClosed S → ¬ Nonempty (Spec (CommRingCat.of S) ≅ Spec (CommRingCat.of A))) := by sorry
end OMA.S_mo_154357
