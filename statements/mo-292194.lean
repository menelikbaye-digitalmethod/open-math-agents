import Mathlib

/-! # Is finiteness of automorphism groups a birational question?
https://mathoverflow.net/questions/292194
-/

open CategoryTheory AlgebraicGeometry Opposite

namespace OMA.S_mo_292194

/-- A sufficient additional hypothesis is that the morphism has only finitely many
isomorphism classes of translates over the target, under postcomposition by
base-field automorphisms of the target. In particular, invariance of its
isomorphism class under all those automorphisms suffices. Birationality is
expressed by a common dense open subscheme. -/
theorem main :
    ∀ (X Y : Over (Scheme.Spec.obj (op (CommRingCat.of ℂ))))
      (f : Y ⟶ X),
      IsIntegral X.left → IsIntegral Y.left →
      IsProper X.hom → IsProper f.left → Surjective f.left →
      (∃ (U : Scheme) (i : U ⟶ X.left) (j : U ⟶ Y.left),
        IsOpenImmersion i ∧ IsOpenImmersion j ∧ IsDominant i ∧
        IsDominant j ∧ j ≫ f.left = i) →
      Finite (Aut Y) →
      (∃ t : Finset (Aut X), ∀ a : Aut X, ∃ b ∈ t,
        Nonempty (Over.mk (f ≫ a.hom) ≅ Over.mk (f ≫ b.hom))) →
      Finite (Aut X) := by sorry

end OMA.S_mo_292194
