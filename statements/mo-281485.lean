import Mathlib
/-! # Inverse of reduction mod p functor?
https://mathoverflow.net/questions/281485

Regard a scheme over a finite extension of F_p as an F_p-scheme by composition. We give a functor on all F_p-schemes whose values have the input schemes as their special fibers.
-/
namespace OMA.S_mo_281485
open CategoryTheory AlgebraicGeometry
variable (p : ℕ) [Fact p.Prime]
noncomputable abbrev residue := Scheme.Spec.map (CommRingCat.ofHom (PadicInt.toZMod (p := p))).op

theorem main : ∃ F : Over (Spec (.of (ZMod p))) ⥤ Over (Spec (.of (PadicInt p))),
    ∃ e : Over.forget _ ≅ F ⋙ Over.forget _, ∀ X,
      IsPullback (e.hom.app X) X.hom (F.obj X).hom (residue p) := by sorry
end OMA.S_mo_281485
