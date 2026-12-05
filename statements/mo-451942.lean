import Mathlib
/-! # Relationship between coarse objects, separated objects, and sheaves
https://mathoverflow.net/questions/451942 -/
namespace OMA.S_mo_451942
open CategoryTheory
/-- Work in the separated category Q: the reflector to the sheaves has monic units.
Under the usual balancedness and full-faithfulness hypotheses, its coarse objects
are exactly the objects in the essential image of the right adjoint. -/
theorem main : ∀ {Q S : Type*} [Category Q] [Category S] [Balanced S]
    (L : Q ⥤ S) (R : S ⥤ Q) [R.Full] [R.Faithful] [L.PreservesMonomorphisms]
    (a : L ⊣ R) (_ : ∀ X, Mono (a.unit.app X)) (T : Q),
    (∃ Y : S, Nonempty (T ≅ R.obj Y)) ↔ ∀ (A B : Q) (f : A ⟶ B), Mono f → Epi f →
      Function.Bijective (fun g : B ⟶ T => f ≫ g) := by sorry
end OMA.S_mo_451942
