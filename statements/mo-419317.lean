import Mathlib

/-! Source: https://mathoverflow.net/questions/419317 -/

namespace OMA.S_mo_419317

open CategoryTheory HomologicalComplex

/-- Injectivity of the source homology and projectivity of the target
homology suffice to realize any degreewise isomorphisms by a chain map.
In particular the criterion applies to complexes of vector spaces. -/
theorem main : ∀ {C : Type} [Category C] [Abelian C]
    {ι : Type} (c : ComplexShape ι) (K L : HomologicalComplex C c),
    (∀ i, Injective (K.homology i)) →
    (∀ i, Projective (L.homology i)) →
    ∀ e : (i : ι) → K.homology i ≅ L.homology i,
      ∃ f : K ⟶ L, QuasiIso f ∧ ∀ i, homologyMap f i = (e i).hom := by sorry

end OMA.S_mo_419317
