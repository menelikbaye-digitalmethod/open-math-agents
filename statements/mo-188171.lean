import Mathlib
/-! # Is this S-birational map an open immersion on its domain of definition?
https://mathoverflow.net/questions/188171

Closed-correspondence formulation: Y and Z are the source and target pair spaces,
G is the closed graph correspondence, and j and f describe any representative
on an open domain D. Schematic density of the agreement locus W is expressed
by the closed-subscheme test. The triple space embeds closedly in the product
of the pair spaces by repeating the last coordinate (separatedness).
-/
namespace OMA.S_mo_188171
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem main : ∀ (Y Z G D W : Scheme) (s : G ⟶ Y) (t : G ⟶ Z)
    [IsOpenImmersion s] [IsOpenImmersion t] [IsClosedImmersion (prod.lift s t)]
    (j : D ⟶ Y) [IsOpenImmersion j] (f : D ⟶ Z) (i : W ⟶ D) [IsOpenImmersion i]
    (dense : ∀ (C : Scheme) (e : C ⟶ D) [IsClosedImmersion e],
      (∃ k : W ⟶ C, k ≫ e = i) → IsIso e)
    (a : W ⟶ G), a ≫ s = i ≫ j → a ≫ t = i ≫ f → IsOpenImmersion f := by sorry
end OMA.S_mo_188171
