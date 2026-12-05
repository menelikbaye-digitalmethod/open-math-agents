import Mathlib

/-!
# Gluing two open chart isomorphisms

Peter Crooks and Markus Röser, *Hessenberg varieties and Poisson slices*,
Lemma 4.16.
https://arxiv.org/abs/2005.00874

The two open unions are represented by their schemes X and Y, with U and V
the respective covers by two opens. The gluing map f restricts on each
source chart to the given isomorphism onto its target chart. Irreducibility,
reducedness, and separatedness supply the variety hypotheses used in the proof.
-/

namespace OMA.S_arxiv_2005_00874

open AlgebraicGeometry CategoryTheory TopologicalSpace

theorem main : ∀ {X Y : Scheme} [X.IsSeparated] [IrreducibleSpace X]
    [IrreducibleSpace Y] [IsReduced Y] (f : X ⟶ Y) (U : Bool → X.Opens)
    (V : Bool → Y.Opens), IsOpenCover U → IsOpenCover V →
    (∀ i, (U i : Set X).Nonempty) →
    ∀ (e : ∀ i, (U i).toScheme ≅ (V i).toScheme),
    (∀ i, (U i).ι ≫ f = (e i).hom ≫ (V i).ι) → IsIso f := by
  sorry

end OMA.S_arxiv_2005_00874
