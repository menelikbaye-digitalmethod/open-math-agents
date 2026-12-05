import Mathlib

/-!
# A cofiltered diagram of path-connected spaces with empty homotopy limit

Source: https://mathoverflow.net/questions/223124 (user82577, 2015-11-09; CC BY-SA).
Credit: @Toolbloxindex

Is it possible to have a filtered category $J$, a functor $F: J^\mathrm{op} \to \mathrm{Spaces}$ such that $F(i)$ is path connected for all $i$ and such that $\mathrm{holim} F = \emptyset$?
The claim is that such a diagram exists.

Conventions: The small indexing category is bundled as `Cat`, with objects, morphisms and
the underlying types of the spaces in a common universe. `IsFiltered` requires a nonempty
index category. `TopCat` supplies topological spaces and continuous maps, and
`PathConnectedSpace` requires each space to be nonempty and every pair of points to be
joined by a path. For a diagram indexed by $I = J^\mathrm{op}$, the vertices of the
Bousfield–Kan homotopy limit are the natural families of simplicial maps from the nerve
of each slice $I/i$ to the singular complex of $F(i)$. Mathlib supplies `Over`,
`Over.map`, `nerveFunctor` and `TopCat.toSSet` for this construction.
`IsEmpty` of the vertex type expresses emptiness of the homotopy limit.

Not stated here: The countable-index observation and the proposed construction in the question comment.
-/

namespace OMA.S_mo_223124

open CategoryTheory

universe u

/-- Vertices of the Bousfield–Kan homotopy limit of a diagram of singular complexes.
The compatibility condition uses postcomposition in the slice categories. -/
def homotopyLimitPoints {I : Type u} [SmallCategory I] (F : I ⥤ TopCat.{u}) : Type u :=
  let singular := F ⋙ TopCat.toSSet
  { app : ∀ i : I, nerve (Over i) ⟶ singular.obj i //
    ∀ ⦃i j : I⦄ (f : i ⟶ j),
      nerveFunctor.map
        (Cat.Hom.ofFunctor (C := Cat.of (Over i)) (D := Cat.of (Over j)) (Over.map f)) ≫
          app j = app i ≫ singular.map f }

theorem main :
    ∃ (J : Cat.{u, u}), IsFiltered J ∧
      ∃ (F : Jᵒᵖ ⥤ TopCat.{u}),
        (∀ i : Jᵒᵖ, PathConnectedSpace (F.obj i)) ∧ IsEmpty (homotopyLimitPoints F) := by
  sorry

end OMA.S_mo_223124
