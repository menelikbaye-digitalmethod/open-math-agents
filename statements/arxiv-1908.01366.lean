import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Limits.Presheaf

/-!
Douteau, Stratified Homotopy Theory, Proposition 9.1.3.
https://arxiv.org/abs/1908.01366

The proposition labelled AlphaAdjonction. For a map of posets,
postcomposition with its nerve is left adjoint to pullback of
filtered simplicial sets along the same nerve map.
-/

open CategoryTheory

namespace OMA.S_arxiv_1908_01366

universe u

theorem main : ∀ {P Q : Type u} [PartialOrder P] [PartialOrder Q] (α : P →o Q),
    Nonempty (Over.map (nerveMap α.toFunctor) ⊣ Over.pullback (nerveMap α.toFunctor)) := by
  sorry

end OMA.S_arxiv_1908_01366
