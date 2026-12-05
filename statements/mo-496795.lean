import Mathlib
/-! # Space of fillable horns of a simplicial set
https://mathoverflow.net/questions/496795 -/
open CategoryTheory Simplicial MonoidalCategory MonoidalClosed
open scoped Simplicial
namespace OMA.S_mo_496795
universe u
/-- The simplicial subset of the horn mapping simplicial set consisting exactly of extendible families of horns. -/
theorem main : ∀ (X : SSet.{u}) (n : ℕ) (k : Fin (n + 1)),
    ∃ F : ((ihom (SSet.horn n k).toSSet).obj X).Subcomplex,
      ∀ (m : SimplexCategory) (h : (SSet.horn n k).toSSet ⊗ SSet.stdSimplex.obj m ⟶ X),
        SSet.yonedaEquiv (curry h) ∈ F.obj (Opposite.op m) ↔
          ∃ f : Δ[n] ⊗ SSet.stdSimplex.obj m ⟶ X,
            (SSet.horn n k).ι ▷ SSet.stdSimplex.obj m ≫ f = h := by
  sorry
end OMA.S_mo_496795
