import OMAStatements.S_mo_496795
import Mathlib
open CategoryTheory Simplicial MonoidalCategory MonoidalClosed
open scoped Simplicial

theorem OMA.solution : type_of% @OMA.S_mo_496795.main := by
  intro X n k
  let H := (SSet.horn n k).toSSet
  let D := SSet.stdSimplex.obj (SimplexCategory.mk n)
  let i : H ⟶ D := (SSet.horn n k).ι
  refine ⟨{ obj := fun m => {x | ∃ f : D ⊗ SSet.stdSimplex.obj m.unop ⟶ X,
    SSet.yonedaEquiv (curry (i ▷ SSet.stdSimplex.obj m.unop ≫ f)) = x}
            map := ?_ }, ?_⟩
  · intro a b α x hx
    obtain ⟨f, rfl⟩ := hx
    refine ⟨D ◁ SSet.stdSimplex.map α.unop ≫ f, ?_⟩
    change SSet.yonedaEquiv (curry (i ▷ SSet.stdSimplex.obj b.unop ≫
      (D ◁ SSet.stdSimplex.map α.unop ≫ f))) =
      SSet.yonedaEquiv (SSet.stdSimplex.map α.unop ≫
        curry (i ▷ SSet.stdSimplex.obj a.unop ≫ f))
    apply congrArg SSet.yonedaEquiv
    apply uncurry_injective
    simp only [uncurry_natural_left, uncurry_curry]
    rw [← Category.assoc, ← whisker_exchange, Category.assoc]
  · intro m h
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨f, curry_injective (SSet.yonedaEquiv.injective hf)⟩
    · rintro ⟨f, rfl⟩
      exact ⟨f, rfl⟩
