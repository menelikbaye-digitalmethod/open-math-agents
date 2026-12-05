import OMAStatements.S_mo_59786
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_59786.main := by
  intro C inst
  dsimp only
  let e : (nerve C).obj (Opposite.op (SimplexCategory.mk 0)) ≃ C :=
    { toFun := fun F => F.obj 0
      invFun := ComposableArrows.mk₀
      left_inv := fun F => ComposableArrows.ext₀ rfl
      right_inv := fun _ => rfl }
  refine ⟨⟨e⟩, ?_⟩
  intro h hX
  obtain ⟨X, hx⟩ := hX
  obtain ⟨f⟩ := hx 0
  exact h ((small_congr (f.trans e)).mp inferInstance)
