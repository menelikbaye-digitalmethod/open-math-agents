import Mathlib

namespace OMA.S_mo_166246

theorem main :
    ∃ (D : CategoryTheory.Functor (Opposite SimplexCategory) SimplexCategory)
      (hobj : ∀ n : ℕ, D.obj (Opposite.op (SimplexCategory.mk n)) = SimplexCategory.mk (n + 1)),
      Function.Injective D.obj ∧
      CategoryTheory.Functor.Faithful D ∧
      (∀ (n : ℕ) (i : Fin (n + 1)),
        CategoryTheory.CategoryStruct.comp
          (CategoryTheory.eqToHom (hobj n).symm)
          (CategoryTheory.CategoryStruct.comp
            (D.map (Opposite.op (SimplexCategory.σ i)))
            (CategoryTheory.eqToHom (hobj (n + 1)))) =
          SimplexCategory.δ (n := n + 1) i.succ.castSucc) ∧
      (∀ (n : ℕ) (i : Fin (n + 2)),
        CategoryTheory.CategoryStruct.comp
          (CategoryTheory.eqToHom (hobj (n + 1)).symm)
          (CategoryTheory.CategoryStruct.comp
            (D.map (Opposite.op (SimplexCategory.δ i)))
            (CategoryTheory.eqToHom (hobj n))) =
          SimplexCategory.σ (n := n + 1) i) := by
  sorry

end OMA.S_mo_166246
