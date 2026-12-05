import Mathlib

/-! Source: https://mathoverflow.net/questions/482387 -/

namespace OMA.S_mo_482387

/-- The standard two-dimensional representation of the Chevalley Lie algebra of type A₁ over ℂ is irreducible, while its image consists of traceless matrices and is therefore proper. -/
theorem main :     (∀ W : Submodule ℂ (Fin 2 → ℂ),
      (∀ A : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ, ∀ v ∈ W,
        A.val.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    ¬ Function.Surjective
      (fun A : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ => Matrix.toLin' A.val) := by sorry

end OMA.S_mo_482387
