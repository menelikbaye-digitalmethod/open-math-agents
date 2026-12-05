import Mathlib

/-! Source: https://mathoverflow.net/questions/470992 -/

namespace OMA.S_mo_470992

/-- An arbitrary complete embedding need not factor the embedding induced by a composite of projections. -/
theorem main : ∃ (p : Fin 3 → Bool) (q : Fin 3 → Fin 3)
      (j : CompleteLatticeHom (Set Bool) (Set (Fin 3))),
    Function.Surjective p ∧ Function.Surjective q ∧ Function.Injective j ∧
    ¬ ∃ k : CompleteLatticeHom (Set (Fin 3)) (Set (Fin 3)),
      Function.Injective k ∧
      ∀ S : Set Bool, k (j S) = (p ∘ q) ⁻¹' S := by sorry

end OMA.S_mo_470992
