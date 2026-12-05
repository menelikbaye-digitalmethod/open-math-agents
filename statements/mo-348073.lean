import Mathlib

/-! Source: https://mathoverflow.net/questions/348073 -/

namespace OMA.S_mo_348073

open Matrix

/-- No reversible transform of vectors can change each invertible matrix
action into addition of a fixed offset, even on nonzero vectors in
dimension two. Thus a uniform subtraction-and-inverse-transform rule of
the stated logarithmic form cannot solve arbitrary invertible systems. -/
theorem main :
    ∀ (B : Type) [AddCommGroup B],
      ¬ ∃ f : (Fin 2 → ℝ) → B, Function.Injective f ∧
        ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.det ≠ 0 →
          ∃ c : B, ∀ x : Fin 2 → ℝ, x ≠ 0 → f (A *ᵥ x) = f x + c := by sorry

end OMA.S_mo_348073
