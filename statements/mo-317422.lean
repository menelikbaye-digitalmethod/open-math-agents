import Mathlib

/-!
# Rings that fail to satisfy the strong rank condition

Source: https://mathoverflow.net/questions/317422

A ring `R` satisfies the strong rank condition if for every `n` there is no right
`R`-module monomorphism `R^(n+1) → R^n`. The question asks whether there is a ring `R`
such that there is no right `R`-module monomorphism `R^2 → R`, but there is a right
`R`-module monomorphism `R^(n+1) → R^n` for some `n > 1`.

Right `R`-modules are modelled as modules over the opposite ring `Rᵐᵒᵖ`.
-/

namespace OMA.S_mo_317422

/-- There is an injective right `R`-module map `R^(n+1) → R^n`. -/
def RightMonoSucc (R : Type) [Ring R] (n : ℕ) : Prop :=
  ∃ f : (Fin (n + 1) → R) →ₗ[Rᵐᵒᵖ] (Fin n → R), Function.Injective f

theorem main : ∃ (R : Type) (_ : Ring R),
    ¬ RightMonoSucc R 1 ∧ ∃ n : ℕ, 1 < n ∧ RightMonoSucc R n := by
  sorry

end OMA.S_mo_317422
