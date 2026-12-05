import Mathlib

/-! # Maximal uniserial modules in local algebras
https://mathoverflow.net/questions/479068

Uniform dimension bound in Question 1, including modules not assumed finite.
-/
namespace OMA.S_mo_479068

theorem main : ∀ (K A M : Type*) [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A] [AddCommGroup M] [Module K M] [Module A M]
    [IsScalarTower K A M], (∀ P Q : Submodule A M, P ≤ Q ∨ Q ≤ P) →
    Module.Finite K M ∧ Module.finrank K M ≤ Module.finrank K A := by sorry
end OMA.S_mo_479068
