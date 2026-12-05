import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# On the linear transformation between matrix spaces

Source: https://mathoverflow.net/questions/133807

Does containment under independent left and right rectangular factors imply
containment under congruence for complex symmetric matrix subspaces?
-/
namespace OMA.S_mo_133807

theorem main :
    ∀ (n m : ℕ)
      (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
      (T : Submodule ℂ (Matrix (Fin m) (Fin m) ℂ)),
    (∀ M ∈ S, M.IsSymm) → (∀ N ∈ T, N.IsSymm) →
    (∃ (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin m) ℂ),
      ∀ N ∈ T, ∃ M ∈ S, A * M * B = N) →
    ∃ C : Matrix (Fin m) (Fin n) ℂ,
      ∀ N ∈ T, ∃ M ∈ S, C * M * C.transpose = N := by sorry

end OMA.S_mo_133807
