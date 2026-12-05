import Mathlib

/-!
# Row scaling and exponentials of diagonal matrices
The question asks how row scaling changes the matrix exponential. For a
real diagonal matrix with diagonal entries aᵢ and row scales rᵢ, the
result is diagonal with entries (exp aᵢ) ^ rᵢ.

Source: https://mathoverflow.net/questions/272981
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_272981

theorem main : ∀ (n : ℕ) (r a : Fin n → ℝ),
    NormedSpace.exp (Matrix.diagonal r * Matrix.diagonal a) =
      Matrix.diagonal (fun i => Real.rpow (Real.exp (a i)) (r i)) := by sorry

end OMA.S_mo_272981