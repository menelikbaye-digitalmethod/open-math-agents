import Mathlib

/-!
# Bounding sum of first singular values squared for Kronecker sum of traceless matrices

Source: https://mathoverflow.net/questions/89880
Credit: @MBMMurad

The question: "Let A and B be 4×4 traceless matrices with Hilbert-Schmidt norms summing up to 1/4,
i.e. Tr[A] = Tr[B] = 0, Tr[A†A + B†B] = 1/4. Let C be their Kronecker sum, i.e.
C = A ⊗ I₄ + I₄ ⊗ B [...]. Is it true that the sum of its two largest singular values squared is
bounded from above by 1/2, i.e. σ₁²(C) + σ₂²(C) ≤ 1/2?" (This is the simplest nontrivial case of a
more general conjecture of the asker.) No answer has been posted; a comment withdraws a wrong
counterexample that used 3×3 matrices.

Formalization notes:
* Complex matrices (the question writes `A†`). `C = A ⊗ₖ 1 + 1 ⊗ₖ B` is indexed by `Fin 4 × Fin 4`.
* The `σᵢ²` are the eigenvalues of `C†C`, and by Ky Fan's maximum principle
  `σ₁² + σ₂² = max {‖Cu‖² + ‖Cv‖² : u, v orthonormal}`. `main` states the bound for every
  orthonormal pair `u, v`, which is equivalent; `‖w‖² = Re (star w ⬝ᵥ w)`.
-/

namespace OMA.S_mo_89880

open scoped Kronecker

/-- The Kronecker sum `A ⊗ I + I ⊗ B`. -/
def kroneckerSum (A B : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  A ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ) + (1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ B

/-- The squared Euclidean norm `‖w‖²`. -/
def normSq (w : Fin 4 × Fin 4 → ℂ) : ℝ := (dotProduct (star w) w).re

/-- For traceless `4 × 4` matrices with `Tr (A†A + B†B) = 1/4`, `σ₁²(C) + σ₂²(C) ≤ 1/2` for the
Kronecker sum `C`. -/
theorem main : ∀ A B : Matrix (Fin 4) (Fin 4) ℂ, A.trace = 0 → B.trace = 0 →
    (A.conjTranspose * A + B.conjTranspose * B).trace = 1 / 4 →
    ∀ u v : Fin 4 × Fin 4 → ℂ, dotProduct (star u) u = 1 → dotProduct (star v) v = 1 →
      dotProduct (star u) v = 0 →
        normSq ((kroneckerSum A B).mulVec u) + normSq ((kroneckerSum A B).mulVec v) ≤ 1 / 2 := by
  sorry

end OMA.S_mo_89880
