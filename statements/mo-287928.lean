import Mathlib

/-!
# Estimating a repeated eigenvalue of a real symmetric matrix

MathOverflow question 287928 asks for an optimality criterion for averaging two
nearby measured eigenvalues. We use the squared Frobenius distance proposed in
the discussion. Work in an orthonormal eigenbasis of the observed symmetric
matrix, ordering its closest eigenvalue pair first. Every real symmetric matrix
with a repeated eigenvalue has the form μI + (ν−μ)wwᵀ for some real unit vector
w, by the spectral theorem. This includes scalar matrices when μ = ν.
Frobenius distance is invariant under orthogonal changes of basis.

The proposed estimate replaces the closest pair by their mean and keeps the
third eigenvalue. It minimizes distance over the repeated eigenvalue, the third
eigenvalue, and its unit eigenvector. The statement also gives the minimum.

Question and proposed criterion: https://mathoverflow.net/questions/287928
Federico Poloni's answer: https://mathoverflow.net/a/290155
Credit: @edjez
-/

namespace OMA.S_mo_287928

/-- Squared Frobenius distance, expressed in the observed matrix's orthonormal
eigenbasis. The vector w gives the direction of the distinguished eigenvalue ν. -/
def errorSq (values : Fin 3 → ℝ) (μ ν : ℝ) (w : Fin 3 → ℝ) : ℝ :=
  let candidate : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.diagonal (fun _ => μ) + (ν-μ) • Matrix.vecMulVec w w
  ∑ i, ∑ j, (Matrix.diagonal values i j - candidate i j) ^ 2

theorem main : ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian) (σ : Equiv.Perm (Fin 3)),
    let a := hA.eigenvalues (σ 0)
    let b := hA.eigenvalues (σ 1)
    let c := hA.eigenvalues (σ 2)
    (a-b)^2 ≤ (a-c)^2 → (a-b)^2 ≤ (b-c)^2 →
      errorSq ![a,b,c] ((a+b)/2) c ![0,0,1] = (a-b)^2/2 ∧
      ∀ (μ ν : ℝ) (w : Fin 3 → ℝ), (∑ i, w i ^ 2) = 1 →
        (a-b)^2/2 ≤ errorSq ![a,b,c] μ ν w := by
  sorry

end OMA.S_mo_287928
