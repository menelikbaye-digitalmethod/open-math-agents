import Mathlib

/-!
# Eigendecomposition after a rank-one Hadamard product

Source: https://mathoverflow.net/questions/275697
Credit: @marcusbuffett

From the given eigenbasis U and eigenvalues λ form the matrix C obtained by
scaling the rows of U by x and the columns by the square roots of λ.
The eigenvalues of the Hadamard product are the eigenvalues of CᵀC with
multiplicity. Its orthonormal eigenvectors are the left singular vectors
of C, paired with the squared singular values, including zeros.
-/

namespace OMA.S_mo_275697

open Matrix

theorem main : ∀ (n : ℕ) (Y U : Matrix (Fin n) (Fin n) ℝ) (x l : Fin n → ℝ),
    Y.PosDef → U.transpose * U = 1 → (∀ i, 0 < l i) →
    Y = U * diagonal l * U.transpose →
    let C := diagonal x * U * diagonal (fun i => Real.sqrt (l i))
    let X := Y.hadamard (fun i j => x i * x j)
    X.charpoly = (C.transpose * C).charpoly ∧
      ∀ (V W : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ),
        V.transpose * V = 1 → W.transpose * W = 1 → (∀ i, 0 ≤ s i) →
        C = V * diagonal s * W.transpose →
        X = V * diagonal (fun i => (s i)^2) * V.transpose := by sorry

end OMA.S_mo_275697
