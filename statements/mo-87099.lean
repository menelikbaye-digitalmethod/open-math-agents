import Mathlib

/-!
# The nonzero eigenvalues of C Cᵀ and of AᵀA BᵀB agree when C = A Bᵀ

Title of the post: 'Singular vectors of $AB^{\top} $ versus $B^{\top} A$'.

Source: https://mathoverflow.net/questions/87099

The posing sentences, quoted from the post (TeX as posted):

'Let $A$ and $B$ be matrices of dimensions $d \times n$. Let $C = AB^{\top}$.'

'Let $\sigma(D)$ be the non-zero eigenvalues of a square matrix $D$ and let $s(C)$ be the non-zero singular
values of a matrix $C$. We know that if $C = AB^{\top}$, then: $s^2(C) = \sigma(C C^{\top}) = \sigma(AB^{\top} B
A^{\top}) = \sigma(A^{\top} A B^{\top} B)$'

Reading choices.
* A and B are real d × n matrices (the post's matrices have real entries), so C = A Bᵀ is d × d.
* σ(D), the non-zero eigenvalues of D, is read with multiplicities. 'σ(C Cᵀ) = σ(AᵀA BᵀB)' for the d × d matrix
  C Cᵀ and the n × n matrix AᵀA BᵀB is stated as the identity X^n · charpoly (C Cᵀ) = X^d · charpoly (AᵀA BᵀB),
  which says exactly that the two characteristic polynomials agree after removing the factors X; it is also
  stated in the form: a nonzero real μ is a root of one characteristic polynomial iff it is a root of the other.
* The middle term of the chain is the matrix identity C Cᵀ = A Bᵀ B Aᵀ, also stated. The first equality,
  s²(C) = σ(C Cᵀ), is the definition of singular values and is not formalized.
* The post's questions (recovering singular vectors of C, and the uniqueness question of its second edit) are not
  formalized.

When this statement was written the page had one answer, not used here.
-/

open Matrix

namespace OMA.S_mo_87099

theorem main : ∀ (d n : ℕ) (A B : Matrix (Fin d) (Fin n) ℝ),
    (A * Bᵀ) * (A * Bᵀ)ᵀ = A * Bᵀ * B * Aᵀ ∧
    Polynomial.X ^ n * ((A * Bᵀ) * (A * Bᵀ)ᵀ).charpoly = Polynomial.X ^ d * (Aᵀ * A * (Bᵀ * B)).charpoly ∧
    ∀ μ : ℝ, μ ≠ 0 →
      (((A * Bᵀ) * (A * Bᵀ)ᵀ).charpoly.IsRoot μ ↔ (Aᵀ * A * (Bᵀ * B)).charpoly.IsRoot μ) := by
  sorry

end OMA.S_mo_87099
