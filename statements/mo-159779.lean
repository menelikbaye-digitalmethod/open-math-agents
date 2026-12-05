import Mathlib

/-!
# The eigenvalues of [[A, B], [B, A]] are those of A + B together with those of A - B

Title of the post: 'Separating the eigenvalues of a Hermitian matrix with a special block structure'.

Source: https://mathoverflow.net/questions/159779

The posing sentence, quoted from the post (TeX as posted):

'I already know that if $K=\begin{pmatrix} A&B \\B & A \end{pmatrix}$ (notice that no restriction is required on
$A$ or $B$) the e-values of $K$ is the union of the e-values of $A+B$ and $A-B$.'

Reading choices.
* A and B are arbitrary complex n × n matrices (the post works in $\mathbb{C}^{2n \times 2n}$ and says no
  restriction is needed), and K is the block matrix `Matrix.fromBlocks A B B A`.
* The eigenvalues of a complex square matrix are the roots of its characteristic polynomial. 'The e-values of K
  is the union of the e-values of A+B and A-B' is stated in two forms: with multiplicities, as the factorization
  charpoly K = charpoly (A + B) · charpoly (A - B), and as sets: μ is a root of charpoly K exactly when it is a
  root of charpoly (A + B) or of charpoly (A - B).
* The post's question (an analogous description for $J=\begin{pmatrix} A&B \\\bar{B} & A \end{pmatrix}$ with A real
  diagonal and B complex symmetric, or for its variant) is open-ended and not formalized.

When this statement was written the page had no answers.
-/

namespace OMA.S_mo_159779

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ),
    (Matrix.fromBlocks A B B A).charpoly = (A + B).charpoly * (A - B).charpoly ∧
    ∀ μ : ℂ, (Matrix.fromBlocks A B B A).charpoly.IsRoot μ ↔
      (A + B).charpoly.IsRoot μ ∨ (A - B).charpoly.IsRoot μ := by
  sorry

end OMA.S_mo_159779
