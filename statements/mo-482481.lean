import Mathlib

/-!
# The eigenvalues of `ad_A` are the pairwise differences of the eigenvalues of `A`

Source: https://mathoverflow.net/questions/482481

For a square matrix `A` over a field `F`, the question considers `ad_A(X) = [A, X] = A X - X A`
on the space of `n × n` matrices and recalls the classical fact that if the characteristic
polynomial of `A` is `∏ i, (x - λ i)`, then the characteristic polynomial of `ad_A` is
`∏ i, ∏ j, (x - (λ i - λ j))`. We state exactly that fact, with the roots `λ i` allowed to live
in any field extension `K` of `F` (take `K = F` when the roots are already in `F`): the operator
`ad_A` is written as left multiplication by `A` minus right multiplication by `A`.
-/

namespace OMA.S_mo_482481

theorem main : ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (n : ℕ)
    (A : Matrix (Fin n) (Fin n) F) (ev : Fin n → K),
    A.charpoly.map (algebraMap F K) = ∏ i, (Polynomial.X - Polynomial.C (ev i)) →
    (LinearMap.mulLeft F A - LinearMap.mulRight F A).charpoly.map (algebraMap F K)
      = ∏ i, ∏ j, (Polynomial.X - Polynomial.C (ev i - ev j)) := by
  sorry

end OMA.S_mo_482481
