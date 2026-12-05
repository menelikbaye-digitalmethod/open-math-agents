import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Parity

/-!
# The product of all row-sum minus column-sum differences of a random 0-1 matrix

Source: https://mathoverflow.net/questions/228694
Credit: @yhay81

For an `n × n` matrix `M = (a_ij)` with entries in `{0, 1}`, the question defines
`X(M) = ∏_{i, j} (∑_k a_ik - ∑_k a_kj)`, the product over all pairs `(i, j)` of the `i`-th row
sum minus the `j`-th column sum, and takes `M` uniformly at random (each entry independently
`1` with probability `1/2`). It says that it is easy to see that `E(X) = 0` when `n` is odd.
That claim is stated here. Under the uniform distribution on the `2^(n^2)` matrices, `E(X)` is
the sum of `X(M)` over all matrices divided by `2^(n^2)`, so `E(X) = 0` says that this sum is
`0`. A matrix is a function `M : Fin n → Fin n → Bool`, with `a_ik = 1` when `M i k` holds.

Not stated here: the question's guess that `E(X) > 0` for even `n`, which is left open there.
-/

namespace OMA.S_mo_228694

theorem main :
    ∀ n : ℕ, Odd n →
      ∑ M : Fin n → Fin n → Bool, ∏ i : Fin n, ∏ j : Fin n,
        ((∑ k : Fin n, if M i k then (1 : ℤ) else 0) -
          ∑ k : Fin n, if M k j then (1 : ℤ) else 0) = 0 := by
  sorry

end OMA.S_mo_228694
