import Mathlib

/-!
# A number theoretic unlikely intersection phenomenon

Source: https://mathoverflow.net/questions/375913
Credit: @bry789123-star

In the setting of the post (`k ≥ 3`, `n` a square-free positive integer, `ω(n)` the
number of prime divisors of `n`) the post uses the count: there are exactly `k^ω(n)`
tuples `(n_1, ..., n_k)` of natural numbers with `n = n_1 ⋯ n_k`. That count is what is
stated here. The post's actual question (a uniform bound for the number of pairs
`(u, v)` whose residue `u v^{-1}` mod `n` matches such a tuple) is not what is stated.
-/

namespace OMA.S_mo_375913

theorem main : ∀ (k n : ℕ), 3 ≤ k → 0 < n → Squarefree n →
    Set.ncard {f : Fin k → ℕ | ∏ i, f i = n} = k ^ n.primeFactors.card := by
  sorry

end OMA.S_mo_375913
