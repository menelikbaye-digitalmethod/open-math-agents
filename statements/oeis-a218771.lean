import Mathlib

/-!
# A218771: Primes of the form p^2 + 3pq + q^2 with p and q prime.

Source: https://oeis.org/A218771
Credit: @chmillera-hub

The entry records that a conjecture of Zhi-Wei Sun related to A218754 implies that this
sequence is infinite. The statement below is that infinitude.

The first terms are `31 = 2 ^ 2 + 3 * 2 * 3 + 3 ^ 2` and `59 = 2 ^ 2 + 3 * 2 * 5 + 5 ^ 2`.
-/

namespace OMA.S_oeis_a218771

/-- There are infinitely many primes of the form `p ^ 2 + 3 * p * q + q ^ 2` with `p` and `q`
prime. -/
theorem main : {r : ℕ | r.Prime ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
    r = p ^ 2 + 3 * p * q + q ^ 2}.Infinite := by
  sorry

end OMA.S_oeis_a218771
