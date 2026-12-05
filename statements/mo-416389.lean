import Mathlib

/-!
# Polignac's conjecture

Source: https://mathoverflow.net/questions/416389
-- Credit: @max-otc

Polignac's conjecture: for every positive even integer `k`, there are infinitely many
pairs of consecutive primes `p < q` with `q - p = k`, i.e. infinitely many prime gaps of size `k`.

Conventions: consecutive primes `p` and `p + k` means both are prime and no prime lies
strictly between them. The statement is that the set of such `p` is infinite.
-/

namespace OMA.S_mo_416389

theorem main : ∀ k : ℕ, 0 < k → Even k →
    Set.Infinite {p : ℕ | p.Prime ∧ (p + k).Prime ∧
      ∀ m : ℕ, p < m → m < p + k → ¬ m.Prime} := by
  sorry

end OMA.S_mo_416389
