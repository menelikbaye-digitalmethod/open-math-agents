import Mathlib

/-!
# A066437: maximum of the phi/sigma tug-of-war sequence with seed n

Source: https://oeis.org/A066437
Credit: @jarrettbranch

The "phi/sigma tug-of-war sequence with seed `n`" is `T(n,1) = phi(n)`, `T(n,2) = sigma(phi(n))`,
`T(n,3) = phi(sigma(phi(n)))`, ..., with `T(n,k) = phi(T(n,k-1))` for odd `k` and
`T(n,k) = sigma(T(n,k-1))` for even `k`. Then `a(n) = max_k T(n,k)` (offset 1). The entry records:
*Conjecture: a(n) is always finite; i.e. the sequence {T(n,k)} is eventually periodic for every n.*

Conventions:
* `phi` is Euler's totient `Nat.totient` and `sigma` is the sum of divisors
  `ArithmeticFunction.sigma 1`.
* `a(n)` is finite exactly when the natural numbers `T(n,k)`, `k ≥ 1`, are bounded. `main` states
  this for every `n ≥ 1`. A bounded sequence of this kind is also eventually periodic, because
  `T(n,k+2)` depends only on `T(n,k)` and the parity of `k`, which is the second form of the
  conjecture.
-/

namespace OMA.S_oeis_a066437

/-- `tug n k = T(n,k)` for `k ≥ 1`: start with `phi n`, then alternate `sigma` (even `k`) and `phi`
(odd `k`). The value at `k = 0` is the seed `n` and is not part of the sequence. -/
def tug (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => if Even (k + 1) then ArithmeticFunction.sigma 1 (tug n k) else Nat.totient (tug n k)

/-- OEIS A066437 conjecture: for every seed `n ≥ 1` the tug-of-war sequence `T(n,k)`, `k ≥ 1`, is
bounded, i.e. `a(n) = max_k T(n,k)` is finite. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ B : ℕ, ∀ k : ℕ, 1 ≤ k → tug n k ≤ B := by
  sorry

end OMA.S_oeis_a066437
