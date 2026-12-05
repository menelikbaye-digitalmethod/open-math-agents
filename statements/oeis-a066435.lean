import Mathlib

/-!
# A066435: least k with sigma(n+k) = sigma(n) + sigma(k)

Source: https://oeis.org/A066435
Credit: @jarrettbranch

A066435 gives conjectured values of `a(n)`, the least natural number `k` such that
`sigma(n+k) = sigma(n) + sigma(k)` if such `k` exists, and `0` otherwise:
`2, 1, 0, 5, 4, 2, 14, 2, 0, ...`. The entry records: *The values of a(3), a(9), a(15) and a(21)
listed above, namely 0, are conjectural. There is no natural number k < 10^6 satisfying the
"homomorphic condition" sigma(n+k)=sigma(n)+sigma(k) for n=3,9,15,21.*

Conventions:
* `sigma` is the sum of divisors `ArithmeticFunction.sigma 1`. "Natural number `k`" means `k ≥ 1`,
  as in the data (e.g. `a(2) = 1`). For `k = 0` the condition holds trivially, since `sigma(0) = 0`
  in Mathlib.
* `main` states the conjectured zeros: for `n = 3, 9, 15, 21` no `k ≥ 1` satisfies the condition.
-/

namespace OMA.S_oeis_a066435

/-- `k` satisfies the homomorphic condition for `n`: `sigma(n+k) = sigma(n) + sigma(k)`. -/
def Homomorphic (n k : ℕ) : Prop :=
  ArithmeticFunction.sigma 1 (n + k) = ArithmeticFunction.sigma 1 n + ArithmeticFunction.sigma 1 k

/-- OEIS A066435 conjecture: `a(3) = a(9) = a(15) = a(21) = 0`, i.e. for `n ∈ {3, 9, 15, 21}` there
is no natural number `k ≥ 1` with `sigma(n+k) = sigma(n) + sigma(k)`. -/
theorem main : ∀ n ∈ ({3, 9, 15, 21} : Finset ℕ), ¬ ∃ k : ℕ, 1 ≤ k ∧ Homomorphic n k := by
  sorry

end OMA.S_oeis_a066435
