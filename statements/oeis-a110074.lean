import Mathlib

/-!
# OEIS A110074: numbers n such that sigma(n) = 2n - 3 phi(phi(n))

Source: https://oeis.org/A110074
Credit: Sudharsan Rajendiran

A110074 lists the numbers `n` such that `sigma(n) = 2n - 3 phi(phi(n))`. Every prime of the form
`2^k 3^j + 1` (`k, j ≥ 1`) is a term. The entry (Farideh Firoozbakht) conjectures that the
sequence is infinite and that `369` is the only composite term, checked up to `1.5 * 10^9`. We
state the precise second claim: a composite number `n` satisfies the equation if and only if
`n = 369`.

Conventions: the equation is taken in `ℤ` to avoid truncated subtraction; `sigma(n)` is
`ArithmeticFunction.sigma 1 n` and `phi` is `Nat.totient`; composite means `1 < n` and not prime.
-/

namespace OMA.S_oeis_a110074

/-- `n` satisfies `sigma(n) = 2n - 3 phi(phi(n))`. -/
def P (n : ℕ) : Prop :=
  (ArithmeticFunction.sigma 1 n : ℤ) = 2 * (n : ℤ) - 3 * (Nat.totient (Nat.totient n) : ℤ)

theorem main : ∀ n : ℕ, 1 < n → ¬ n.Prime → (P n ↔ n = 369) := by
  sorry

end OMA.S_oeis_a110074
