import Mathlib

/-!
# Does $n \mid \sigma(n^2)$, if $q^k n^2$ is an odd perfect number?

Source: https://mathoverflow.net/questions/404849
Credit: @marbin2050

The source asks whether `n` divides the sum of the divisors of `n²` whenever
`q^k * n²` is an odd perfect number with special prime `q`.

We use the standard Euler-form convention for the source's special prime:
`q` is prime, `q ≡ k ≡ 1 (mod 4)`, and `q` is coprime to `n`.
-/

namespace OMA.S_mo_404849

theorem main : ∀ q k n : ℕ,
    Nat.Prime q → q % 4 = 1 → k % 4 = 1 → 0 < n → Nat.Coprime q n →
    Odd (q ^ k * n ^ 2) → Nat.Perfect (q ^ k * n ^ 2) →
    n ∣ ArithmeticFunction.sigma 1 (n ^ 2) := by
  sorry

end OMA.S_mo_404849
