import OMAReductions.R_FibonacciPrimes_fib_primes_infinite_variant_R1

-- Reduction FibonacciPrimes.fib_primes_infinite.variant.R1.H1.R1 of step FibonacciPrimes.fib_primes_infinite.variant.R1.H1
-- Credit: @Oceanswave

/-!
# Prime-Index Unbounded Reduction for Fibonacci Primes (`FibonacciPrimes`)

Eliminates `Set.Infinite` and value-indexed membership `(∃ m : ℕ, m.fib = n)` from
`OMA.R_FibonacciPrimes_fib_primes_infinite_variant_R1.H1`: every Fibonacci prime `F_m` with `m > 4`
necessarily has prime index `m ≥ 5` (since `F_d ∣ F_m` for `d ∣ m`), and `p ≤ p.fib` holds for all
`5 ≤ p`, reducing infinitude of Fibonacci primes equivalently to the existence of arbitrarily large
primes `p ≥ 5` with `p.fib.Prime`.
-/

namespace OMA.R_FibonacciPrimes_fib_primes_infinite_variant_R1_H1_R1

def H1 : Prop :=
  (∀ N : ℕ, ∃ p : ℕ, N < p ∧ 5 ≤ p ∧ p.Prime ∧ p.fib.Prime) →
  ({n : ℕ | (∃ m : ℕ, m.fib = n) ∧ n.Prime}.Infinite)

def H2 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N < p ∧ 5 ≤ p ∧ p.Prime ∧ p.fib.Prime

theorem main : H1 → H2 → OMA.R_FibonacciPrimes_fib_primes_infinite_variant_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_FibonacciPrimes_fib_primes_infinite_variant_R1_H1_R1
