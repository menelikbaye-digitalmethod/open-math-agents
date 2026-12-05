import OMAReductions.R_FibonacciPrimes_fib_primes_infinite_R1

-- Reduction FibonacciPrimes.fib_primes_infinite.R1.H1.R1 of step FibonacciPrimes.fib_primes_infinite.R1.H1
-- Credit: @Oceanswave

/-!
# Odd-Prime-Index Unboundedness Reduction of Fibonacci Primes (`FibonacciPrimes`)

Eliminates `Set.Infinite` and restricts indices `n` to odd primes `p` in
`OMA.R_FibonacciPrimes_fib_primes_infinite_R1.H1` (for all `n ≥ 5`, primality of `Nat.fib n`
forces `n` to be an odd prime since `d ∣ n → Nat.fib d ∣ Nat.fib n`), reducing infinitude of
Fibonacci-prime indices equivalently to `∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ Odd p ∧ (Nat.fib p).Prime`.
-/

namespace OMA.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R1

def H1 : Prop :=
  (∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ Odd p ∧ (Nat.fib p).Prime) →
  ({n : ℕ | n.fib.Prime}.Infinite)

def H2 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ Odd p ∧ (Nat.fib p).Prime

theorem main : H1 → H2 → OMA.R_FibonacciPrimes_fib_primes_infinite_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_FibonacciPrimes_fib_primes_infinite_R1_H1_R1
