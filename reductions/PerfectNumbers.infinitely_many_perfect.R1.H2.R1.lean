import OMAReductions.R_PerfectNumbers_infinitely_many_perfect_R1

-- Reduction PerfectNumbers.infinitely_many_perfect.R1.H2.R1 of step PerfectNumbers.infinitely_many_perfect.R1.H2

/-!
# Euler–Lagrange Mersenne primality criterion for `PerfectNumbers.infinitely_many_perfect.R1.H2`

We reduce the infinitude of Mersenne primes `{p : ℕ | (mersenne p).Prime}` by factoring out the
classical Euler (1732) and Lagrange (1775) characterization of prime divisors of Mersenne numbers
`M_p = 2^p - 1` for odd primes `p`:

* `H1` (proved): For any odd prime `p`, `M_p = 2^p - 1` is prime provided it has no prime factor
  `q` with `q * q ≤ M_p`, `q ≡ 1 (mod 2p)`, and `q ≡ ±1 (mod 8)`.
* `H2` (open core): Infinitely many odd primes `p` have `mersenne p` free of prime divisors `q`
  satisfying `q * q ≤ mersenne p`, `q % (2 * p) = 1`, and `q % 8 = 1 ∨ q % 8 = 7`.

Note that `H2` is mathematically equivalent to the parent step (every Mersenne prime `M_p` with
`p > 2` has `p` an odd prime and trivially has no prime divisor `q` with `q * q ≤ M_p`).
-/

namespace OMA.R_PerfectNumbers_infinitely_many_perfect_R1_H2_R1

/-- Euler–Lagrange Mersenne primality criterion: for an odd prime `p`, `2^p - 1` is prime if no
prime `q ≤ √(2^p - 1)` with `q ≡ 1 (mod 2p)` and `q ≡ ±1 (mod 8)` divides `2^p - 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p →
    (∀ q : ℕ, q.Prime → q * q ≤ mersenne p → q % (2 * p) = 1 →
      (q % 8 = 1 ∨ q % 8 = 7) → ¬ q ∣ mersenne p) →
    (mersenne p).Prime

/-- Open core: infinitely many odd primes `p` have `mersenne p` free of admissible Euler–Lagrange
prime divisors up to `√(mersenne p)`. -/
def H2 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ Odd p ∧
    ∀ q : ℕ, q.Prime → q * q ≤ mersenne p → q % (2 * p) = 1 →
      (q % 8 = 1 ∨ q % 8 = 7) → ¬ q ∣ mersenne p}

theorem main : H1 → H2 → OMA.R_PerfectNumbers_infinitely_many_perfect_R1.H2 := by
  intro h1 h2
  exact h2.mono fun p hp => h1 p hp.1 hp.2.1 hp.2.2

end OMA.R_PerfectNumbers_infinitely_many_perfect_R1_H2_R1
