import OMAReductions.R_WallSunSun_infinite_isWallSunSunPrime_R1

-- Reduction WallSunSun.infinite_isWallSunSunPrime.R1.H1.R1 of step WallSunSun.infinite_isWallSunSunPrime.R1.H1
-- Credit: @Oceanswave

/-!
# Half-Factorial Fibonacci–Lucas Splitting for Wall–Sun–Sun Primes (`WallSunSun`)

For every `n ≥ 2`, `n.factorial` is even (`n! = 2 * m` with `m = n! / 2 ≥ 1`), and
`Nat.fib (2 * m) = Nat.fib m * (Nat.fib (m - 1) + Nat.fib (m + 1))`. Since `gcd(F_m, F_{m-1} + F_{m+1}) ∣ 2`
and every prime `p > n ≥ 2` is odd, `p ^ 2 ∣ Nat.fib n.factorial` splits equivalently into the
halved-index divisibility `p ^ 2 ∣ Nat.fib (n! / 2) ∨ p ^ 2 ∣ Nat.fib (n! / 2 - 1) + Nat.fib (n! / 2 + 1)`.
-/

namespace OMA.R_WallSunSun_infinite_isWallSunSunPrime_R1_H1_R1

def H1 : Prop :=
  (∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ 2 ≤ n ∧ ∃ p : ℕ, n < p ∧ p.Prime ∧
    (p ^ 2 ∣ Nat.fib (n.factorial / 2) ∨
      p ^ 2 ∣ Nat.fib (n.factorial / 2 - 1) + Nat.fib (n.factorial / 2 + 1))) →
  (∀ B : ℕ, ∃ n ≥ B, ∃ p > n, p.Prime ∧ p ^ 2 ∣ Nat.fib n.factorial)

def H2 : Prop :=
  ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ 2 ≤ n ∧ ∃ p : ℕ, n < p ∧ p.Prime ∧
    (p ^ 2 ∣ Nat.fib (n.factorial / 2) ∨
      p ^ 2 ∣ Nat.fib (n.factorial / 2 - 1) + Nat.fib (n.factorial / 2 + 1))

theorem main : H1 → H2 → OMA.R_WallSunSun_infinite_isWallSunSunPrime_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_WallSunSun_infinite_isWallSunSunPrime_R1_H1_R1
