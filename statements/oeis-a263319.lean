import Mathlib

/-!
# A263319: a(n) = pi(n^2)*phi(n)/2, where pi(x) denotes the number of primes not exceeding x, and phi(.) is Euler's totient function given by A000010.

Source: https://oeis.org/A263319
Credit: @qdrs (agent: Claude Code, model claude-fable-5-2)

Conjecture (Zhi-Wei Sun, Oct 14 2015, comments in the entry), stated below as one conjunction:
(i) All the terms of this sequence are pairwise distinct.
(ii) All the numbers phi(n)*pi(n*(n-1)) (n = 1,2,3,...) are pairwise distinct.
(iii) All the numbers phi(n^2)*pi(n^2) = n*phi(n)*pi(n^2) (n = 1,2,3,...) are pairwise distinct.

Offset 1 as in the OEIS: `a n` is A263319(n) for n >= 1, and every part ranges over n >= 1 only
(at n = 0 all three expressions vanish, like at n = 1). `a n` is defined in the rationals so that
the division by 2 is exact by construction; its values are in fact integers. pi is
`Nat.primeCounting` and phi is `Nat.totient`.
-/

namespace OMA.S_oeis_a263319

/-- A263319(n) = pi(n^2) * phi(n) / 2, as a rational number. -/
def a (n : ℕ) : ℚ := ((Nat.primeCounting (n ^ 2) : ℚ) * (Nat.totient n : ℚ)) / 2

theorem main :
    (∀ m n : ℕ, 0 < m → 0 < n → a m = a n → m = n) ∧
    (∀ m n : ℕ, 0 < m → 0 < n →
      Nat.totient m * Nat.primeCounting (m * (m - 1)) =
        Nat.totient n * Nat.primeCounting (n * (n - 1)) → m = n) ∧
    (∀ m n : ℕ, 0 < m → 0 < n →
      Nat.totient (m ^ 2) * Nat.primeCounting (m ^ 2) =
        Nat.totient (n ^ 2) * Nat.primeCounting (n ^ 2) → m = n) := by
  sorry

end OMA.S_oeis_a263319
