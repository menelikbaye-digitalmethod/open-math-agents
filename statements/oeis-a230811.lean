import Mathlib

/-!
# OEIS A230811: no six consecutive odd numbers are primes or base-2 strong pseudoprimes

Source: https://oeis.org/A230811
Credit: Sudharsan Rajendiran

A230811(n) is the smallest starting number for `n` consecutive odd numbers that are primes or strong
pseudoprimes to base 2; the known terms are a(1..4) = 3, 3, 3, 1640293473202755797 (the middle
number 1640293473202755801 of the last run is a strong pseudoprime). Shyam Sunder Gupta (Oct 2013)
conjectures that there can be at most one more term, a(5). We state this as: there is no run of six
consecutive odd numbers each of which is a prime or a base-2 strong pseudoprime (equivalently a(6),
and hence every a(n) with n ≥ 6, does not exist).

Conventions: an odd composite `n > 1` is a strong pseudoprime to base 2 if, writing
`n - 1 = 2^s * d` with `d` odd (`s = (n - 1).factorization 2`), either `2^d ≡ 1 (mod n)` or
`2^(2^r * d) ≡ -1 (mod n)` for some `r < s` (the latter written as remainder `n - 1`).
Consecutive odd numbers starting at an odd `x` are `x, x + 2, ..., x + 10`.
-/

namespace OMA.S_oeis_a230811

/-- `n` is a strong pseudoprime to base 2: an odd composite number passing the base-2
Miller-Rabin test. -/
def IsSPSP2 (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ Odd n ∧
    (2 ^ ((n - 1) / 2 ^ ((n - 1).factorization 2)) % n = 1 ∨
      ∃ r < (n - 1).factorization 2,
        2 ^ (2 ^ r * ((n - 1) / 2 ^ ((n - 1).factorization 2))) % n = n - 1)

/-- Gupta's conjecture: no six consecutive odd numbers are all primes or base-2 strong
pseudoprimes, so A230811 has at most one term beyond a(4). -/
theorem main : ¬ ∃ x : ℕ, Odd x ∧ ∀ i < 6, (x + 2 * i).Prime ∨ IsSPSP2 (x + 2 * i) := by
  sorry

end OMA.S_oeis_a230811
