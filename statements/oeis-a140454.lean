import Mathlib

/-!
# OEIS A140454: number of primes p less than 10^n such that p^2-2 is prime

Source: https://oeis.org/A140454
-- Credit: @max-otc

A140454(n) is the number of primes `p < 10^n` such that `p^2 - 2` is prime (offset 1),
i.e. `a(n) = #{p < 10^n in A028870}`. The listed values are
4, 13, 52, 259, 1595, 10548, 74914, 563533, 4387106 for n = 1..9
(Korevaar, Table 1, p. 18, calculation attributed to Fokko van de Bult).

Conventions: `a n` counts `p ∈ [0, 10^n)` with `p` prime and `p^2 - 2` prime. For prime `p`,
`p^2 ≥ 4`, so the natural-number subtraction is exact. The claim is that the data values
hold for `n = 1, ..., 9`.
-/

namespace OMA.S_oeis_a140454

/-- A140454(n): the number of primes `p < 10^n` such that `p^2 - 2` is prime. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (10 ^ n)).filter (fun p => p.Prime ∧ (p ^ 2 - 2).Prime)).card

theorem main :
    a 1 = 4 ∧ a 2 = 13 ∧ a 3 = 52 ∧ a 4 = 259 ∧ a 5 = 1595 ∧
    a 6 = 10548 ∧ a 7 = 74914 ∧ a 8 = 563533 ∧ a 9 = 4387106 := by
  sorry

end OMA.S_oeis_a140454
