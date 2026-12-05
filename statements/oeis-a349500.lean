import Mathlib

/-!
# A349500: Ore's conjecture, that `1` is the only odd harmonic number

Source: https://oeis.org/A349500
Credit: @trnorga

`A349500 a(n)` is the least `k` such that `A349474 k = A349474 (k + 1) = n`, or `-1` if no
such `k` exists. `A349474 n` is the length of the continued fraction of the harmonic mean of
the divisors of `n`, and the first comment of A349474 records that `A349474 n = 1` exactly for
the harmonic numbers (A001599), the `n` whose divisors have an integral harmonic mean.

The comment of A349500 states: `a(1) != -1 if and only if two consecutive harmonic numbers
exist. There are no odd harmonic numbers between 2 and 10^24 (Cohen and Sorli, 2010) and it is
conjectured that they do not exist.`

That conjecture is Ore's; A001599 phrases it as `Ore conjectured that 1 is the only odd
harmonic number`. We state it in that form: an odd harmonic number is `1`. Since `2` is not a
harmonic number (`2 * tau 2 = 4` is not divisible by `sigma 2 = 3`), this is also the
nonexistence of two consecutive harmonic numbers, which is the statement `a(1) = -1` of A349500.

The harmonic mean of the divisors of `n > 0` is `n * tau(n) / sigma(n)`, where `tau(n)` is the
number of divisors of `n` (A000005) and `sigma(n)` their sum (A000203); it is an integer exactly
when `sigma(n)` divides `n * tau(n)`.
-/

namespace OMA.S_oeis_a349500

/-- `n` is a harmonic divisor number, that is, an Ore number (A001599): `n` is positive and
the harmonic mean `n * tau(n) / sigma(n)` of its divisors is an integer. -/
def IsHarmonic (n : ℕ) : Prop :=
  0 < n ∧ n.divisors.sum (fun d => d) ∣ n * n.divisors.card

theorem main : ∀ n : ℕ, IsHarmonic n → Odd n → n = 1 := by
  sorry

end OMA.S_oeis_a349500
