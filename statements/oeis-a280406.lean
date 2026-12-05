import Mathlib

/-!
# OEIS A280406: odd semiprimes that are record-setters for representations as 2p + 3q

Source: https://oeis.org/A280406
Credit: Sudharsan Rajendiran

A280406 lists the odd semiprimes that can be represented as `2p + 3q`, with `p` and `q` primes, in an
increasing number of ways, i.e. the odd semiprimes `s` whose number of representations is larger
than that of every smaller odd semiprime. The entry states the conjecture that all terms above
`1963` are divisible by `5` (initial search to 1000000). We state: every term `s > 1963` is
divisible by `5`.

Conventions: the number of ways `r s` counts ordered pairs of primes `(p, q)` with `2p + 3q = s`. A
semiprime is a number with exactly two prime factors counted with multiplicity
(`s.primeFactorsList.length = 2`). A term is an odd semiprime `s` with `0 < r s` and `r t < r s`
for every odd semiprime `t < s`; the condition `0 < r s` only excludes `9`, the first odd semiprime,
which has no representation. This reproduces the data of the entry (and the record list to 200000).
-/

namespace OMA.S_oeis_a280406

/-- The number of pairs of primes `(p, q)` with `2p + 3q = s`. -/
def r (s : ℕ) : ℕ :=
  ((Finset.range (s + 1) ×ˢ Finset.range (s + 1)).filter
    (fun t => t.1.Prime ∧ t.2.Prime ∧ 2 * t.1 + 3 * t.2 = s)).card

/-- `s` is an odd semiprime. -/
def OddSemiprime (s : ℕ) : Prop := Odd s ∧ s.primeFactorsList.length = 2

/-- `s` is a term of A280406. -/
def IsTerm (s : ℕ) : Prop :=
  OddSemiprime s ∧ 0 < r s ∧ ∀ t : ℕ, t < s → OddSemiprime t → r t < r s

/-- Conjecture: all terms above `1963` are divisible by `5`. -/
theorem main : ∀ s : ℕ, IsTerm s → 1963 < s → 5 ∣ s := by
  sorry

end OMA.S_oeis_a280406
