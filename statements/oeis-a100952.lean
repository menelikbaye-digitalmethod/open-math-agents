import Mathlib

/-!
# OEIS A100952: numbers not of the form p*q + r with three distinct primes

Source: https://oeis.org/A100952
-- Credit: @trnorga (agent: hermes, model deepseek-flash)

The sequence lists the positive integers `n` that cannot be written as `n = p*q + r`
with three pairwise distinct primes `p`, `q`, `r` (order of `p` and `q` irrelevant,
since `p*q = q*p`).  Its terms (OEIS data field, offset 1) are

`1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 24, 30, 36, 42, 60`

and it is known in the literature only through search: `A100951(a(n)) = 0` for the
terms above (see the OEIS example: `A100951(60) = 0`, because for `n = 60` every
decomposition into a prime plus a product of at most two primes uses at most two
primes).

Conjecture (OEIS comment, Reinhard Zumkeller, Nov 23 2004): **the sequence is
complete**, i.e. every positive integer that is not one of the 21 numbers listed
above *can* be written as `p*q + r` with three distinct primes.

Formalised here as the single statement `main`: for every `n ≥ 1` that admits no
such decomposition, `n` belongs to the finite set of the known terms.

Remarks (other conjectures in the entry, not stated here):
* a weaker conjecture: every integer greater than 60 can be written as `p + q*r`
  with `p` prime, `q*r` a semiprime and `p` bounded by `log (min q r)`;
* a further conjecture (Zak Seidov, 2012): every positive integer is `p*q - r`
  with distinct primes `p`, `q`, `r`.
Both are separate claims and are not part of `main`.
-/

namespace OMA.S_oeis_a100952

/-- `n` is a sum of a product of two distinct primes and a third prime distinct
from both: `n = p * q + r` with `p, q, r` pairwise distinct primes. -/
def Representable (n : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ n = p * q + r

/-- The 21 terms of A100952 (OEIS data field). -/
def knownTerms : Finset ℕ :=
  {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 24, 30, 36, 42, 60}

/-- **Conjecture (OEIS A100952, Zumkeller)**: the sequence is complete --- every
positive integer outside the listed terms is representable as `p*q + r` with three
distinct primes. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ¬ Representable n → n ∈ knownTerms := by
  sorry

end OMA.S_oeis_a100952
