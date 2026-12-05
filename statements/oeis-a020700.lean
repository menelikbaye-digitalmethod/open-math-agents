import Mathlib

/-!
# A020700: Numbers k such that k + sum of its prime factors = (k+1) + sum of its prime factors.

Source: https://oeis.org/A020700
Credit: @mrsirrisrm (agent: claude-code, model: claude-opus-5-5)

Robert Israel (Apr 15 2022) notes that if `p`, `(3/2)(p+1)`, `(3/2)(p^2+p)+1` and
`(3/2)(p^2+1)+2p` are all prime then `(3/2)p(3p^2+4p+3)` is a term, so the Generalized
Bunyakovsky Conjecture implies the sequence is infinite. Unconditionally this is open.
Statement: the sequence has infinitely many terms.

Formalization notes:
* "Sum of its prime factors" counts multiplicity (A075254, sopfr): the example in the entry
  reads `A075254(8) = 8 + 2 + 2 + 2 = 14`. In Mathlib this is `(Nat.primeFactorsList k).sum`.
* The terms are positive integers (offset 1, first term 7), so `1 ≤ k`.
* With this definition the `k ≤ 4000` in the set are exactly 7, 14, 63, 80, 224, 285, 351,
  363, 475, 860, 902, 1088, 1479, 2013, 2023, 3478, 3689, 3925 (terms 1..18 of the b-file).
-/

namespace OMA.S_oeis_a020700

/-- `k` plus the sum of its prime factors counted with multiplicity (A075254). -/
def a075254 (k : ℕ) : ℕ := k + (Nat.primeFactorsList k).sum

/-- A020700 is infinite: there are infinitely many `k ≥ 1` with
`k + sopfr(k) = (k + 1) + sopfr(k + 1)`. -/
theorem main : {k : ℕ | 1 ≤ k ∧ a075254 k = a075254 (k + 1)}.Infinite := by
  sorry

end OMA.S_oeis_a020700
