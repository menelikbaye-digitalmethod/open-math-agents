import Mathlib

/-!
# A100350: Primes p such that p - 2^k is a prime or semiprime for all k > 0 with 2^k < p

Source: https://oeis.org/A100350
Credit: @trnorga

`IsSemiprime n` means that `n` is a product of two primes counted with multiplicity, which is the
OEIS test (total number of prime factors, with multiplicity, equal to 2; so `4 = 2 * 2` and
`9 = 3 * 3` count as semiprimes). `Good p` is the defining property of the sequence: `p` is prime
and every `p - 2 ^ k` with `k > 0` and `2 ^ k < p` is a prime or a semiprime. The data are
`7, 11, 13, 19, 23, 37, 41, 73`, and the entry says

  These are the primes in A100349. No others < 10^9; conjecture that this sequence is finite.

`main` states that conjecture: only finitely many primes have the property, i.e. the sequence
(of primes with this property, in increasing order) is finite. The remark about `10 ^ 9` is a
computational observation, not part of the conjecture, and is not formalised.

The statement is a transcription of the labelled conjecture; it is not claimed to be proved here.
-/

namespace OMA.S_oeis_a100350

/-- `n` is a semiprime: a product of two primes, counting multiplicity (`4 = 2 * 2` counts). -/
def IsSemiprime (n : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q

/-- The defining property of A100350: `p` is prime and every `p - 2 ^ k` with `k > 0` and
`2 ^ k < p` is a prime or a semiprime. -/
def Good (p : ℕ) : Prop :=
  p.Prime ∧ ∀ k : ℕ, 0 < k → 2 ^ k < p → (p - 2 ^ k).Prime ∨ IsSemiprime (p - 2 ^ k)

/--
Conjecture (OEIS A100350): only finitely many primes `p` have the property that `p - 2 ^ k` is a
prime or a semiprime for every `k > 0` with `2 ^ k < p`.
-/
theorem main : {p : ℕ | Good p}.Finite := by
  sorry

end OMA.S_oeis_a100350
