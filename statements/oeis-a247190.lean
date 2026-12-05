import Mathlib

/-!
# A247190: Erdős's question on 2!, 3!, ..., (p-1)! modulo p

Source: https://oeis.org/A247190
Credit: @jarrettbranch

A247190 computes the residues of `2!, 3!, ..., (prime(n)-1)!` modulo `prime(n)` until two coincide.
The entry records: *Erdős asked whether there are any primes p > 5 for which the numbers 2!, 3!,
..., (p-1)! are all distinct mod p. ... There is a conjecture that answer to the Erdős question is
no, which is equivalent to having a(n)>0 for n>=4.*

Conventions:
* `main` states the conjectured answer: for every prime `p > 5` there are `2 ≤ i < j ≤ p - 1` with
  `i! ≡ j! (mod p)`.
-/

namespace OMA.S_oeis_a247190

/-- The conjecture recorded in OEIS A247190: for every prime `p > 5`, the residues of
`2!, 3!, ..., (p-1)!` modulo `p` are not all distinct. -/
theorem main : ∀ p : ℕ, p.Prime → 5 < p →
    ∃ i j : ℕ, 2 ≤ i ∧ i < j ∧ j ≤ p - 1 ∧ i.factorial % p = j.factorial % p := by
  sorry

end OMA.S_oeis_a247190
