import Mathlib

/-!
# OEIS A289631: prime powers P with fewer than P residues of sums of two sixth powers

Source: https://oeis.org/A289631
Credit: Sudharsan Rajendiran

A289631 lists the prime powers `P` for which the number of residues modulo `P` of sums of two
sixth powers `x^6 + y^6` is less than `P` (data 4, 7, 8, 9, 13, 16, 19, 27, 31, ...). Conjectures:
(i) 223 is the final prime in this sequence; (ii) (Jon E. Schoenfield, Jul 2017) the terms that are
squares of primes are the squares of 13, 37, 61, 73, 109 and of every prime not congruent to 1 mod 4.

Conventions: `res P` (A289630) is the number of distinct values `(x^6 + y^6) % P` for
`0 ≤ x, y < P`. Primes and prime squares are prime powers, so (i) reads: every prime `p` with
`res p < p` satisfies `p ≤ 223`; (ii) reads: for prime `p`, `res (p^2) < p^2` iff `p` is one of
the five listed primes or `p % 4 ≠ 1`. (Checked for p < 8000 resp. p < 180.)
-/

namespace OMA.S_oeis_a289631

/-- A289630(P): the number of residues modulo `P` of sums of two sixth powers. -/
def res (P : ℕ) : ℕ :=
  ((Finset.range P ×ˢ Finset.range P).image fun q => (q.1 ^ 6 + q.2 ^ 6) % P).card

theorem main :
    (∀ p : ℕ, p.Prime → res p < p → p ≤ 223) ∧
      (∀ p : ℕ, p.Prime →
        (res (p ^ 2) < p ^ 2 ↔ p ∈ ({13, 37, 61, 73, 109} : Finset ℕ) ∨ p % 4 ≠ 1)) := by
  sorry

end OMA.S_oeis_a289631
