import Mathlib

/-!
# A230217: List of those primes p with p + 6 and 3*p + 8 also prime

Source: https://oeis.org/A230217
Credit: @eltociear

The entry lists the primes `p` for which `p + 6` and `3*p + 8` are prime, and points to
the conjecture of Zhi-Wei Sun in A230219. The conjecture there says that every `n > 6`
can be written as `2n + 1 = p + q + r` with `p, q, r` terms of A230217 and `p + q + 9`
prime, and that entry notes: "The conjecture also implies that there are infinitely many
primes in A230217." `main` states that consequence: the set of terms of A230217 is
infinite.

Checked numerically: the first 73 terms below 3000 are
5, 7, 11, 13, 17, 31, 41, 47, 53, 61, ... (matching the OEIS data).
-/

namespace OMA.S_oeis_a230217

/-- `p` is a term of A230217: `p`, `p + 6` and `3p + 8` are prime. -/
def InA230217 (p : ℕ) : Prop := p.Prime ∧ (p + 6).Prime ∧ (3 * p + 8).Prime

theorem main : Set.Infinite {p : ℕ | InA230217 p} := by
  sorry

end OMA.S_oeis_a230217
