import Mathlib

/-!
# OEIS A228424: primes that are a sum of a triangular number and a square

Source: https://oeis.org/A228424
Credit: @trnorga

A228424 lists the primes `p` that can be written as `x*(x+1)/2 + y^2` with `x` and `y`
nonnegative integers; the entry's examples are `a(1) = 2 = 1*(1+1)/2 + 1^2` and
`a(2) = 3 = 2*(2+1)/2 + 0^2`, and its program tests every prime for such a representation
with `0 <= y <= sqrt p`. The entry says that this sequence is interesting because of the
conjecture in the comments of A228425. There the conjecture `a(n) > 0 for all n > 1` for the
counting sequence A228425 is followed by the sentence: this implies that there are infinitely
many primes of the form `x*(x+1)/2 + y^2`, i.e. that the sequence A228424 has infinitely many
terms. That infinitude statement about A228424 is what is formalized below.

Conventions: `x` and `y` range over `ℕ` (both may be `0`, as in `3 = 2*3/2 + 0^2`), and
`x*(x+1)/2` is the `x`-th triangular number.
-/

namespace OMA.S_oeis_a228424

/-- A prime of the form `x*(x+1)/2 + y^2` (a triangular number plus a square): a term of
A228424. -/
def IsTriPlusSq (p : ℕ) : Prop := p.Prime ∧ ∃ x y : ℕ, p = x * (x + 1) / 2 + y ^ 2

/-- Conjecture (the sentence following the conjecture of A228425, which A228424 is said to be
interesting for): infinitely many primes are a triangular number plus a square, i.e. the
sequence A228424 is infinite. -/
theorem main : Set.Infinite {p : ℕ | IsTriPlusSq p} := by
  sorry

end OMA.S_oeis_a228424
