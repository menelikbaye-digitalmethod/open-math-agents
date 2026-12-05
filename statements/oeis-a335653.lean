import Mathlib

/-!
# A335653: Smallest prime whose binary expansion has Hamming distance 1 from 2n+1, or 0 if no such prime exists.

Source: https://oeis.org/A335653
Credit: @rantech-za

The entry (offset 0) remarks: 2131099 is Sierpinski, it is conjectured that the Sierpinski numbers
are the same as the dual Sierpinski numbers, and if that conjecture holds (and A076336 is complete
up to 2131099) then a(1065549) = 0 and this is likely the first 0 in the sequence.
Note 2 * 1065549 + 1 = 2131099.

We state the claim about the sequence itself, without its heuristic hypotheses: the first 0 of
A335653 is a(1065549). Unfolding the definition, a(n) = 0 means that no prime is at Hamming
distance 1 from 2n+1, and a prime p is at Hamming distance 1 from m exactly when the bitwise
xor of p and m is a power of two (binary expansions padded with leading zeros, as in the PARI
program of the entry, which tests norml2(binary(bitxor(p, 2n+1))) = 1). So the statement is:
* no prime p has p xor 2131099 a power of two, i.e. a(1065549) = 0, and
* for every n < 1065549 some prime p has p xor (2n+1) a power of two, i.e. a(n) is not 0.

Evidence (Python with gmpy2): this xor rule reproduces the whole b-file (n = 0..2234). The first
part is in fact provable: no prime arises from clearing a 1-bit of 2131099, and 2131099 + 2^j is
always divisible by one of 3, 5, 7, 13, 17, 241 (a covering set of period 24). For the second
part, all but 546 odd m below 2131099 get a prime by flipping a bit below position
bitlength(m) + 2000; those 546 (such as 4471, 41693, 810683) are the open content, which needs a
prime of the form m + 2^j with j very large. The source's implication is loose (m + 2^j with
bit j of m set is not at Hamming distance 1 from m), which is why it says likely.
-/

namespace OMA.S_oeis_a335653

theorem main :
    (∀ p j : ℕ, p.Prime → p ^^^ 2131099 ≠ 2 ^ j) ∧
      ∀ n : ℕ, n < 1065549 → ∃ p j : ℕ, p.Prime ∧ p ^^^ (2 * n + 1) = 2 ^ j := by
  sorry

end OMA.S_oeis_a335653
