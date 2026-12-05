import Mathlib

/-!
# A237188: Smallest member of Sophie Germain pair, where each member of the prime pair is the smallest of its prime triple (p, p+2, p+8).

Source: https://oeis.org/A237188
Credit: @xor2k

Charles R Greathouse IV (Feb 05 2014), in the comments of A237188:
  The sequence is infinite under Dickson's conjecture. Aside from a(1) = 5, all terms are 29 or
  179 mod 210.

Formalized: exactly the second sentence, `Aside from a(1) = 5, all terms are 29 or 179 mod 210`.
The first sentence is conditional on an open conjecture (Dickson's conjecture) and is left out.

Conventions:
* A Sophie Germain pair is (p, 2p+1) with p and 2p+1 prime; each member being the smallest of
  its prime triple (q, q+2, q+8) means that p, p+2, p+8 and 2p+1, 2p+3, 2p+9 are all prime. So p
  is a term iff p, p+2, p+8, 2p+1, 2p+3, 2p+9 are six primes, exactly the PARI program of the
  entry (by the author of the comment).
* The sequence is given as the predicate `InSeq` on its terms; no indexing is used, so the
  statement does not depend on how many terms there are. `Aside from a(1) = 5` is read as: for
  every term p other than 5 (5 is a term, the first one; 5 mod 210 = 5).
* `all terms are 29 or 179 mod 210` is p % 210 = 29 or p % 210 = 179.

Numerical check: a Python copy of the definition, by brute force over all p < 4000000, gives
5, 29, 2549, 6269, 41609, 259379, 418349, 492059, 514049, 521879, 819029, 1171199, 1659809,
1994339, 2014139, 2325509, 2327399, 2392139, 2420699, 2481179, 2844269, 3142829, 3393359,
3637169, 3990029; compared with DATA: identical for all 25 terms. The residues mod 210 of the
24 terms other than 5 are only 29 and 179.
-/

namespace OMA.S_oeis_a237188

/-- `p` is a term of A237188: `p, p+2, p+8` and `2p+1, 2p+3, 2p+9` are all prime. -/
def InSeq (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime ∧ (p + 8).Prime ∧
    (2 * p + 1).Prime ∧ (2 * p + 3).Prime ∧ (2 * p + 9).Prime

/-- Aside from the term 5, all terms are 29 or 179 mod 210. -/
theorem main : ∀ p : ℕ, InSeq p → p ≠ 5 → p % 210 = 29 ∨ p % 210 = 179 := by
  sorry

end OMA.S_oeis_a237188
