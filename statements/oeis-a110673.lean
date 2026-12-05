import Mathlib

/-!
# A110673: numbers that are neither the sum nor the difference of two primes

Source: https://oeis.org/A110673
Credit: @max-otc

Claim: apparently all terms of A110673 are odd (a conjecture, via Goldbach).
Conventions: n is a positive integer. It is a term when it is not p + q and not p - q for any primes p, q (p = q + n).
Not stated here: the remark that the sequence is an interleaving of A099019 and A134797 (the interleaving is not made precise).
-/

namespace OMA.S_oeis_a110673

/-- n is a positive integer that is neither a sum nor a difference of two primes. -/
def IsTerm (n : ℕ) : Prop :=
  0 < n ∧ (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) ∧
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + n)

theorem main : ∀ n : ℕ, IsTerm n → Odd n := by
  sorry

end OMA.S_oeis_a110673
