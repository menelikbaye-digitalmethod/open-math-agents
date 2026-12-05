import Mathlib

/-!
# A084727: Primes arising in A084726

Source: https://oeis.org/A084727
-- Credit: @julianibarz

Statement:
Conjecture: All terms exist.
The sequence consists of the smallest prime of the form 1 plus the product of n
terms of an arithmetic progression whose first term is 1.

Conventions:
- The offset is 1: the conjecture ranges over every natural n with 1 ≤ n.
- The common difference d is a positive integer, as in the source programs,
  which search d = 1, 2, 3, ... . The product uses i = 0, ..., n - 1.
- The sequence a returns some prime value at the least admissible difference,
  or none if no such difference exists. For n ≥ 1, the candidate is monotone in
  d, so this is the smallest prime value required by the source definition.
- No value at index 0 is claimed by the conjecture.
-/

namespace OMA.S_oeis_a084727

def candidate (n d : ℕ) : ℕ :=
  1 + ∏ i ∈ Finset.range n, (1 + i * d)

def admissible (n d : ℕ) : Prop :=
  0 < d ∧ Nat.Prime (candidate n d)

noncomputable def a (n : ℕ) : Option ℕ :=
  open Classical in
  if h : ∃ d : ℕ, admissible n d then
    some (candidate n (Nat.find h))
  else
    none

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, a n = some p := by
  sorry

end OMA.S_oeis_a084727
