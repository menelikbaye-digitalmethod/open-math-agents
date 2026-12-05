import Mathlib

/-!
# A380386: least base-n pandigital k with k/(n-1) or 2k/(n-1) prime

Source: https://oeis.org/A380386
-- Credit: @julianibarz

Statement:
a(n) is the least number k that contains, in base n, every digit once, and such
that k/(n-1) (if n is even) or 2*k/(n-1) (if n is odd) is prime.
Conjecture: a(n) exists for all n.

Conventions:
- Offset 2: the sequence is indexed by bases n ≥ 2, so the conjecture is read as
  for every n ≥ 2 there is such a k (existence of the least one is equivalent).
- k contains every base-n digit once: the base-n digit list of k (Nat.digits n k,
  least significant first, no leading zeros) is a permutation of 0, 1, ..., n-1.
- The quotient k/(n-1) (resp. 2*k/(n-1)) is required to be an exact quotient,
  i.e. (n-1) divides k (resp. 2*k), and that quotient is prime. By the OEIS
  comment this divisibility always holds for pandigital k, so this adds nothing.
-/

namespace OMA.S_oeis_a380386

/-- `k` contains, in base `n`, every digit `0, ..., n-1` exactly once. -/
def IsPandigital (n k : ℕ) : Prop :=
  (Nat.digits n k).Perm (List.range n)

/-- `k/(n-1)` (n even) or `2k/(n-1)` (n odd) is an exact quotient and is prime. -/
def QuotientPrime (n k : ℕ) : Prop :=
  if Even n then (n - 1) ∣ k ∧ Nat.Prime (k / (n - 1))
  else (n - 1) ∣ 2 * k ∧ Nat.Prime (2 * k / (n - 1))

/-- `k` is a candidate for `a(n)`. -/
def Good (n k : ℕ) : Prop := IsPandigital n k ∧ QuotientPrime n k

/-- Conjecture (A380386): a(n) exists for all n ≥ 2. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ k : ℕ, Good n k := by
  sorry

end OMA.S_oeis_a380386
