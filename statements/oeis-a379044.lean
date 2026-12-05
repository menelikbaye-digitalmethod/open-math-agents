import Mathlib

/-!
# OEIS A379044: a(1)=1, a(2)=2; for n > 2, a(n) is the least positive integer k not already a term
such that A053669(k) = A006530(a(n-1))

Source: https://oeis.org/A379044
-- Credit: @max-otc

A053669(k) is the least prime not dividing `k`; A006530 is the greatest prime factor.
(The entry text is truncated after "A053669(k) = "; the condition is read as
A053669(k) = Gpf(a(n-1)), as the commentary on rows of A125703 indicates.)

Claim (the entry's supposition that all numbers in A125703 eventually appear):
every positive integer is a term of the sequence.

The search for the next term is bounded by `primorial q * (length + 1)`, which always
contains a valid candidate (a multiple of the primorial of the primes below `q`,
not divisible by `q`), so the definition is faithful.
-/

namespace OMA.S_oeis_a379044

/-- A053669: the least prime not dividing `k`. -/
def lnp (k : ℕ) : ℕ :=
  ((List.range (2 * k + 3)).find? (fun p => decide (p.Prime ∧ ¬ p ∣ k))).getD 0

/-- A006530: the greatest prime factor. -/
def gpf (n : ℕ) : ℕ := n.primeFactors.sup id

/-- The next term given the list of earlier terms. -/
def next (l : List ℕ) : ℕ :=
  let q := gpf (l.getLast?.getD 1)
  ((List.range (primorial q * (l.length + 1) + 1)).find?
    (fun k => decide (0 < k ∧ k ∉ l ∧ lnp k = q))).getD 0

/-- `terms m` is the list `[a 1, ..., a (m+2)]`. -/
def terms : ℕ → List ℕ
  | 0 => [1, 2]
  | m + 1 => terms m ++ [next (terms m)]

/-- A379044, 1-indexed. -/
def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

theorem main : ∀ m : ℕ, 0 < m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a379044
