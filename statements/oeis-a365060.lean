import Mathlib

/-!
# OEIS A365060: least unused number sharing a factor with the sum of distinct primes of the previous term

Source: https://oeis.org/A365060
Credit: Sudharsan Rajendiran

A365060 (offset 1): `a(1) = 2`; for `n > 1`, `a(n)` is the smallest positive number that has not
yet appeared and that has a common factor with `A008472(a(n-1))`, the sum of the distinct primes
dividing `a(n-1)`. It is conjectured (in the OEIS entry) that the sequence is a permutation of the
integers `≥ 2`.

Conventions: `terms k` is the list `[a(k+1), a(k), ..., a(1)]` (newest first); the next term is
`sInf {m | m ∉ l ∧ 1 < gcd m (sopf (head of l))}`, the set being nonempty since all terms are `≥ 2`
and hence `sopf` of the previous term is `≥ 2` (its multiples are never all used). A common factor
means `gcd > 1`. `a n` for `n ≥ 1` is the head of `terms (n - 1)`; the value at `0` is junk and the
conjecture only concerns `n ≥ 1`, stated as `Set.BijOn a {n | 1 ≤ n} {m | 2 ≤ m}`.
-/

namespace OMA.S_oeis_a365060

/-- A008472: the sum of the distinct primes dividing `n`. -/
def sopf (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, p

/-- The next term after the list `l` of previous terms (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | m ∉ l ∧ 1 < Nat.gcd m (sopf (l.headD 0))}

/-- `terms k = [a(k+1), a(k), ..., a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2]
  | k + 1 => next (terms k) :: terms k

/-- A365060(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 2 ≤ m} := by
  sorry

end OMA.S_oeis_a365060
