import Mathlib

/-!
# OEIS A256414: indices of prime terms in A121217

Source: https://oeis.org/A256414
Credit: Sudharsan Rajendiran

A256414 lists the indices of the prime terms of A121217, ordered by the size of the prime: A256414(n)
is the position of the n-th prime in A121217 (data 2, 3, 10, 13, 21, ...: A121217(2) = 2,
A121217(3) = 3, A121217(10) = 5, A121217(13) = 7, A121217(21) = 11). Here A121217 (offset 1) is:
`a(1) = 1`, `a(2) = 2`, `a(3) = 3`; for `n > 3`, `a(n)` is the smallest positive integer which does
not occur earlier in the sequence and which is not coprime to `a(n-2)`.
Reinhard Zumkeller conjectured (Apr 05 2015) that A256414 is strictly increasing, i.e. that the
primes occur in A121217 in increasing order. `main` states exactly this order claim: whenever two
terms of A121217 are prime, the smaller prime occurs at the smaller index. (That every prime
occurs at all is part of the separate conjecture that A121217 is a permutation, not stated here.)

Conventions: `terms k` is the list `[A121217(k+3), ..., A121217(1)]` (newest first), so `a(n-2)` is
the element at position `1` of the current list; not coprime means `gcd > 1`. The set in `next`
is nonempty since all terms from `a(2)` on are `≥ 2`, so unused multiples of `a(n-2)` exist.
`A121217 n` for `n ≥ 1` is the element at position `n - 1` of the reversed list `terms (n - 1)`;
the value at `0` is junk and excluded.
-/

namespace OMA.S_oeis_a256414

/-- The next term of A121217 after the list `l` of previous terms (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getD 1 0)}

/-- `terms k = [A121217(k+3), ..., A121217(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A121217(n) for `n ≥ 1`. -/
noncomputable def A121217 (n : ℕ) : ℕ := (terms (n - 1)).reverse.getD (n - 1) 0

/-- The primes occur in A121217 in increasing order (A256414 is strictly increasing). -/
theorem main : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (A121217 i).Prime → (A121217 j).Prime →
    A121217 i < A121217 j → i < j := by
  sorry

end OMA.S_oeis_a256414
