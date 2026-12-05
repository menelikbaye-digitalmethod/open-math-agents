import Mathlib

/-!
# OEIS A251413: Odd analog of the EKG-type sequence A098550

Source: https://oeis.org/A251413
Credit: Sudharsan Rajendiran

A251413: `a(n) = 2n - 1` for `n <= 3`; otherwise `a(n)` is the smallest odd number not occurring
earlier having at least one common factor with `a(n-2)` but none with `a(n-1)`; offset 1, data
`1, 3, 5, 9, 25, 21, 55, 7, 11, 35, ...`. N. J. A. Sloane (Dec 2014) made two conjectures:
1. the sequence is a permutation of the odd numbers (reported proved in Applegate et al.);
2. the odd primes occur in the sequence in their natural order.
We state Conjecture 2: whenever `a(i)` and `a(j)` are odd primes with `a(i) < a(j)`, then `i < j`.

Conventions: the earlier terms are kept as a list, newest first, so `a(n-1)` is its head and
`a(n-2)` its second entry; common factor means `1 < gcd`, no common factor means `gcd = 1`. `next` is
the `sInf` of the admissible candidates (nonempty: e.g. `a(n-2)` times a large prime not dividing
`a(n-1)` and not yet used).
-/

namespace OMA.S_oeis_a251413

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | Odd m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getD 1 0) ∧ Nat.gcd m (l.headD 0) = 1}

/-- The first `k + 3` terms of A251413, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [5, 3, 1]
  | k + 1 => next (terms k) :: terms k

/-- A251413(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → 2 < a i →
    a i < a j → i < j := by
  sorry

end OMA.S_oeis_a251413
