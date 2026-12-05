import Mathlib

/-!
# OEIS A252865: squarefree analog of the Yellowstone permutation; consecutive primes

Source: https://oeis.org/A252865
Credit: Sudharsan Rajendiran

A252865: `a(n) = n` if `n <= 3`, otherwise `a(n)` is the smallest squarefree number not occurring
earlier having at least one common factor with `a(n-2)`, but none with `a(n-1)` (offset 1).
The entry notes that the sequence has consecutive primes at indices 2 (2 and 3), 10 (7 and 11),
38 (29 and 31), 50 (41 and 43) and 56 (47 and 53), and Franklin T. Adams-Watters conjectures that
there are no further such pairs. We state: if `a(n)` and `a(n+1)` are both prime (`n >= 1`), then
`n` is one of 2, 10, 38, 50, 56.

Conventions: `terms k = [a(k+3), ..., a(2), a(1)]` (newest first), starting from `[3, 2, 1]`;
`next l` is the least positive squarefree `m` not in `l` with `1 < gcd(m, a(n-2))` and
`gcd(m, a(n-1)) = 1`, where `a(n-1)` and `a(n-2)` are the first two entries of `l` (as an `sInf`;
such `m` exists, e.g. a prime factor of `a(n-2)` times a large unused prime). `a n` reads off the
`(n-1)`-th entry of the reversed list; `a 0` is a junk value.
-/

namespace OMA.S_oeis_a252865

/-- The next term given the previous terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ Squarefree m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getD 1 0) ∧
    Nat.gcd m (l.getD 0 0) = 1}

/-- `terms k = [a(k+3), ..., a(2), a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A252865(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main : ∀ n : ℕ, 1 ≤ n → (a n).Prime → (a (n + 1)).Prime →
    n ∈ ({2, 10, 38, 50, 56} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a252865
