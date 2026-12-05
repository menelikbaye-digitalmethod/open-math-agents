import Mathlib

/-!
# OEIS A347756: Local minima in A347113

Source: https://oeis.org/A347756
Credit: Sudharsan Rajendiran

A347113: `a(1) = 1`; for `n > 1`, `a(n)` is the smallest unused positive number `k` such that
`k ≠ j` and `gcd(k, j) ≠ 1`, where `j = a(n-1) + 1`. A347755(n) is the least `k` that does not
appear among `A347113(m)`, `1 ≤ m ≤ n`, and A347756 lists the distinct terms of A347755
(1, 2, 3, 7, 11, 17, 19, 23, 31, ...). The entry conjectures that A347756 is a subset of A008578
(1 together with the primes). We state this as: for every `n`, the least positive integer missing
from the first terms of A347113 is 1 or a prime.

Conventions: earlier terms of A347113 are kept as a list, newest first; `terms n` holds the first
`n + 1` terms, and `mex n` is the least positive integer not among them (the value 1 attached to the
empty prefix is trivially allowed, so quantifying over all `n` covers every term of A347756).
-/

namespace OMA.S_oeis_a347756

/-- The term of A347113 following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ k ≠ l.headD 0 + 1 ∧ Nat.gcd k (l.headD 0 + 1) ≠ 1}

/-- The first `n + 1` terms of A347113, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => next (terms n) :: terms n

/-- The least positive integer not among the first `n + 1` terms of A347113. -/
noncomputable def mex (n : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ k ∉ terms n}

theorem main : ∀ n : ℕ, mex n = 1 ∨ (mex n).Prime := by
  sorry

end OMA.S_oeis_a347756
