import Mathlib

/-!
# OEIS A210537: greedy sequence containing no complete residue system

Source: https://oeis.org/A210537
Credit: Sudharsan Rajendiran

A210537: a(1) = 3; for n > 1, a(n) > a(n-1) is minimal such that the set {a(1), ..., a(n)} lacks
at least one residue modulo every N = 2, 3, .... The authors (Vladimir Shevelev and Peter J. C.
Moses, Jan 2013) conjecture (1) that the sequence contains infinitely many twins whose difference
is 6, and (2) that lim a(n)/prime(n) = 1. We state conjecture (2). Conjecture (1) is not
formalized: the entry does not say exactly which pairs count as twins (consecutive terms, or
terms that are primes), so it has more than one reading.

Conventions: the terms are kept newest first (`terms k` lists a(k+1), ..., a(1)), and
`b k = a(k+1)` is compared with `Nat.nth Nat.Prime k = prime(k+1)`.
-/

namespace OMA.S_oeis_a210537

/-- The finite set `s` contains no complete residue system modulo any `N ≥ 2`. -/
def NoFullSystem (s : List ℕ) : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∃ r : ℕ, r < N ∧ ∀ x ∈ s, x % N ≠ r

/-- The next term after the earlier terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | l.headD 0 < m ∧ NoFullSystem (m :: l)}

/-- The first `k + 1` terms of A210537, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3]
  | k + 1 => next (terms k) :: terms k

/-- `b k = A210537(k + 1)`. -/
noncomputable def b (k : ℕ) : ℕ := (terms k).headD 0

/-- Conjecture (2) of A210537: a(n) / prime(n) tends to 1. -/
theorem main :
    Filter.Tendsto (fun k : ℕ => (b k : ℝ) / (Nat.nth Nat.Prime k : ℝ)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a210537
