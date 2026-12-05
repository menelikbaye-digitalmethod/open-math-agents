import Mathlib

/-!
# OEIS A360549: least unused prime making a triprime sum with the previous term

Source: https://oeis.org/A360549
Credit: Sudharsan Rajendiran

A360549 is defined by a(1) = 2 and, for n > 1, a(n) is the least prime p not already in the
sequence such that a(n-1) + p is a triprime (has exactly 3 prime factors counted with
multiplicity). The entry conjectures that every prime eventually appears in the sequence.

Conventions: `terms k` is the list of the first `k + 1` terms, newest first; `next l` is the least
prime not in `l` whose sum with the newest term `l.headD 0` has `Nat.primeFactorsList` of length 3
(i.e. bigomega = 3). If no such prime existed, `sInf` would return the junk value 0 (not a prime).
The sequence is indexed from 1 as in OEIS: `a n = (terms (n - 1)).headD 0` for `n ≥ 1`.
-/

namespace OMA.S_oeis_a360549

/-- The least prime not in `l` whose sum with the newest term of `l` is a triprime. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ p ∉ l ∧ (Nat.primeFactorsList (l.headD 0 + p)).length = 3}

/-- `terms k` is the list `[a(k+1), ..., a(1)]` (newest first). -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2]
  | k + 1 => next (terms k) :: terms k

/-- A360549(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

/-- Conjecture: every prime appears in A360549. -/
theorem main : ∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ a n = p := by
  sorry

end OMA.S_oeis_a360549
