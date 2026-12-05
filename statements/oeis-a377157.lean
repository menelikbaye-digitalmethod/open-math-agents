import Mathlib

/-!
# OEIS A377157: a prime/composite coprimality permutation

Source: https://oeis.org/A377157
Credit: Sudharsan Rajendiran

A377157 (offset 1): `a(n) = n` for `n ≤ 3`; for `n > 3`, `a(n)` is the smallest unused positive
number that is coprime to `a(n-1)` if `a(n-1)` is prime and coprime to `a(n-2)` if `a(n-2)` is
prime, while if both `a(n-1)` and `a(n-2)` are composite, `a(n)` shares a factor with `a(n-1)` and
with `a(n-2)`. Data: 1, 2, 3, 5, 4, 6, 8, 10, 12, 14, 16, 18, 20, 15, 24, 9, ...
The entry (Scott R. Shannon, 2024) conjectures that the sequence is a permutation of the positive
integers.

Formalization conventions: `terms k` is the list `[a(k+3), ..., a(2), a(1)]` (newest first), built
from `[3, 2, 1]` by prepending `next l`, the least positive `x` not in `l` satisfying `Ok x u v`,
where `u = a(n-1)` and `v = a(n-2)`. In `Ok`, a non-prime value counts as composite: the value `1`
occurs only as `a(1)`, which is never `a(n-1)` or `a(n-2)` for `n > 3`, so this is faithful. When
exactly one of `u`, `v` is prime, the only condition is coprimality to that prime (this
reproduces the data). The candidate set is always nonempty, so `sInf` is the least element.
`a 0 = 0` is a junk value; the conjecture says that `a` is a bijection of `{1, 2, 3, ...}`.
-/

namespace OMA.S_oeis_a377157

/-- The admissibility condition for a new term `x` after `u = a(n-1)` and `v = a(n-2)`. -/
def Ok (x u v : ℕ) : Prop :=
  (u.Prime → Nat.Coprime x u) ∧ (v.Prime → Nat.Coprime x v) ∧
    (¬ u.Prime → ¬ v.Prime → 1 < Nat.gcd x u ∧ 1 < Nat.gcd x v)

/-- The next term: the least unused positive `x` admissible after the two newest terms. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {x : ℕ | 0 < x ∧ x ∉ l ∧ Ok x (l.headD 0) ((l.drop 1).headD 0)}

/-- `terms k = [a(k+3), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A377157(n) for `n ≥ 1` (with junk value `a 0 = 0`). -/
noncomputable def a (n : ℕ) : ℕ := if n ≤ 3 then n else (terms (n - 3)).headD 0

theorem main : Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  sorry

end OMA.S_oeis_a377157
