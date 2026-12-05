import Mathlib

/-!
# OEIS A379059: Index of n in A377091

Source: https://oeis.org/A379059
Credit: Sudharsan Rajendiran

A379059(n) (offset 0) is the index of `n` in A377091, or `-1` if `n` does not appear there.
A377091 (offset 0): `a(0) = 0`; thereafter `a(n)` is the least integer (in absolute value) not yet
in the sequence such that `|a(n) - a(n-1)|` is a square, with ties going to the positive value.
The entry states: it is conjectured that every integer appears in A377091; and Conjecture 1
(N. J. A. Sloane, Jan 2025): for `n ≥ 10`, `|A379059(n) - 2n| < 2 sqrt(n)`, and for `n ≥ 1000`,
`|A379059(n) - 2n| < 1.59 sqrt(n)`. We state these as a conjunction; the bounds are stated for
every index `k` with `a(k) = n` (A377091 is injective, so `k` = A379059(n)). Conjecture 2 of the
entry (a lim sup) is asymptotic and not included.

Conventions: candidates are enumerated in the order `0, 1, -1, 2, -2, ...` via `dec : ℕ → ℤ`, and
the next term is `dec` of the least index whose value is unused and differs from the previous term
by a perfect square (`IsSquare` of the `Int.natAbs` of the difference); such a candidate always
exists. `terms k` lists `a(0), ..., a(k)`, newest first.
-/

namespace OMA.S_oeis_a379059

/-- The candidate order `0, 1, -1, 2, -2, 3, -3, ...`. -/
def dec (m : ℕ) : ℤ :=
  if m = 0 then 0 else if m % 2 = 1 then ((m + 1) / 2 : ℕ) else -((m / 2 : ℕ) : ℤ)

/-- The term of A377091 following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℤ) : ℤ :=
  dec (sInf {m : ℕ | dec m ∉ l ∧ IsSquare (Int.natAbs (dec m - l.headD 0))})

/-- `terms k = [a(k), ..., a(1), a(0)]` for A377091. -/
noncomputable def terms : ℕ → List ℤ
  | 0 => [0]
  | k + 1 => next (terms k) :: terms k

/-- A377091(n). -/
noncomputable def a (n : ℕ) : ℤ := (terms n).headD 0

theorem main : (∀ z : ℤ, ∃ k : ℕ, a k = z) ∧
    (∀ n k : ℕ, 10 ≤ n → a k = n → |(k : ℝ) - 2 * n| < 2 * Real.sqrt n) ∧
    (∀ n k : ℕ, 1000 ≤ n → a k = n → |(k : ℝ) - 2 * n| < 1.59 * Real.sqrt n) := by
  sorry

end OMA.S_oeis_a379059
