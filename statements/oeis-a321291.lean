import Mathlib

/-!
# OEIS A321291: 4th powers not a sum of 4th powers of a subset of previous terms

Source: https://oeis.org/A321291
Credit: Sudharsan Rajendiran

A321291(n) (offset 1) is the smallest positive number whose 4th power cannot be written as a sum of
4th powers of any subset of the previous terms `a(1), ..., a(n-1)` (so `a(1) = 1`, and e.g. `15` is
not a term since `15^4 = 4^4 + 6^4 + 8^4 + 9^4 + 14^4`). The OEIS entry conjectures that
`a(n) = 2 a(n-12)` for `n > 25`.

Conventions: `terms n` is the list `[a(1), ..., a(n)]`; the next term after a list `L` is the least
`m > 0` such that no subset `S` of the entries of `L` has `Σ_{x ∈ S} x^4 = m^4` (via `sInf`; such an
`m` is automatically not in `L`, using the singleton subset).
-/

namespace OMA.S_oeis_a321291

/-- The least positive `m` whose 4th power is not a sum of 4th powers of a subset of `L`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ∀ S ∈ L.toFinset.powerset, ∑ x ∈ S, x ^ 4 ≠ m ^ 4}

/-- `terms n = [a(1), ..., a(n)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | n + 1 => terms n ++ [next (terms n)]

/-- A321291(n) for `n ≥ 1` (offset 1; the value at `0` is a junk value). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getLastD 0

theorem main : ∀ n : ℕ, 25 < n → a n = 2 * a (n - 12) := by
  sorry

end OMA.S_oeis_a321291
