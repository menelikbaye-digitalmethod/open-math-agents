import Mathlib

/-!
# OEIS A277152: lexicographically least sequence of nonnegative integers avoiding 8/7-powers

Source: https://oeis.org/A277152
Credit: Sudharsan Rajendiran

A277152 is the lexicographically least infinite sequence of nonnegative integers that contains no
8/7-power as a factor (block of consecutive terms). Eric Rowland (Oct 2016) conjectured that the
sequence is 340-regular, and in particular that `a(340 n + 52670) = a(n) + 3`; we state the latter,
precise, formula for all `n ≥ 0`.

Conventions: an 8/7-power is a word of length `8m` (`m ≥ 1`) with period `7m`, i.e. a word `u`
with `u[j] = u[j + 7m]` for all `j < m`. Offset 0. The sequence is built greedily: each term is
the least nonnegative integer `c` such that no suffix of the extended word is an 8/7-power (earlier
factors were checked at earlier steps). Since a letter not used before never completes an
8/7-power, the greedy word can always be extended, so it is the lexicographically least
8/7-power-free sequence. The definition reproduces the listed data, and the formula was checked
numerically for `n = 0, 1, 2, 3`.
-/

namespace OMA.S_oeis_a277152

/-- `u` is an 8/7-power: length `8m` with period `7m`, for some `m ≥ 1`. -/
def IsPow (u : List ℕ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ u.length = 8 * m ∧ ∀ j < m, u.getD j 0 = u.getD (j + 7 * m) 0

/-- The next term: the least `c` such that no suffix of `l ++ [c]` is an 8/7-power. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {c : ℕ | ∀ k : ℕ, ¬ IsPow ((l ++ [c]).drop k)}

/-- `terms n = [a(0), ..., a(n-1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | n + 1 => terms n ++ [next (terms n)]

/-- A277152(n). -/
noncomputable def a (n : ℕ) : ℕ := (terms (n + 1)).getD n 0

/-- Rowland's conjecture: `a(340 n + 52670) = a(n) + 3` for all `n ≥ 0`. -/
theorem main : ∀ n : ℕ, a (340 * n + 52670) = a n + 3 := by
  sorry

end OMA.S_oeis_a277152
