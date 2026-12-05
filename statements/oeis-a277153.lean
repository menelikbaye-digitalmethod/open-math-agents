import Mathlib

/-!
# OEIS A277153: lexicographically least sequence avoiding 9/7-powers

Source: https://oeis.org/A277153
Credit: Sudharsan Rajendiran

A277153 is the lexicographically least sequence of nonnegative integers that avoids 9/7-powers
(offset 0; data 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, ...). The entry conjectures (besides 44-regularity,
which we do not state) that `a(44 n + 2701) = a(n) + 2` for all `n ≥ 0`.

Conventions: a 9/7-power is a factor of length `9 k` with period `7 k` (`k ≥ 1`), i.e. positions
`i, ..., i + 9k - 1` with `s(i + j) = s(i + j + 7k)` for all `j < 2k`. Over the infinite alphabet `ℕ`
a fresh letter never completes a 9/7-power, so every power-free prefix extends and the lexicographically
least sequence is the greedy one: each term is the least `m` such that the extended prefix contains
no 9/7-power. `terms n` is the list of the first `n` terms and `a n` is the last entry of
`terms (n + 1)`.
-/

namespace OMA.S_oeis_a277153

/-- The list `l` contains a 9/7-power as a factor. -/
def HasPow (l : List ℕ) : Prop :=
  ∃ k i : ℕ, 1 ≤ k ∧ i + 9 * k ≤ l.length ∧
    ∀ j < 2 * k, l.getD (i + j) 0 = l.getD (i + j + 7 * k) 0

/-- The greedy next term: the least `m` such that `l ++ [m]` contains no 9/7-power. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m | ¬ HasPow (l ++ [m])}

/-- The list of the first `n` terms. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [next (terms k)]

/-- A277153(n), offset 0. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n + 1)).getLastD 0

theorem main : ∀ n : ℕ, a (44 * n + 2701) = a n + 2 := by
  sorry

end OMA.S_oeis_a277153
