import Mathlib

/-!
# OEIS A277150: lexicographically least sequence of nonnegative integers avoiding 7/6-powers

Source: https://oeis.org/A277150
Credit: Sudharsan Rajendiran

A277150 (offset 0) is the lexicographically least infinite sequence of nonnegative integers that
avoids 7/6-powers. Eric Rowland (October 2016) conjectures that the sequence is 41190-regular and,
more precisely, that `a(41190 n + 41201) = a(n) + 3` for all `n ≥ 0`. We state the latter identity.

Conventions: a 7/6-power is a word of length `7m` (`m ≥ 1`) with period `6m`, i.e. a factor
`w[i .. i + 7m - 1]` with `w[i + t] = w[i + 6m + t]` for all `t < m`. Over the infinite alphabet of
nonnegative integers every 7/6-power-free word can be extended (a letter not yet used never creates
a 7/6-power, since the last letter of such a power repeats a letter `6m` positions earlier), so the
lexicographically least infinite sequence is the greedy one: each term is the least `c` such that
the prefix extended by `c` is still 7/6-power-free. `pre n` is the list of the first `n` terms.
-/

namespace OMA.S_oeis_a277150

/-- The word `w` contains no 7/6-power as a factor. -/
def Avoids (w : List ℕ) : Prop :=
  ∀ i m : ℕ, 1 ≤ m → i + 7 * m ≤ w.length →
    ¬ ∀ t < m, w.getD (i + t) 0 = w.getD (i + 6 * m + t) 0

/-- The greedy extension: the least letter keeping the word 7/6-power-free. -/
noncomputable def next (w : List ℕ) : ℕ :=
  sInf {c : ℕ | Avoids (w ++ [c])}

/-- The first `n` terms of A277150. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => []
  | n + 1 => pre n ++ [next (pre n)]

/-- A277150(n), offset 0. -/
noncomputable def a (n : ℕ) : ℕ := (pre (n + 1)).getD n 0

theorem main : ∀ n : ℕ, a (41190 * n + 41201) = a n + 3 := by
  sorry

end OMA.S_oeis_a277150
