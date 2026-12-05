import Mathlib

/-!
# OEIS A277154: Lexicographically least sequence of nonnegative integers that avoids 10/7-powers

Source: https://oeis.org/A277154
Credit: Sudharsan Rajendiran

A277154 (offset 0) is the lexicographically least sequence of nonnegative integers that avoids
10/7-powers. The entry conjectures that the sequence is 26-regular, and more precisely that
`a(26 n + 428) = a(n) + 1` for all `n ≥ 1` (but not for `n = 0`); we state the identity for
all `n ≥ 1`.

Conventions: a 10/7-power is a word of length `10 m` having period `7 m` (for some `m ≥ 1`), and
a word avoids 10/7-powers if none of its factors (contiguous subwords) is one; for a factor starting
at position `s` this means `w(s + i) = w(s + i + 7 m)` for all `i < 3 m`. Over the infinite
alphabet `ℕ` the lexicographically least avoiding sequence is produced greedily: every avoiding
prefix extends (a letter not yet used creates no power), so each term is the least letter keeping
the prefix power-free. `terms k` is the prefix of length `k`, the next letter is the `sInf` of
the (nonempty) set of admissible letters, and `a n` is entry `n` of `terms (n + 1)`.
-/

namespace OMA.S_oeis_a277154

/-- The word `w` (a finite list) has no factor that is a 10/7-power. -/
def Avoids (w : List ℕ) : Prop :=
  ∀ s m : ℕ, 0 < m → s + 10 * m ≤ w.length →
    ¬ ∀ i, i < 3 * m → w.getD (s + i) 0 = w.getD (s + i + 7 * m) 0

/-- The prefix of length `k` of A277154. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [sInf {c : ℕ | Avoids (terms k ++ [c])}]

/-- A277154(n). -/
noncomputable def a (n : ℕ) : ℕ := (terms (n + 1)).getD n 0

theorem main : ∀ n : ℕ, 1 ≤ n → a (26 * n + 428) = a n + 1 := by
  sorry

end OMA.S_oeis_a277154
