import Mathlib

/-!
# OEIS A277161: Lexicographically least sequence of nonnegative integers that avoids 15/8-powers

Source: https://oeis.org/A277161
Credit: Sudharsan Rajendiran

A277161 (offset 0) is the lexicographically least sequence of nonnegative integers that avoids
15/8-powers. The entry conjectures that the sequence is 22763-regular, and more precisely that
`a(22763 n + 22850) = a(n) + 2` for all `n ≥ 0`; we state the latter identity.

Conventions: a 15/8-power is a word of length `15 m` having period `8 m` (for some `m ≥ 1`), and
a word avoids 15/8-powers if none of its factors (contiguous subwords) is one; for a factor starting
at position `s` this means `w(s + i) = w(s + i + 8 m)` for all `i < 7 m`. Over the infinite
alphabet `ℕ` the lexicographically least avoiding sequence is produced greedily: every avoiding
prefix extends (a letter not yet used creates no power), so each term is the least letter keeping
the prefix power-free. `terms k` is the prefix of length `k`, the next letter is the `sInf` of
the (nonempty) set of admissible letters, and `a n` is entry `n` of `terms (n + 1)`.
-/

namespace OMA.S_oeis_a277161

/-- The word `w` (a finite list) has no factor that is a 15/8-power. -/
def Avoids (w : List ℕ) : Prop :=
  ∀ s m : ℕ, 0 < m → s + 15 * m ≤ w.length →
    ¬ ∀ i, i < 7 * m → w.getD (s + i) 0 = w.getD (s + i + 8 * m) 0

/-- The prefix of length `k` of A277161. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [sInf {c : ℕ | Avoids (terms k ++ [c])}]

/-- A277161(n). -/
noncomputable def a (n : ℕ) : ℕ := (terms (n + 1)).getD n 0

theorem main : ∀ n : ℕ, a (22763 * n + 22850) = a n + 2 := by
  sorry

end OMA.S_oeis_a277161
