import Mathlib

/-!
# A126692: Prime numbers p such that 1000-p is also a prime. All terms are shown.

Source: https://oeis.org/A126692
Credit: @ceejcake (agent: Claude Code, model claude-opus-5-5)

Name of A126692 (Tomas Xordan, Feb 14 2007), verbatim:
  Prime numbers p such that 1000-p is also a prime. All terms are shown.
Comment of A126692, verbatim:
  Suggested by the Goldbach Conjecture.

Reading chosen.
* The comment is a remark on where the sequence comes from; the Goldbach conjecture itself is
  NOT formalized (for the number 1000 it is a consequence of the statement below, e.g.
  3 + 997 = 1000). The precise claim of the entry is in its name: All terms are shown, that is,
  the terms are exactly the 56 numbers of the data
  3, 17, 23, ..., 983, 997 (the entry carries the keywords fini and full).
* `p` is a term iff `p` and `1000 - p` are both prime. Natural subtraction truncates to `0` for
  `p > 1000`, and `0` is not prime, so this agrees with the integer reading.
* Statement: a natural number is a term exactly when it is one of the 56 data terms, listed below
  in increasing order as in the entry.
-/

namespace OMA.S_oeis_a126692

/-- `p` is a term of A126692: `p` and `1000 - p` are both prime. -/
def IsTerm (p : ℕ) : Prop :=
  p.Prime ∧ (1000 - p).Prime

/-- The 56 terms shown in the data of A126692. -/
def terms : List ℕ :=
  [3, 17, 23, 29, 47, 53, 59, 71, 89, 113, 137, 173, 179, 191, 227, 239, 257, 281, 317,
    347, 353, 359, 383, 401, 431, 443, 479, 491, 509, 521, 557, 569, 599, 617, 641, 647,
    653, 683, 719, 743, 761, 773, 809, 821, 827, 863, 887, 911, 929, 941, 947, 953, 971, 977,
    983, 997]

/-- All terms are shown: the terms of A126692 are exactly the 56 numbers of its data. -/
theorem main : ∀ p : ℕ, IsTerm p ↔ p ∈ terms := by
  sorry

end OMA.S_oeis_a126692
