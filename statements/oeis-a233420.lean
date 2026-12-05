import Mathlib

/-!
# A233420: Minimal number of c-squares (A020330) and/or 1's which add to n

Source: https://oeis.org/A233420
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A c-square (A020330) is a number whose binary representation is the juxtaposition of two
identical strings: 3, 10, 15, 36, 45, 54, 63, ...; the `k`-th one is `k * (2^L + 1)` where `L` is
the number of binary digits of `k`. `a(n)` (offset 1) is the minimal number of c-squares and/or
1's which add to `n`: 1, 2, 1, 2, 3, 2, 3, 4, 3, 1, ... (e.g. `33 = 15 + 15 + 3` and `a(33) = 3`).

Conjecture (OEIS comment): the sequence is bounded by a constant.

Formalization notes:
* The number of binary digits of `k ≥ 1` is `Nat.log 2 k + 1`.
* "`a(n) ≤ C` for all `n`" is stated directly: every positive integer is the sum of a list of
  at most `C` numbers, each equal to `1` or a c-square (repetitions allowed).
-/

namespace OMA.S_oeis_a233420

/-- `m` is a c-square: its binary representation is a binary string written twice. -/
def IsCSquare (m : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ m = k * (2 ^ (Nat.log 2 k + 1) + 1)

/-- A233420 is bounded. -/
theorem main :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n →
      ∃ l : List ℕ, l.length ≤ C ∧ (∀ x ∈ l, x = 1 ∨ IsCSquare x) ∧ l.sum = n := by
  sorry

end OMA.S_oeis_a233420
