import Mathlib

/-!
# OEIS A354420: EKG-type sequence with common factor and shared 1-bit with a(n-2), none with a(n-1)

Source: https://oeis.org/A354420
Credit: Sudharsan Rajendiran

A354420 is the lexicographically earliest infinite sequence of distinct positive numbers such that,
for `n > 3`, `a(n)` has a common factor with `a(n-2)`, shares a 1-bit in its binary expansion with
`a(n-2)`, has no common factor with `a(n-1)`, and does not share a 1-bit in its binary expansion
with `a(n-1)` (Scott R. Shannon, May 2022). It is conjectured to be a permutation of the positive
integers.

Conventions: the OEIS offset is 1; here a sequence is `s : ℕ → ℕ` with `s 0 = a(1)`, so the
conditions apply to `s n` for `n >= 3`. A common factor is `1 < Nat.gcd`; sharing a 1-bit is
`x &&& y ≠ 0` (bitwise and). Lexicographically earliest is taken among all infinite valid
sequences; lexicographic order: `t` is smaller than `s` if they agree below some index `k` and
`t k < s k`. The conjecture is stated for every lexicographically least valid sequence (there is at
most one): it is a bijection from `ℕ` onto the positive integers.
-/

namespace OMA.S_oeis_a354420

/-- `s` is a valid sequence: distinct positive terms with the four conditions for `n >= 3`. -/
def IsValid (s : ℕ → ℕ) : Prop :=
  (∀ n, 0 < s n) ∧ Function.Injective s ∧
    ∀ n, 3 ≤ n →
      1 < Nat.gcd (s n) (s (n - 2)) ∧ s n &&& s (n - 2) ≠ 0 ∧
        Nat.gcd (s n) (s (n - 1)) = 1 ∧ s n &&& s (n - 1) = 0

/-- Strict lexicographic order on sequences. -/
def LexLt (t s : ℕ → ℕ) : Prop :=
  ∃ k, (∀ i < k, t i = s i) ∧ t k < s k

/-- `s` is the lexicographically earliest valid sequence. -/
def IsLexEarliest (s : ℕ → ℕ) : Prop :=
  IsValid s ∧ ∀ t, IsValid t → ¬ LexLt t s

theorem main : ∀ s : ℕ → ℕ, IsLexEarliest s → ∀ m : ℕ, 0 < m → ∃ n, s n = m := by
  sorry

end OMA.S_oeis_a354420
