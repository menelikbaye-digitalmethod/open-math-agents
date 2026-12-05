import Mathlib

/-!
# OEIS A377078: every number > 1 appears in a gcd-with-remainder sequence

Source: https://oeis.org/A377078
Credit: Sudharsan Rajendiran

A377078 is the lexicographically earliest infinite sequence of distinct positive integers such
that, for `n > 2`, `a(n)` shares a factor with `a(n-2) mod a(n-1)`. Data: 2, 3, 4, 6, 8, 9, 10,
12, 5, 14, ... The entry states: it is conjectured all numbers `> 1` appear in the sequence.

Conventions: sequences are indexed from `1` (the value at index `0` is fixed to `0` and ignored);
shares a factor with `t` means `1 < gcd(a(n), t)`. The lexicographically earliest infinite
sequence is encoded literally: `a n` is the least value `v` such that some valid infinite sequence
agrees with `a` below `n` and takes the value `v` at `n`. Such a sequence exists and is unique
(a prefix ending with `x, y` extends forever iff `x mod y ≠ 1`, since then any large unused
multiple of `x mod y`, or any large unused number when `x mod y = 0`, can follow); we checked that
this literal reading reproduces all listed terms (it agrees with the entry's Python program).
-/

namespace OMA.S_oeis_a377078

/-- `f` is an infinite sequence of distinct positive integers (indexed from `1`) such that for
`n > 2`, `f n` shares a factor with `f (n-2) mod f (n-1)`. -/
def Valid (f : ℕ → ℕ) : Prop :=
  f 0 = 0 ∧ (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → f i = f j → i = j) ∧ (∀ n : ℕ, 1 ≤ n → 0 < f n) ∧
    ∀ n : ℕ, 2 < n → 1 < Nat.gcd (f n) (f (n - 2) % f (n - 1))

/-- `a` is the lexicographically earliest valid sequence. -/
def IsLexEarliest (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, a n = sInf {v : ℕ | ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n, f i = a i) ∧ f n = v}

/-- Conjecture: every integer `m > 1` occurs in A377078. -/
theorem main :
    ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ m : ℕ, 2 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a377078
