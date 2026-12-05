import Mathlib

/-!
# A362460: Encoded leading absolute differences of lucky numbers

Source: https://oeis.org/A362460
-- Credit: @julianibarz

Statement:
Conjectured to be always 0 or 1.

Conventions:
- A362460 has offset 1; the assertion is for every natural n >= 1.
- A000959 has offset 1. The lucky sieve starts with the odd positive
  integers and deletes every kth survivor, where k is the next sieve value.
- luckySieve s i is the survivor at zero-based position i after s such
  deletions from the odd integers. Position n - 1 stabilizes by stage n - 1.
  In one deletion, i + i / (k - 1) is the old position of new position i.
- A054978 has offset 0: its nth term is the first entry after n iterations
  of adjacent absolute differences of A000959. Its initial term is 1.
- The quotient in the source is exact: it is 0 or 1 precisely when its
  numerator is 0 or 2. Division below is performed only in those cases;
  every other numerator is encoded as the integer -1.
-/

namespace OMA.S_oeis_a362460

def luckySieve : ℕ → ℕ → ℕ
  | 0, i => 2 * i + 1
  | s + 1, i =>
      let k := luckySieve s (s + 1)
      luckySieve s (i + i / (k - 1))

def a000959 (n : ℕ) : ℕ :=
  luckySieve (n - 1) (n - 1)

def absoluteDifferenceRow : ℕ → ℕ → ℕ
  | 0, i => a000959 (i + 1)
  | r + 1, i => Nat.dist (absoluteDifferenceRow r (i + 1)) (absoluteDifferenceRow r i)

def a054978 (n : ℕ) : ℕ := absoluteDifferenceRow n 0

def encodeHalf (d : ℕ) : ℤ :=
  if d = 0 ∨ d = 2 then (d / 2 : ℕ) else -1

def a362460 (n : ℕ) : ℤ := encodeHalf (a054978 n)

theorem main : ∀ n : ℕ, 1 ≤ n → a362460 n = 0 ∨ a362460 n = 1 := by
  sorry

end OMA.S_oeis_a362460
