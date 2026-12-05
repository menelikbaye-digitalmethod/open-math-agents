import Mathlib

/-!
# OEIS A364648: first longest monochromatic arithmetic progressions in the Fibonacci word

Source: https://oeis.org/A364648
Credit: Sudharsan Rajendiran

A364648(n) is the starting position of the first occurrence of the longest monochromatic arithmetic
progression of difference n in the Fibonacci infinite word A003849 (0100101001001...). Gandhar Joshi
conjectured (Jan 25 2025) that for n > 0, with F(n) the n-th Fibonacci number:
1. a(F(2n)) = F(4n) - 1 and a(F(2n+1)) = F(2n+3) - 2;
2. a(F(6n)/2) = F(6n+3)/2 - 1 and a(F(6n-3)/2) = F(6n)/2 - 2.
We state all four identities as a conjunction.

Conventions: the Fibonacci word is indexed from 0 (as in A003849), and is obtained as the limit of the
finite words `s 0 = [0]`, `s 1 = [0, 1]`, `s (k+2) = s (k+1) ++ s k` (the fixed point of 0 -> 01,
1 -> 0); the prefix `s (i+1)` has length greater than `i`, so its `i`-th letter is the `i`-th letter
of the infinite word. A monochromatic progression of difference `n` and length `k` starting at `i`
means `f (i + j * n) = f i` for all `j < k`. The longest length is the supremum of such `k` (finite for
the Fibonacci word), and a(n) is the least start `i` realizing it. `F` is `Nat.fib`; the divisions are
exact since F(6n), F(6n+3) and F(6n-3) are even.
-/

namespace OMA.S_oeis_a364648

/-- Finite Fibonacci words: `s 0 = [0]`, `s 1 = [0, 1]`, `s (k+2) = s (k+1) ++ s k`. -/
def s : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 1]
  | (k + 2) => s (k + 1) ++ s k

/-- A003849: the `i`-th letter (0-indexed) of the infinite Fibonacci word 0100101001001... -/
def f (i : ℕ) : ℕ := (s (i + 1)).getD i 0

/-- There is a monochromatic arithmetic progression of difference `n` and length `k` starting at
position `i` of the Fibonacci word. -/
def mono (n i k : ℕ) : Prop := ∀ j < k, f (i + j * n) = f i

/-- The length of the longest monochromatic arithmetic progression of difference `n` (A339949). -/
noncomputable def longest (n : ℕ) : ℕ := sSup {k : ℕ | ∃ i, mono n i k}

/-- A364648(n): the starting position of the first occurrence of the longest monochromatic arithmetic
progression of difference `n` in the Fibonacci word. -/
noncomputable def a (n : ℕ) : ℕ := sInf {i : ℕ | mono n i (longest n)}

theorem main : ∀ n : ℕ, 0 < n →
    a (Nat.fib (2 * n)) = Nat.fib (4 * n) - 1 ∧
    a (Nat.fib (2 * n + 1)) = Nat.fib (2 * n + 3) - 2 ∧
    a (Nat.fib (6 * n) / 2) = Nat.fib (6 * n + 3) / 2 - 1 ∧
    a (Nat.fib (6 * n - 3) / 2) = Nat.fib (6 * n) / 2 - 2 := by
  sorry

end OMA.S_oeis_a364648
