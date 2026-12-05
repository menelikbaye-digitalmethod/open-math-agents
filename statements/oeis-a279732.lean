import Mathlib

/-!
# OEIS A279732: partial sums equal to k! - 1 infinitely often

Source: https://oeis.org/A279732
Credit: @max-otc

A279732 is the lexicographically least strictly increasing sequence of positive integers such that every partial sum can be computed without carries in factorial base. It is built greedily here. The conjecture is that the partial sum of the first n terms equals k! - 1 (A033312) for infinitely many n.
Conventions: offset 1, so a(1) = 1. The factorial-base digit at position i ≥ 1 of m is (m / i!) % (i+1). Adding m to s is carry-free iff the digit sums are at most i at every position i ≥ 1.
The partial sum is written as S + 1 = k!, i.e. S = k! - 1, and n ranges over n ≥ 1.
-/

namespace OMA.S_oeis_a279732

/-- Digit of `m` at position `i ≥ 1` in factorial base. -/
def fdigit (m i : ℕ) : ℕ := (m / i.factorial) % (i + 1)

/-- Adding `m` to `s` involves no carries in factorial base. -/
def NoCarry (s m : ℕ) : Prop := ∀ i, 1 ≤ i → fdigit s i + fdigit m i ≤ i

/-- Greedy state: the pair (last term, partial sum), starting at (0, 0). Each step takes the least larger term that can be added carry-free. -/
noncomputable def state : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    let p := (state n).1
    let s := (state n).2
    (sInf {m : ℕ | p < m ∧ NoCarry s m}, s + sInf {m : ℕ | p < m ∧ NoCarry s m})

/-- The sequence A279732 (for n ≥ 1). -/
noncomputable def a (n : ℕ) : ℕ := (state n).1

/-- Partial sum of the first n terms. -/
noncomputable def partialSum (n : ℕ) : ℕ := (state n).2

/-- Conjecture: the partial sum equals k! - 1 for infinitely many n. -/
theorem main : Set.Infinite {n : ℕ | 1 ≤ n ∧ ∃ k : ℕ, partialSum n + 1 = k.factorial} := by
  sorry

end OMA.S_oeis_a279732
