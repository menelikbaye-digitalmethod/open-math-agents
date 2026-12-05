import Mathlib

/-!
# OEIS A212990: Gilbreath-type iterated absolute differences of 2 followed by the primes from prime(n)

Source: https://oeis.org/A212990
Credit: Sudharsan Rajendiran

A212990(n) (offset 2) is the number of iterations needed to reach 1 when computing repeatedly
absolute values of differences of the sequence 2, prime(n), prime(n+1), prime(n+2), ...
(the iteration counts when the leading term first equals 1; a(n) = 0 if 1 is never reached).
Vladimir Shevelev conjectured (Jun 2012) that a(n) > 0, i.e. some iteration begins with 1, and
that after reaching the first 1, all further iterations begin with 1 (a generalization of
Gilbreath's conjecture). We state both for every `n ≥ 2`. (The further conjecture
`limsup a(n)/prime(n) = 1` is not included.)

Conventions: `prime(i) = Nat.nth Nat.Prime (i - 1)` (so `prime(1) = 2`). `row n i j` is the
`j`-th entry (from `0`) of the `i`-th iterated sequence: `row n 0 0 = 2`,
`row n 0 (j+1) = prime(n + j)`, and `row n (i+1) j = |row n i (j+1) - row n i j|`. An iteration
`i` begins with 1 when `row n i 0 = 1`; the second conjunct says that once some iteration begins
with 1, every later one does too.
-/

namespace OMA.S_oeis_a212990

/-- `row n i j`: entry `j` of the `i`-th sequence of absolute differences, starting from
`2, prime(n), prime(n+1), ...`. -/
noncomputable def row (n : ℕ) : ℕ → ℕ → ℕ
  | 0, j => if j = 0 then 2 else Nat.nth Nat.Prime (n - 1 + (j - 1))
  | i + 1, j => Int.natAbs ((row n i (j + 1) : ℤ) - (row n i j : ℤ))

theorem main : ∀ n : ℕ, 2 ≤ n →
    (∃ i, row n i 0 = 1) ∧ ∀ i, row n i 0 = 1 → ∀ i', i ≤ i' → row n i' 0 = 1 := by
  sorry

end OMA.S_oeis_a212990
