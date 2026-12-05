import Mathlib

/-!
# OEIS A324248: Odd numbers with dropping time of the reduced Collatz iteration (A122458) exceeding 5.

Source: https://oeis.org/A324248

OEIS: "Note that the Collatz conjecture is assumed. Otherwise there may exist (very large) odd
numbers for which no finite dropping time exists."

We check the first ten terms.
-/

namespace OMA.S_oeis_a324248

/-- Strip factors of 2 from `t`, with fuel. -/
def strip : ℕ → ℕ → ℕ
  | 0, t => t
  | f + 1, t => if t % 2 = 0 then strip f (t / 2) else t

/-- Odd-to-odd Collatz step `m ↦ (3m+1)/2^v`. -/
def step (m : ℕ) : ℕ := strip (3 * m + 1) (3 * m + 1)

/-- `n` is a term: odd, `n > 1`, and the first five reduced iterates stay `≥ n`. -/
def isTerm (n : ℕ) : Bool :=
  n % 2 == 1 && decide (1 < n) && (List.range 6).all fun k => decide (n ≤ step^[k] n)

/-- Search with fuel for the `r`-th (0-indexed) term at or above `n`. -/
def nthAux : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => n
  | f + 1, n, r =>
    if isTerm n then
      (if r = 0 then n else nthAux f (n + 1) (r - 1))
    else nthAux f (n + 1) r

/-- The sequence, offset 1. -/
def a (k : ℕ) : ℕ := nthAux (50 * k + 50) 0 (k - 1)

theorem main : a 1 = 27 ∧ a 2 = 31 ∧ a 3 = 47 ∧ a 4 = 63 ∧ a 5 = 71 ∧
    a 6 = 91 ∧ a 7 = 103 ∧ a 8 = 111 ∧ a 9 = 127 ∧ a 10 = 155 := by
  sorry

end OMA.S_oeis_a324248
