import Mathlib

/-!
# OEIS A352322: starts of runs of 3 consecutive Pell-Niven numbers

Source: https://oeis.org/A352322
Credit: Sudharsan Rajendiran

A Pell-Niven number (A352320) is a positive integer divisible by the sum of the digits of its
minimal (greedy) representation in terms of the Pell numbers `1, 2, 5, 12, 29, ...` (A317204);
that digit sum, A265744(n), is the number of Pell numbers (with multiplicity) used when `n` is
written greedily as a sum of Pell numbers. A352322 lists the starts of runs of 3 consecutive
Pell-Niven numbers. The entry conjectures that there are no runs of 4 consecutive Pell-Niven
numbers (checked up to `2 * 10^8`).

Conventions: Pell numbers `P(0) = 0`, `P(1) = 1`, `P(k+2) = 2P(k+1) + P(k)`. The largest Pell
number `≤ n` is `P(k)` for the greatest `k ≤ n` with `P(k) ≤ n` (as `P(k) ≥ k`, no larger index
qualifies). The greedy count is computed with fuel `n`: each greedy step subtracts a Pell number
`≥ 1` from a positive remainder, so at most `n` steps are needed.
-/

namespace OMA.S_oeis_a352322

/-- The Pell numbers A000129. -/
def pell : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => 2 * pell (k + 1) + pell k

/-- The largest Pell number `≤ n`. -/
def largestPell (n : ℕ) : ℕ := pell (Nat.findGreatest (fun k => pell k ≤ n) n)

/-- Greedy step count with fuel: the number of Pell numbers used to write `n` greedily. -/
def greedyAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else 1 + greedyAux fuel (n - largestPell n)

/-- A265744(n): the digit sum of the greedy Pell representation of `n`. -/
def pellDigitSum (n : ℕ) : ℕ := greedyAux n n

/-- `n` is a Pell-Niven number (A352320). -/
def PellNiven (n : ℕ) : Prop := 0 < n ∧ pellDigitSum n ∣ n

theorem main :
    ¬ ∃ n : ℕ, PellNiven n ∧ PellNiven (n + 1) ∧ PellNiven (n + 2) ∧ PellNiven (n + 3) := by
  sorry

end OMA.S_oeis_a352322
