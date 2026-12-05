import Mathlib

/-!
# OEIS A214973: greedy representation by Fibonacci and Lucas numbers

Source: https://oeis.org/A214973
Credit: Sudharsan Rajendiran

A214973(n) (offset 1) is the number of terms in the greedy representation of `n` using Fibonacci
and Lucas numbers: the basis is the set of all (positive) Fibonacci and Lucas numbers
`1, 2, 3, 4, 5, 7, 8, 11, 13, 18, 21, ...` (A116470); repeatedly subtract the largest basis element
not exceeding the remainder, and count the steps until 0 is reached.

Charles R. Greathouse IV conjectured that `a(A049651(n)) = n` and that this is the first instance
of `n` in the sequence, for all `n > 0`, where `A049651(n) = (F(3n+1) - 1)/2`. We state this
conjecture. (A second conjecture on the page, expressing `a(n)` through A329320 and A048679, is not
included here.)

Formalization conventions: Lucas numbers are `L 0 = 2`, `L 1 = 1`, `L (n+2) = L (n+1) + L n`. The
greedy count is computed with a fuel argument; since every step subtracts at least 1 (as 1 is in
the basis), `n` steps of fuel suffice for `n`. The largest basis element `≤ m` is
`Nat.findGreatest`. `A049651 n` uses natural-number division, which is exact here.
-/

namespace OMA.S_oeis_a214973

/-- The Lucas numbers: `2, 1, 3, 4, 7, 11, ...`. -/
def L : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => L (n + 1) + L n

/-- The basis: positive integers that are Fibonacci or Lucas numbers. -/
def B (x : ℕ) : Prop := 0 < x ∧ ((∃ k, Nat.fib k = x) ∨ ∃ k, L k = x)

open Classical in
/-- Greedy count with fuel: number of greedy steps to reduce `m` to 0, subtracting the largest
basis element `≤ m` at each step. -/
noncomputable def greedy : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, m => if m = 0 then 0 else 1 + greedy fuel (m - Nat.findGreatest B m)

/-- A214973(n), `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := greedy n n

/-- A049651(n) = (F(3n+1) - 1)/2. -/
def A049651 (n : ℕ) : ℕ := (Nat.fib (3 * n + 1) - 1) / 2

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      a (A049651 n) = n ∧ ∀ m : ℕ, 1 ≤ m → m < A049651 n → a m ≠ n := by
  sorry

end OMA.S_oeis_a214973
