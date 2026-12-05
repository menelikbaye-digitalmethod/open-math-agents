import Mathlib

/-!
# Eliminating a variable from a two-variable linear recurrence

Source: https://mathoverflow.net/questions/234111
Credit: @zarnab222-dev

This states the range n + 2 <= 16 of the assertion of the source. The source defines
a(n,k) = 2 a(n,k-1) + (k+1) a(n-1,k+1) - k a(n-1,k) - a(n,k-2) + a(n-1,k-1) with
a(0,0) = 1, a(0,k) = 0 for k >= 1 and a(n,0) = a(n-1,1), and asserts that the sequence a(n,0)
satisfies the recurrence a(n+1) = (2n+1) a(n) + a(n-1) with a(0) = 1 and a(1) = 0.
Conventions: the bivariate recurrence is used for n >= 1 and k >= 1, with a(n,-1) = 0 (the
term a(n,k-2) is absent for k = 1); values are integers. Here `row p` is row n of the table
when p is row n - 1, and `a n k` is a(n,k). Stated: a(0,0) = 1, a(1,0) = 0, and the recurrence
a(m+2,0) = (2(m+1)+1) a(m+1,0) + a(m,0) for all m < 15.
-/

namespace OMA.S_mo_234111

/-- Row n of the table, computed from row n - 1 (given as `p`) by the source recurrence. -/
def row (p : ℕ → ℤ) : ℕ → ℤ
  | 0 => p 1
  | 1 => 2 * p 1 + 2 * p 2 - p 1 + p 0
  | k + 2 => 2 * row p (k + 1) + ((k : ℤ) + 3) * p (k + 3) - ((k : ℤ) + 2) * p (k + 2)
      - row p k + p (k + 1)

/-- The table a(n,k) of the source. -/
def a : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => row (a n) k

theorem main : a 0 0 = 1 ∧ a 1 0 = 0 ∧
    ∀ m < 15, a (m + 2) 0 = (2 * ((m : ℤ) + 1) + 1) * a (m + 1) 0 + a m 0 := by
  sorry

end OMA.S_mo_234111
