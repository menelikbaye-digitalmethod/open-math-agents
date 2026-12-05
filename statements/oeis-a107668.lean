import Mathlib

/-!
# A107668: Column 0 of triangle A107667.

Source: https://oeis.org/A107668
Credit: @thatoneguy006

The conjecture stated here, from the entry:

  Conjecture: a(n) = (n+1) * P(n+1, n+1) where P(n, k) = P(n-1, k) + n * P(n, k-1) for
  1 < k < n with P(n, 1) = 1, P(n, n) = n * P(n, n-1). - Mikhail Kurkov, Jun 01 2026

Definitions.
* A107668 (offset 0) by the recurrence of the entry (Paul D. Hanna):
  a(0) = 1 and a(n) = (n+1)^(2n+2)/(n+1)! - Sum_{k=1..n} (n+1)^(2k)/k! * a(n-k) for n > 0,
  computed in ℚ. It gives the data 1, 4, 45, 816, 20225, 632700, ...
* P(n, k) for 1 <= k <= n as in the conjecture: P(n, 1) = 1, P(n, n) = n * P(n, n-1) for n > 1,
  and P(n, k) = P(n-1, k) + n * P(n, k-1) for 1 < k < n. Values with k = 0 or k > n are not used
  by the conjecture; the definition below sets them to 1 and 0.
-/

namespace OMA.S_oeis_a107668

/-- A107668 by Hanna's recurrence. -/
noncomputable def a : ℕ → ℚ
  | 0 => 1
  | n + 1 => ((n + 2 : ℚ) ^ (2 * n + 4)) / ((n + 2).factorial : ℚ) -
      ∑ k : Fin (n + 1), ((n + 2 : ℚ) ^ (2 * (k.val + 1))) / ((k.val + 1).factorial : ℚ) *
        a (n - k.val)

/-- Kurkov's auxiliary array `P(n, k)`. -/
def P (n k : ℕ) : ℕ :=
  if k > n then 0 else
  if k ≤ 1 then 1 else
  if k = n then n * P n (n - 1) else
  P (n - 1) k + n * P n (k - 1)
termination_by (n, k)
decreasing_by all_goals (simp_wf; omega)

/-- Kurkov's conjecture: `a(n) = (n+1) * P(n+1, n+1)`. -/
theorem main : ∀ n : ℕ, a n = ((n + 1) * P (n + 1) (n + 1) : ℕ) := by
  sorry

end OMA.S_oeis_a107668
