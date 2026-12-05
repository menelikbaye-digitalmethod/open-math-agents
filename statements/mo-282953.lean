import Mathlib

/-!
# "De-polarizing" a univariate P-recurrence

Source: https://mathoverflow.net/questions/282953

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question asks whether every univariate P-recurrence is the diagonal of a constant coefficient
multivariate recurrence, and gives as its example the Delannoy numbers: they satisfy
`n d(n) = 3(2n-1) d(n-1) - (n-1) d(n-2)`, and `d(n) = D(n,n)` where `D(m,n) = 1` if `m = 0` or
`n = 0`, and `D(m,n) = D(m-1,n) + D(m-1,n-1) + D(m,n-1)` otherwise.

This file formalizes that example: `D` is defined by exactly the stated two-variable recurrence,
and the stated recurrence for the diagonal `d(n) = D(n,n)` is claimed for the finite range
`2 ≤ n ≤ 40` (the all-`n` statement and the general question are not formalized).
-/

namespace OMA.S_mo_282953

/-- The two-variable recurrence from the question, written as a structural recursion:
`D 0 n = 1`, `D (m+1) 0 = 1`, `D (m+1) (n+1) = D m (n+1) + D m n + D (m+1) n`. -/
def D : ℕ → ℕ → ℕ
  | 0 => fun _ => 1
  | m + 1 => fun n =>
      Nat.rec (motive := fun _ => ℕ) 1 (fun n' prev => D m (n' + 1) + D m n' + prev) n

theorem main : ∀ n : ℕ, 2 ≤ n → n ≤ 40 →
    (n : ℤ) * (D n n : ℤ) = 3 * (2 * (n : ℤ) - 1) * (D (n - 1) (n - 1) : ℤ)
      - ((n : ℤ) - 1) * (D (n - 2) (n - 2) : ℤ) := by sorry

end OMA.S_mo_282953
