import Mathlib

/-!
# A family of polynomials related to A329369

Source: MathOverflow question 472018, Property of a family of simple polynomials related to the
A329369 (https://mathoverflow.net/questions/472018).
Credit: @marcusbuffett

The sequence `a = A329369` satisfies `a 0 = 1`, `a (2 k + 1) = a k` and, for `m > 0`,
`a (2^m (2 k + 1)) = a (2^m k) + a (2^(m-1) (2 k + 1)) + a (2^(m-1) (4 k + 1))`; these equations
determine it. The polynomials `R n` are given by `R 0 = x`, `R (2 n + 1) = x R n` and
`R (2 n) = x (R n (x + 1) - R n (x))`, and
`b (n, m, q) = ∑_{i > 0} a (2^m (2^(i-1) - 1) + q) [x^i] R n`.

The question conjectures `b (n, m, q) = a (2^m n + q)` and, for `m > 0`,
`R (2^m (2 k + 1)) = R (2^m k) + R (2^(m-1) (2 k + 1)) + R (2^(m-1) (4 k + 1))`. In the first
conjecture `q` plays the role of the last `m` binary digits of `2^m n + q`, so it is stated for
`0 ≤ q < 2^m` (for larger `q` it already fails at `n = 2, m = 0, q = 1`). Below `a` is any
integer sequence satisfying the defining equations, and the first conjunct says that one exists.
-/

namespace OMA.S_mo_472018

open Polynomial

/-- The polynomials `R n`: `R 0 = x`, `R (2 n + 1) = x R n`, `R (2 n) = x (R n (x + 1) - R n (x))`
(for `n = 0` the last equation reads `R 0 = x`, consistently). -/
noncomputable def R : ℕ → ℤ[X]
  | 0 => X
  | n + 1 =>
    if (n + 1) % 2 = 1 then X * R ((n + 1) / 2)
    else X * ((R ((n + 1) / 2)).comp (X + 1) - R ((n + 1) / 2))
  decreasing_by all_goals omega

/-- The recurrence of A329369 in the second form given in the question. -/
def IsA329369 (a : ℕ → ℤ) : Prop :=
  a 0 = 1 ∧ (∀ k, a (2 * k + 1) = a k) ∧
    ∀ m k, 0 < m →
      a (2 ^ m * (2 * k + 1)) = a (2 ^ m * k) + a (2 ^ (m - 1) * (2 * k + 1)) +
        a (2 ^ (m - 1) * (4 * k + 1))

/-- `b (n, m, q) = ∑_{i > 0} a (2^m (2^(i-1) - 1) + q) [x^i] R n`. -/
noncomputable def b (a : ℕ → ℤ) (n m q : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 (R n).natDegree, a (2 ^ m * (2 ^ (i - 1) - 1) + q) * (R n).coeff i

/-- Both conjectures of MathOverflow question 472018. -/
theorem main :
    (∃ a, IsA329369 a) ∧
    (∀ a, IsA329369 a → ∀ n m q, q < 2 ^ m → b a n m q = a (2 ^ m * n + q)) ∧
    (∀ m k, 0 < m →
      R (2 ^ m * (2 * k + 1)) = R (2 ^ m * k) + R (2 ^ (m - 1) * (2 * k + 1)) +
        R (2 ^ (m - 1) * (4 * k + 1))) := by
  sorry

end OMA.S_mo_472018
