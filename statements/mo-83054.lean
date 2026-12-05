import Mathlib

/-!
# Two-variable generating functions for Laguerre polynomials, cases n = 0 and n = 1

The question asks for a closed form `F(x,y,t)` of
`sum_{k >= 0} n!/(n+k)! * L_n^k(x) * L_n^k(y) * t^k` for a fixed positive integer `n`,
where `L_n^k` is the generalized Laguerre polynomial.

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Formalization notes:
* This formalizes only the explicit special cases `n = 0` and `n = 1` of the question
  (not the general `n`): the series converges to the stated closed form for all real `x, y, t`
  (for `n = 1` with `t ≠ 0`).
* `lag n k x` is the standard explicit formula
  `L_n^k(x) = sum_{j=0}^n (-1)^j * C(n+k, n-j) * x^j / j!`.
* Closed forms claimed: `n = 0`: `exp t`;
  `n = 1`: `(1 + t - x - y) * exp t + x * y * (exp t - 1) / t`.
* Control: `lag 1 k x = k + 1 - x`.

Source: https://mathoverflow.net/questions/83054
-/

namespace OMA.S_mo_83054

/-- Generalized Laguerre polynomial `L_n^k(x)` by its explicit sum formula. -/
noncomputable def lag (n k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ j * ((n + k).choose (n - j) : ℝ) * x ^ j / (j.factorial : ℝ)

example : lag 1 2 5 = -2 := by
  simp [lag, Finset.sum_range_succ, Nat.choose]
  norm_num

theorem main : ∀ x y t : ℝ,
    HasSum (fun k : ℕ => (Nat.factorial 0 : ℝ) / (Nat.factorial (0 + k) : ℝ)
        * lag 0 k x * lag 0 k y * t ^ k) (Real.exp t) ∧
    (t ≠ 0 → HasSum (fun k : ℕ => (Nat.factorial 1 : ℝ) / (Nat.factorial (1 + k) : ℝ)
        * lag 1 k x * lag 1 k y * t ^ k)
      ((1 + t - x - y) * Real.exp t + x * y * (Real.exp t - 1) / t)) := by sorry

end OMA.S_mo_83054
