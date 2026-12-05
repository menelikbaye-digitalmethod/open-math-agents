import Mathlib

/-!
# OEIS A006702: the least Pell solution is half the recurrence constant of the convergents of √n

Source: https://oeis.org/A006702
`a(n)` is the least `x` such that `x^2 - n*y^2 = +-1`; when `n` is a square the trivial solution
`x = 1, y = 0` is taken, otherwise the least `x` satisfying either equation (T. D. Noe), offset 1,
terms 1, 1, 2, 1, 2, 5, 8, 3, 1, 3, 10, 7, 18, 15, 4, ...
Conjecture (Ralf Stephan, Dec 12 2013): apparently the generating function of the sequence of the
denominators of continued fraction convergents to `sqrt(n)` is always rational and of form
`p(x)/[1 - C*x^m + (-1)^m * x^(2m)]`, or equivalently the denominators satisfy the linear
recurrence `b(k+2m) = C*b(k+m) - (-1)^m * b(k)`. If so, then it seems that `a(n)` is half the
value of `C` for each nonsquare `n`, or 1. See A003285 for the conjecture regarding `m`. The same
conjectures apply to the sequences of the numerators of continued fraction convergents to
`sqrt(n)`. (The entry adds: "The conjecture is true, cf. link", Jan Ritsema van Eck, Mar 08 2021.)

Conventions. For nonsquare inputs, the continued fraction, period and convergents are defined as in
`statements/oeis-a003285.lean` (the companion conjecture about `m`). For nonsquare `n`, `m` is the
least positive period of the partial quotients starting at index 1. The convergents are indexed
from 0. Their numerators and denominators both satisfy the recurrence for every `k ≥ 0` with
`C = 2 * a n`; this states the recurrence and the value of `C` together. For square `n`, A003285
assigns period 0 and A006702 assigns `a n = 1`; no recurrence is asserted there. For nonsquare `n`
the equation needs `y > 0` (otherwise `x = 1, y = 0` would always be least).

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a006702

/-- One step of the simple continued fraction remainder map on `ℝ`. -/
noncomputable def cfStep (x : ℝ) : ℝ :=
  if x = ⌊x⌋ then 0 else 1 / (x - ⌊x⌋)

/-- The `k`-th partial quotient of the simple continued fraction of `x`. -/
noncomputable def cfCoeff (x : ℝ) (k : ℕ) : ℤ :=
  ⌊Nat.iterate cfStep k x⌋

/-- The minimal period `A003285(d)` of the simple continued fraction of `sqrt(d)`. -/
noncomputable def cfPeriod (d : ℕ) : ℕ :=
  if IsSquare d then 0 else
    sInf {m : ℕ | 0 < m ∧ ∀ k : ℕ, 1 ≤ k →
      cfCoeff (Real.sqrt d) (k + m) = cfCoeff (Real.sqrt d) k}

/-- Numerator of the `k`-th convergent of the simple continued fraction of `x`. -/
noncomputable def convNum (x : ℝ) : ℕ → ℤ
  | 0 => cfCoeff x 0
  | 1 => cfCoeff x 1 * cfCoeff x 0 + 1
  | k + 2 => cfCoeff x (k + 2) * convNum x (k + 1) + convNum x k

/-- Denominator of the `k`-th convergent of the simple continued fraction of `x`. -/
noncomputable def convDen (x : ℝ) : ℕ → ℤ
  | 0 => 1
  | 1 => cfCoeff x 1
  | k + 2 => cfCoeff x (k + 2) * convDen x (k + 1) + convDen x k

/-- A006702: the least `x` with `x^2 - n*y^2 = ±1`, with `y > 0` unless `n` is a square. -/
noncomputable def a (n : ℕ) : ℕ :=
  if IsSquare n then 1 else
    sInf {x : ℕ | ∃ y : ℕ, 0 < y ∧
      ((x : ℤ) ^ 2 - n * (y : ℤ) ^ 2 = 1 ∨ (x : ℤ) ^ 2 - n * (y : ℤ) ^ 2 = -1)}

theorem main :
    ∀ n : ℕ, ¬ IsSquare n →
      let m := cfPeriod n
      (∀ k : ℕ, (convDen (Real.sqrt n) (k + 2 * m) : ℚ) =
          2 * (a n : ℚ) * convDen (Real.sqrt n) (k + m) - (-1) ^ m * convDen (Real.sqrt n) k) ∧
      (∀ k : ℕ, (convNum (Real.sqrt n) (k + 2 * m) : ℚ) =
          2 * (a n : ℚ) * convNum (Real.sqrt n) (k + m) - (-1) ^ m * convNum (Real.sqrt n) k) := by
  sorry

end OMA.S_oeis_a006702
