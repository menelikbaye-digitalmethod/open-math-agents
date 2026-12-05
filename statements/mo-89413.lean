import Mathlib

/-!
# Convexity of Jacobi's theta function with zero argument (MathOverflow 89413)

Source: https://mathoverflow.net/questions/89413

The question defines Jacobi's theta function with argument zero and nome `q`,
`θ(q) = 1 + 2 * ∑_{n ≥ 1} (-1)^n q^(n^2)`, and asks for a proof of the fact that
`θ(q)` is convex for `q ∈ [0, 1]`. We state exactly that fact.

Conventions and reading choices.
* `q` is real. The series is indexed by `n : ℕ` standing for the source's `n + 1`, so the
  term is `(-1)^(n+1) * q^((n+1)^2)`; the first term is `-q`.
* For `0 ≤ q < 1` the series converges absolutely and `theta q` is its sum (`tsum`).
* At the endpoint `q = 1` the series `∑ (-1)^n` diverges, so the formula has no value there.
  The function of the question (see its plots) is the continuous extension, whose value at
  `1` is `lim_{q → 1-} θ(q) = 0`. We therefore state convexity on the closed interval
  `[0, 1]` of the function `thetaBar` equal to `theta q` for `q < 1` and to `0` at `q = 1`.
  This is the strongest reading: `0` is the least endpoint value for which convexity can hold,
  and the statement contains convexity of the series itself on `[0, 1)`. (Lean's `tsum`
  would give the junk value `theta 1 = 1`; the statement does not depend on it.)
* Convexity is Mathlib's `ConvexOn ℝ`.
-/

namespace OMA.S_mo_89413

/-- Jacobi's theta function with argument zero and nome `q`:
`θ(q) = 1 + 2 * ∑_{n ≥ 1} (-1)^n q^(n^2)` (the index `n : ℕ` stands for `n + 1`). -/
noncomputable def theta (q : ℝ) : ℝ :=
  1 + 2 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * q ^ ((n + 1) ^ 2)

/-- The function of the question on `[0, 1]`: the series for `q < 1`, and its limit `0`
at the endpoint `q = 1`, where the series diverges. -/
noncomputable def thetaBar (q : ℝ) : ℝ := if q < 1 then theta q else 0

theorem main : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) thetaBar := by sorry

end OMA.S_mo_89413
