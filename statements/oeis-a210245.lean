import Mathlib

/-!
# A210245: Signs of the polylogarithm li(-n,-1/2)

Source: https://oeis.org/A210245
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

Given an integer `n ≥ 0`, consider the series `s(n) = li(-n,-1/2) = Sum_{k>=0} (-1)^k*k^n/2^k`;
`a(n)` is the sign of `s(n)` (offset 0): 1, -1, -1, 1, 1, -1, -1, -1, 1, 1, -1, -1, 1, 1, 1, ...
Should `s(n)` be 0, the sign would be 0 as well; it is not known whether this ever happens.

Conjecture (Mikhail Kurkov, Apr 13 2021): `a(n)` is the same as the sign of
`cos((n+1)*arctan(Pi/log(2)))`. (Holds for all `n ≤ 10000`, Vaclav Kotesovec, Mar 02 2026.)

Formalization notes:
* `s n` is the sum of the (absolutely convergent) real series; for `n = 0` the term `k = 0` is
  `0^0 = 1`, as in the source (`s(0) = 2/3`).
* Signs are `SignType.sign`, with value `0` at `0`, as in the source.
-/

namespace OMA.S_oeis_a210245

/-- `s(n) = ∑_{k ≥ 0} (-1)^k k^n / 2^k`. -/
noncomputable def s (n : ℕ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * (k : ℝ) ^ n / (2 : ℝ) ^ k

/-- Kurkov's conjecture on the sign of `s(n)`. -/
theorem main :
    ∀ n : ℕ,
      SignType.sign (s n) =
        SignType.sign (Real.cos (((n : ℝ) + 1) * Real.arctan (Real.pi / Real.log 2))) := by
  sorry

end OMA.S_oeis_a210245
