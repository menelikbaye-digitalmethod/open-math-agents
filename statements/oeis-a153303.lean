import Mathlib

/-!
# OEIS A153303: coefficients of cm4(x)^4

Source: https://oeis.org/A153303
Credit: Sudharsan Rajendiran

A153303 (offset 0) is defined by `cm4(x)^4 = Sum_{n>=0} a(n) x^(4n)/(4n)!`, where `cm4(x)` (A153300)
is the generalization of the Dixon elliptic function given, together with `sm4(x)` (A153301), by
`cm4(0) = 1`, `sm4(0) = 0`, `d/dx cm4(x) = sm4(x)^3` and `d/dx sm4(x) = cm4(x)^3` (so that
`cm4(x)^4 - sm4(x)^4 = 1`). The entry conjectures that `a(n)/2^(4n-1)` is an odd integer for
`n > 0`.

Conventions: `cm4` and `sm4` are formal power series over `ℚ`; the system above has a unique
solution in `PowerSeries ℚ` (its coefficients are determined recursively), so we state the claim
for any pair `C, S` satisfying it. Then `a(n) = (4n)! * [x^(4n)] C^4`, and the claim is that for
every `n > 0` this equals `2^(4n-1) * m` for some odd integer `m`.
-/

namespace OMA.S_oeis_a153303

/-- A153303(n) computed from a candidate `cm4 = C`: `(4n)!` times the coefficient of `x^(4n)` in
`C^4`. -/
noncomputable def a (C : PowerSeries ℚ) (n : ℕ) : ℚ :=
  ((4 * n).factorial : ℚ) * PowerSeries.coeff (4 * n) (C ^ 4)

theorem main : ∀ C S : PowerSeries ℚ, PowerSeries.constantCoeff C = 1 →
    PowerSeries.constantCoeff S = 0 →
    PowerSeries.derivative ℚ C = S ^ 3 → PowerSeries.derivative ℚ S = C ^ 3 →
    ∀ n : ℕ, 0 < n → ∃ m : ℤ, Odd m ∧ a C n = 2 ^ (4 * n - 1) * m := by
  sorry

end OMA.S_oeis_a153303
