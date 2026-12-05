import Mathlib

/-!
# The gcd of the middle binomial coefficients equals exp of the von Mangoldt function

Question: the asker states as well known that
gcd (binom m k | 1 <= k < m) = e^(Lambda(m)), where Lambda is the von Mangoldt function, and asks
for effective integer-combination realizations of these gcds.

Formalized here: only the quoted identity itself, for the finite range 2 <= m <= 40 (the left side
is the gcd of the natural numbers binom m k, 1 <= k < m, cast to the reals). The general
statement for all m and the question about integer-combination realizations are NOT formalized.

Source: https://mathoverflow.net/questions/216351
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_216351

theorem main : ∀ m : ℕ, 2 ≤ m → m ≤ 40 →
    (((Finset.Ico 1 m).gcd (fun k => m.choose k) : ℕ) : ℝ)
      = Real.exp (ArithmeticFunction.vonMangoldt m) := by sorry

end OMA.S_mo_216351
