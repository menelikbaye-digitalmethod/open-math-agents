import Mathlib

/-!
# A lower bound of a particular convex function

Source: https://mathoverflow.net/questions/61946

Formalisation notes.
The question considers f(x) = 1/x + a x + b x^2 with x, a, b > 0, and asks to prove that for all
x, a, b > 0,
(a/(a+b)) * 2 sqrt(a) + (b/(a+b)) * (3 * 2^(1/3) / 2) * b^(1/3) <= 1/x + a x + b x^2,
i.e. that the convex combination of the minimal values in the cases b = 0 and a = 0 is a lower
bound for the minimal value of f. We state exactly this inequality for real x, a, b > 0, with the
square root as Real.sqrt and the cube roots 2^(1/3) and b^(1/3) as real powers (Real.rpow with
exponent 1/3; the bases are positive). The question also asks whether this follows from some
general result about parameterized convex functions; that open-ended part is left out. An edit to
the question reports that a second combination, with weights a^(3/5) and b^(2/5) in place of a and
b, also appears to be a lower bound; that additional observation is not formalised here.
-/

namespace OMA.S_mo_61946

theorem main : ∀ x a b : ℝ, 0 < x → 0 < a → 0 < b →
    a / (a + b) * (2 * Real.sqrt a) +
        b / (a + b) * (3 * (2 : ℝ) ^ ((1 : ℝ) / 3) / 2 * b ^ ((1 : ℝ) / 3)) ≤
      1 / x + a * x + b * x ^ 2 := by
  sorry

end OMA.S_mo_61946
