import Mathlib

/-!
# A222761: Conjectured lower bounds for a Riemann hypothesis function

Source: https://oeis.org/A222761
Credit: @eltociear

The entry records conjectured lower bounds for the values
`floor(H(k) + exp(H(k))*log(H(k))) - sigma(k)`, where `H(k)` is the `k`-th harmonic
number and `sigma(k)` is the sum of the divisors of `k`: all numbers `x <= 0` appear for
`k <= 12`, all `x <= 1` for `k <= 24`, all `x <= 2` for `k <= 60`, and so on. Those
values are all non-negative exactly when
  `sigma(k) <= H(k) + exp(H(k)) * log(H(k))`
holds for every `k >= 1`; this is Lagarias's criterion, which is equivalent to the
Riemann hypothesis (J. C. Lagarias, "An elementary problem equivalent to the Riemann
hypothesis", Amer. Math. Monthly 109 (2002) 534-543). `main` states that criterion, with
`H` written as a real sum and `sigma` as the sum of the positive divisors.

Checked numerically: the inequality holds for every `k <= 20000`
(k = 5040: sigma = 19344 and the right-hand side is 19836.32).
-/

namespace OMA.S_oeis_a222761

/-- The `k`-th harmonic number `1 + 1/2 + ... + 1/k`, as a real number. -/
noncomputable def harmonicR (k : ℕ) : ℝ :=
  (Finset.range k).sum (fun i => (1 : ℝ) / ((i : ℝ) + 1))

/-- The sum of the positive divisors of `k`. -/
def sigmaNat (k : ℕ) : ℕ := k.divisors.sum (fun d => d)

theorem main :
    ∀ k : ℕ, 0 < k →
      (sigmaNat k : ℝ) ≤ harmonicR k + Real.exp (harmonicR k) * Real.log (harmonicR k) := by
  sorry

end OMA.S_oeis_a222761
