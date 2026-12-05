import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# A357539: a(n) = coefficient of x^n/n! in: Sum_{n>=0} ( x*exp(x) )^(n*(n+1)/2).

Source: https://oeis.org/A357539
Credit: @alireza-karimi

Vaclav Kotesovec (Dec 06 2022), in the comment section of A357539:
  Conjecture: Limit_{n->infinity} (a(n)/n!)^(1/n) = 1/LambertW(1).

Conventions:
* Offset 0: `a n` is the coefficient of `x^n / n!` in the formal power series
  `Sum_{k>=0} (x * exp(x))^(k*(k+1)/2)` over `ℚ`, written as `n!` times the sum of `[x^n]` of
  `(X * PowerSeries.exp ℚ)^(k*(k+1)/2)` for `k ∈ Finset.range (n + 1)`. Every `k > n` satisfies
  `k*(k+1)/2 > n`, so `(X * exp(X))^(k*(k+1)/2)` has `[x^n] = 0` and the finite sum agrees
  identically with the infinite formal sum.
* `LambertW(1)` (the Omega constant `Ω ≈ 0.5671432904...`) is characterized as the unique
  positive real number `w` satisfying `w * Real.exp w = 1`.
* Only this conjecture of the entry is stated.

Numerical check: a Python evaluation of `a(n) = n! * Sum_{k*(k+1)/2 <= n} (k*(k+1)/2)^(n - k*(k+1)/2) / (n - k*(k+1)/2)!`
gives 1, 1, 2, 9, 76, 545, 3966, 47257, 807416, 13431105, 201158650, 2992272041, 55015365252,
1383804654817 for `n = 0..13`, identical to the first 14 DATA terms of A357539.
-/

namespace OMA.S_oeis_a357539

/-- A357539 (offset 0): the coefficient of `x^n / n!` in
`∑_{k ≥ 0} (x * exp(x)) ^ (k * (k + 1) / 2)`. -/
noncomputable def a (n : ℕ) : ℚ :=
  (Nat.factorial n : ℚ) *
    ∑ k ∈ Finset.range (n + 1),
      PowerSeries.coeff n ((PowerSeries.X * PowerSeries.exp ℚ) ^ (k * (k + 1) / 2))

/-- Vaclav Kotesovec's conjecture (Dec 06 2022):
`lim_{n → ∞} (a(n) / n!)^(1/n) = 1 / LambertW(1)`. -/
theorem main :
    ∃ w : ℝ, 0 < w ∧ w * Real.exp w = 1 ∧
      Filter.Tendsto
        (fun n : ℕ => ((a n : ℝ) / (Nat.factorial n : ℝ)) ^ (1 / (n : ℝ)))
        Filter.atTop (nhds (1 / w)) := by
  sorry

end OMA.S_oeis_a357539
