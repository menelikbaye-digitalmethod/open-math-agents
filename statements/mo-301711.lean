import Mathlib

/-!
# Recovering partial sums from the Laplace-type series (MathOverflow 301711)

Source: https://mathoverflow.net/questions/301711
-- Credit: @max-otc

Asker's claim: let `a : ℕ → ℂ` satisfy `|a(n)| = 1` for all `n ≥ 1`, and let `A` be real.
If `∑_{n ≥ 1} a(n) e^{-n y} ≪ y^{-A}` as `y → 0⁺`, then `∑_{n ≤ x} a(n) ≪ x^A`
as `x → ∞`. (The exponent in the hypothesis is `y^{-A}`, as corrected in the comments.)
The comments and answers indicate this is not valid in general without extra
hypotheses such as `a(n) ≥ 0`.

Conventions: `≪` is `Asymptotics.IsBigO`, along `nhdsWithin 0 (Set.Ioi 0)` for `y → 0⁺`
and along `Filter.atTop` for `x → ∞`. The series is `∑' n, a (n+1) * exp (-(n+1) y)`,
which is the sum over `n ≥ 1`. The partial sum is over `n ∈ [1, ⌊x⌋]`.
-/

namespace OMA.S_mo_301711

theorem main : ∀ (a : ℕ → ℂ) (A : ℝ),
    (∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1) →
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun y : ℝ => ∑' n : ℕ, a (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (y : ℂ))))
      (fun y : ℝ => y ^ (-A)) →
    Asymptotics.IsBigO Filter.atTop
      (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n)
      (fun x : ℝ => x ^ A) := by
  sorry

end OMA.S_mo_301711
