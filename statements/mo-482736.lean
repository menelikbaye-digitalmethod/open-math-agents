import Mathlib

/-!
# Density of Pisot polynomials

Source: https://mathoverflow.net/questions/482736
Credit: @pankajarm

What is stated: the degree 2 case of the question, whose value the asker reports numerically as
about 0.25 and calls straightforward. A monic integer quadratic `x^2 + a x + b` is Pisot when it
has a real root `x₁ > 1` and its other root `x₂` has modulus less than 1. Among the pairs `(a, b)`
of integers with `|a| < M` and `|b| < M` (there are `(2M - 1)^2` of them), the proportion of Pisot
ones tends to exactly `1/4` as `M` tends to infinity.
Reading choices: `IsPisot2 a b` says that `x^2 + a x + b = (x - x₁)(x - x₂)` with `x₁` real,
`x₁ > 1`, and `x₂` complex with norm less than 1; the factorisation is written as an identity of
values at every complex `z`, which is the same as an identity of polynomials. As in the definition
given in the question, irreducibility is not required (so `b = 0` is allowed). Coefficients range
over integers of absolute value strictly less than `M`, as the asker proposes, both coefficients
`a` and `b` independently; the count is a `Set.ncard` of a finite set and the proportion is taken
in the real numbers.
Asks left out: the probability for degrees `n > 2` (the asker gives only numerical values for 3 and
10), and the aside about proofs of convergence of powers to integers.
How it is settled: proved in the proof file. The quadratic is Pisot exactly when `a ≤ b ≤ -a - 2`,
the number of such pairs in the box is `(M - 1)^2` for `M ≥ 1`, and `(M-1)^2 / (2M-1)^2` tends
to `1/4`.
-/

namespace OMA.S_mo_482736

/-- `x^2 + a x + b` has a real root greater than 1 and its other root has modulus less than 1. -/
def IsPisot2 (a b : ℤ) : Prop :=
  ∃ (x₁ : ℝ) (x₂ : ℂ), 1 < x₁ ∧ ‖x₂‖ < 1 ∧
    ∀ z : ℂ, z ^ 2 + (a : ℂ) * z + (b : ℂ) = (z - (x₁ : ℂ)) * (z - x₂)

theorem main :
    Filter.Tendsto
      (fun M : ℕ =>
        (Set.ncard {p : ℤ × ℤ | |p.1| < (M : ℤ) ∧ |p.2| < (M : ℤ) ∧ IsPisot2 p.1 p.2} : ℝ)
          / (2 * (M : ℝ) - 1) ^ 2)
      Filter.atTop (nhds (1 / 4)) := by sorry

end OMA.S_mo_482736
