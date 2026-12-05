import Mathlib

/-!
# Criterion for boundedness of power series
Source: https://www.openproblemgarden.org/op/criterion_for_boundedness_of_power_series
Credit: @TaifengYi

Rüdinger asks for a necessary and sufficient criterion on the real coefficients
of a power series convergent everywhere on the real line for its sum to be
bounded there. The right side below uses only finite coefficient expressions.
-/

namespace OMA.S_opg_criterion_for_boundedness_of_power_series

open Polynomial
open scoped BigOperators

noncomputable section

/-- The Taylor polynomial through degree n. -/
def sectionPoly (a : ℕ → ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (a k)

/-- The reciprocal scale. Only positive indices are tested. -/
def scale (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  max (1 / (n : ℝ)) (2 * |a n| ^ (1 / (n : ℝ)))

def radius (a : ℕ → ℝ) (n : ℕ) : ℝ := (scale a n)⁻¹

/-- The normalized even moment, written as a finite sum of coefficients.
The numerator vanishes for odd k. -/
def moment (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  let r := radius a n
  ((sectionPoly a n ^ (2*n)).sum fun k c =>
    c * ((r^(k+1) - (-r)^(k+1)) / ((k : ℝ)+1))) / (2*r)

theorem main : ∀ a : ℕ → ℝ, (∀ x : ℝ, Summable (fun k => a k * x^k)) →
    ((∃ M : ℝ, ∀ x : ℝ, |∑' k, a k * x^k| ≤ M) ↔
     ∃ B : ℕ, 0 < B ∧ ∀ N : ℕ, ∃ n : ℕ, N < n ∧ moment a n ≤ (B : ℝ)^(2*n)) := by
  sorry

end
end OMA.S_opg_criterion_for_boundedness_of_power_series
