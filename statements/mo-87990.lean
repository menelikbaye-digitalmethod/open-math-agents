import Mathlib

/-! # Estimating Wiener process parameters
https://mathoverflow.net/questions/87990

Question 1's proposed posterior update, tested as a claim of proportionality
of likelihoods. Observations are given newest first as (mean, variance).
Time steps have length one, `q` is the known increment variance, and the
unknown initial level has flat (improper) prior. Gaussian normalizing factors do not
depend on the terminal level and can therefore be omitted for fixed `q`.
-/
namespace OMA.S_mo_87990
open MeasureTheory

noncomputable def kernel (v d : ℝ) : ℝ := Real.exp (-(d^2) / (2*v))

/-- Integrate out the earlier latent levels using the Gaussian transitions. -/
noncomputable def marginal (q : ℝ) : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 1
  | [o], y => kernel o.2 (y-o.1)
  | o :: b :: bs, y => kernel o.2 (y-o.1) * ∫ z : ℝ, kernel q (y-z) * marginal q (b::bs) z

/-- Independent Gaussian combination after inflating each variance by age times `q`.
The product is the precision-weighted Gaussian up to an overall constant. -/
noncomputable def proposed (q ageVar : ℝ) : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 1
  | o::os, y => kernel (o.2+ageVar) (y-o.1) * proposed q (ageVar+q) os y

theorem main : ∀ (q : ℝ), 0 < q → ∀ (os : List (ℝ × ℝ)), os ≠ [] →
    (∀ o ∈ os, 0 < o.2) → ∃ c : ℝ, 0 < c ∧ ∀ y, marginal q os y = c * proposed q 0 os y := by sorry
end OMA.S_mo_87990
