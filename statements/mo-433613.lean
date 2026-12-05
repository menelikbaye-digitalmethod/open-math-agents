import Mathlib

namespace OMA.S_mo_433613
open MeasureTheory ProbabilityTheory

/-- A row matrix is represented by a pair. A nonzero vector spans a leading
right-singular line iff it maximizes the squared Rayleigh quotient. The
homogeneous formulation does not require choosing a sign or normalization. -/
def LeadingLine (x v : ℝ × ℝ) : Prop :=
  v ≠ 0 ∧ ∀ w : ℝ × ℝ,
    (x.1 * w.1 + x.2 * w.2)^2 * (v.1^2 + v.2^2) ≤
      (x.1 * v.1 + x.2 * v.2)^2 * (w.1^2 + w.2^2)

/-- Robustness of largest singular vectors with respect to noise.
Source: https://mathoverflow.net/questions/433613

Counterexample to unconditional robustness of an individual leading line:
for the zero 1-by-2 matrix choose the first coordinate line. For every positive
noise standard deviation, iid centered Gaussian noise produces a leading
line at angle strictly greater than 45 degrees to that line with probability
exactly 1/2. For a line spanned by z, this angle condition is z.1² < z.2².
Thus shrinking the noise variance does not yield concentration. -/
theorem main :
    LeadingLine (0, 0) (1, 0) ∧
    (∀ z : ℝ × ℝ, z ≠ 0 → LeadingLine z z ∧
      ∀ w : ℝ × ℝ, LeadingLine z w → ∃ c : ℝ, c ≠ 0 ∧ w = (c * z.1, c * z.2)) ∧
    ∀ σ : ℝ, 0 < σ →
      let g := gaussianReal 0 (⟨σ^2, sq_nonneg σ⟩ : NNReal)
      (g.prod g) {z : ℝ × ℝ | LeadingLine z z ∧ z.1^2 < z.2^2} =
        (1 / 2 : ENNReal) := by
  sorry
end OMA.S_mo_433613
