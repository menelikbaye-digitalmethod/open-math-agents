import Mathlib

/-!
# Positivity threshold for a singular linear ODE

Source: https://mathoverflow.net/questions/456495
Credit: @matteson

The source asks for a sufficient upper bound on the critical parameter, rather
than an exact formula. No numerical bound is conjectured there. Accordingly,
`main` asks for a finite positive bound above which the initialized solution is
strictly positive throughout (0,1). The informal preference for a "good" bound
has no specified mathematical criterion. The alternative potentials mentioned
as possible applications in the source are not additional conjectures.

The initial point is regular and the endpoint 1 is singular. Solutions are
represented by position and velocity on [0,1), with right derivatives at 0.
Writing the second-order equation as its two first-order equations avoids
imposing any extension across the singular endpoint. Values outside [0,1) are
irrelevant. Existence is included, and positivity is asserted for every such
solution, so the statement cannot hold merely for lack of solutions.
-/

namespace OMA.S_mo_456495

/-- The potential displayed in the question. Its value at 1 is unused. -/
noncomputable def potential (C t : ℝ) : ℝ :=
  4 * Real.pi ^ 2 - C * t / (1 - t) ^ 2

/-- The initialized classical equation, on the entire interval before its pole. -/
def IsSolution (C : ℝ) (x v : ℝ → ℝ) : Prop :=
  x 0 = 0 ∧ v 0 = 1 ∧
    ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt x (v t) (Set.Ico 0 1) t ∧
      HasDerivWithinAt v (-potential C t * x t) (Set.Ico 0 1) t

theorem main :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ < C →
      (∃ x v : ℝ → ℝ, IsSolution C x v) ∧
      ∀ x v : ℝ → ℝ, IsSolution C x v →
        ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < x t := by
  sorry

end OMA.S_mo_456495
