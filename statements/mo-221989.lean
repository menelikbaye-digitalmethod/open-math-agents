import Mathlib

namespace OMA.S_mo_221989

open MeasureTheory ENNReal

/-- MathOverflow 221989, On the embedding of a function space X into L^2 ∩ L^4
https://mathoverflow.net/questions/221989

On an unbounded domain such as ℝ, the L^4 norm does not control the L^2 norm on the whole
space, because Holder's inequality requires finite measure. Consider the set of functions
satisfying ‖f‖_{L^2(ℝ)} ≤ C ‖f‖_{L^4(ℝ)} < ∞ for a universal constant C independent of f.
There exists an infinite-dimensional subspace X of smooth (C^∞) functions ℝ → ℝ
containing functions of non-compact support such that every f ∈ X satisfies this bound. -/
theorem main :
    ∃ (X : Submodule ℝ (ℝ → ℝ)) (C : ℝ),
      0 < C ∧
      ¬ FiniteDimensional ℝ X ∧
      (∀ f ∈ X, ContDiff ℝ (⊤ : ℕ∞) f) ∧
      (∃ f ∈ X, ¬ HasCompactSupport f) ∧
      (∀ f ∈ X, MemLp f 2 volume ∧ MemLp f 4 volume ∧
        (eLpNorm f 2 volume).toReal ≤ C * (eLpNorm f 4 volume).toReal) := by
  sorry

end OMA.S_mo_221989
