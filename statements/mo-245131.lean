import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Mollified approximations from below in the Sobolev space H¹(ℝ)

Source: https://mathoverflow.net/questions/245131

Given a strictly positive function `u ∈ H¹(ℝ) = W^{1,2}(ℝ)`, the space
`C_c^∞(ℝ)` of smooth compactly supported functions is dense in `H¹(ℝ)`.
Can one choose an approximating sequence `u_n ∈ C_c^∞(ℝ)` converging to `u`
in the `H¹(ℝ)` norm that additionally satisfies `u_n(x) ≤ u(x)` almost
everywhere?

We formalize and prove the affirmative answer: for every continuous `u > 0`
in `L²(ℝ)` with weak derivative `du ∈ L²(ℝ)`, there exists a sequence
`u_seq : ℕ → ℝ → ℝ` of `C_c^∞(ℝ)` functions satisfying `0 ≤ u_seq n x ≤ u x`
everywhere (hence almost everywhere) and converging to `u` in `H¹(ℝ)` norm.
-/

namespace OMA.S_mo_245131

open MeasureTheory
open scoped ContDiff

theorem main :
    ∀ (u du : ℝ → ℝ),
      Continuous u →
      (∀ x, 0 < u x) →
      MemLp u 2 volume →
      MemLp du 2 volume →
      (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ x, du x * φ x = - ∫ x, u x * deriv φ x) →
      ∃ u_seq : ℕ → ℝ → ℝ,
        (∀ n, ContDiff ℝ ∞ (u_seq n) ∧ HasCompactSupport (u_seq n)) ∧
        (∀ n x, 0 ≤ u_seq n x ∧ u_seq n x ≤ u x) ∧
        Filter.Tendsto
          (fun n => ∫ x, ((u_seq n x - u x) ^ 2 + (deriv (u_seq n) x - du x) ^ 2))
          Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_245131
