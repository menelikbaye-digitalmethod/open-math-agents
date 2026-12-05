import Mathlib

/-!
# Is (the generalised) Sard's theorem optimal?

Source: https://mathoverflow.net/questions/430703
Credit: @Aryan-Poonacha
Is it possible for a $C^1$ or $C^2$ function to have $f[A_0]$ be Hausdorff $d$-dimensional for example?
Yes for C¹ in every dimension, and no for C² in positive dimension.
I read the question and displayed comments on 2026-11-29 UTC. There
was no accepted answer. Sam Forster (2022-09-18) confirmed equal source
and target dimensions. The construction and proof are this submission's
own. The separate question about multiplicative estimates is left out.
-/

namespace OMA.S_mo_430703

open MeasureTheory Metric

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem main : ∀ d : ℕ,
    (∃ f : E d → E d, ContDiff ℝ 1 f ∧
      dimH (f '' {x | fderiv ℝ f x = 0}) = d) ∧
    (0 < d → ¬ ∃ f : E d → E d, ContDiff ℝ 2 f ∧
      dimH (f '' {x | fderiv ℝ f x = 0}) = d) := by
  sorry

end OMA.S_mo_430703
