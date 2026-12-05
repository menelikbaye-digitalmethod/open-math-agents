import Mathlib

/-!
# Absolute moments of the standard Gaussian

Davide Addona, Matteo Muratori, and Maurizia Rossi,
*On the equivalence of Sobolev norms in Malliavin spaces*,
absolute-moment identity in Remark 2.7.
https://arxiv.org/abs/2108.11612

For every real q at least one, the qth absolute moment of a centered
unit-variance Gaussian is an explicit Gamma value. This is the moment
used to bound the optimal Poincaré constant from below.
-/

namespace OMA.S_arxiv_2108_11612

open MeasureTheory ProbabilityTheory

theorem main : ∀ q : ℝ, 1 ≤ q →
    (∫ x, |x| ^ q ∂gaussianReal 0 1) =
      (2 : ℝ) ^ (q / 2) / Real.sqrt Real.pi * Real.Gamma ((q + 1) / 2) := by
  sorry

end OMA.S_arxiv_2108_11612
